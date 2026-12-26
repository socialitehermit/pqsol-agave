//! PQSOL SIMD-0772-style Auxiliary ML-DSA-44 Consensus Finality Layer.
//!
//! Keeps Alpenglow's 200ms BLS12-381 voting hot path intact while gating
//! block rooting (`set_root`) on >= 66.67% epoch stake verified by real NIST
//! FIPS-204 ML-DSA-44 finality signatures exchanged as 4 tiny (< 1,000 B)
//! fragments over Votor's existing QUIC datagram transport (`b"PQFV"` magic).
//!
//! Security properties:
//! - Every ML-DSA-44 vote is domain-separated and bound to
//!   `(shred_version, slot, block_id, bank_hash)`.
//! - Every vote is verified against `TypedSignature::verify` (off-curve
//!   SIMD-0759 PDA derivation + full FIPS-204 ML-DSA-44 verification).
//! - Remote votes must match a staked `vote_account` whose `node_pubkey` in
//!   `bank.epoch_stakes(epoch)` matches the authenticated QUIC peer identity.
//! - Each `(epoch, vote_account)` is pinned to a single ML-DSA-44 address
//!   (explicitly via `PQSOL_PQ_VALIDATOR_KEYS` JSON if provided, plus
//!   per-epoch first-seen pinning) to prevent key-substitution equivocation.
//! - Blocks cannot be rooted until verified ML-DSA-44 stake meets the
//!   configured quorum threshold (default 66.67% = 6,667 bps).

use {
    agave_votor_messages::consensus_message::BlockId,
    bytes::Bytes,
    solana_address::Address,
    solana_clock::{Epoch, Slot},
    solana_hash::Hash,
    solana_keypair::Keypair,
    solana_ml_dsa_keypair::MlDsa44Keypair,
    solana_pubkey::Pubkey,
    solana_runtime::bank::Bank,
    solana_sha256_hasher::hashv,
    solana_typed_signature::{
        ML_DSA_44_PUBLIC_KEY_BYTES, ML_DSA_44_SIGNATURE_BYTES, SignatureScheme, TypedSignature,
    },
    std::{
        collections::{BTreeMap, HashMap},
        fs,
        ops::Bound,
        path::PathBuf,
        sync::Arc,
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    },
};

/// 4-byte wire magic distinguishing PQ finality fragments from Votor BLS messages.
pub const PQ_FINALITY_MAGIC: &[u8; 4] = b"PQFV";
pub const PQ_FINALITY_DOMAIN: &[u8] = b"PQSOL_CONSENSUS_FINALITY_V1";
pub const PQ_KEY_DERIVE_DOMAIN: &[u8] = b"pqsol-consensus-mldsa44-v1";

pub const ML_DSA_44_PREFIXED_SIG_LEN: usize =
    1 + 1 + ML_DSA_44_PUBLIC_KEY_BYTES + ML_DSA_44_SIGNATURE_BYTES; // 3734
pub const PQ_VOTE_WIRE_LEN: usize = 2 + 8 + 32 + 32 + 32 + 32 + 2 + ML_DSA_44_PREFIXED_SIG_LEN; // 3874

/// Fragment header: [magic(4), msg_id(8), frag_idx(1), frag_total(1)] = 14 bytes.
const FRAG_HEADER_LEN: usize = 14;
/// 970 B payload + 14 B header = 984 B <= 1,280 B QUIC DATAGRAM_MTU -> 4 fragments per vote.
const FRAG_PAYLOAD_MAX: usize = 970;
const PQ_FRAG_COUNT: u8 = 4;
const PQ_LAST_FRAG_PAYLOAD_LEN: usize = PQ_VOTE_WIRE_LEN - 3 * FRAG_PAYLOAD_MAX; // 964
const MAX_INFLIGHT_ASSEMBLIES: usize = 4096;
const MAX_INFLIGHT_PER_SENDER: usize = 4;
const ASSEMBLY_TTL: Duration = Duration::from_secs(5);
const DEFAULT_THRESHOLD_BPS: u64 = 6667; // > 2/3 supermajority for < 1/3 BFT safety
const MAX_PQ_VOTE_SLOT_WINDOW: u64 = 512;
const MAX_REBROADCAST_SLOTS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqFinalityVote {
    pub shred_version: u16,
    pub slot: Slot,
    pub vote_account: Pubkey,
    pub ml_dsa_address: Pubkey,
    pub block_id: BlockId,
    pub bank_hash: Hash,
    pub typed_sig: Vec<u8>,
}

/// Canonical 101-byte finality message signed by each validator's ML-DSA-44 key.
pub fn build_finality_message(
    shred_version: u16,
    slot: Slot,
    block_id: BlockId,
    bank_hash: Hash,
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(PQ_FINALITY_DOMAIN.len() + 2 + 8 + 32 + 32);
    msg.extend_from_slice(PQ_FINALITY_DOMAIN);
    msg.extend_from_slice(&shred_version.to_le_bytes());
    msg.extend_from_slice(&slot.to_le_bytes());
    msg.extend_from_slice(block_id.as_bytes());
    msg.extend_from_slice(bank_hash.as_ref());
    msg
}

impl PqFinalityVote {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(PQ_VOTE_WIRE_LEN);
        out.extend_from_slice(&self.shred_version.to_le_bytes());
        out.extend_from_slice(&self.slot.to_le_bytes());
        out.extend_from_slice(self.vote_account.as_ref());
        out.extend_from_slice(self.ml_dsa_address.as_ref());
        out.extend_from_slice(self.block_id.as_bytes());
        out.extend_from_slice(self.bank_hash.as_ref());
        out.extend_from_slice(&(self.typed_sig.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.typed_sig);
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Option<Self> {
        if raw.len() != PQ_VOTE_WIRE_LEN {
            return None;
        }
        let shred_version = u16::from_le_bytes(raw[0..2].try_into().ok()?);
        let slot = u64::from_le_bytes(raw[2..10].try_into().ok()?);
        let vote_account = Pubkey::new_from_array(raw[10..42].try_into().ok()?);
        let ml_dsa_address = Pubkey::new_from_array(raw[42..74].try_into().ok()?);
        let block_id = BlockId::from(Hash::new_from_array(raw[74..106].try_into().ok()?));
        let bank_hash = Hash::new_from_array(raw[106..138].try_into().ok()?);
        let sig_len = u16::from_le_bytes(raw[138..140].try_into().ok()?) as usize;
        if sig_len != ML_DSA_44_PREFIXED_SIG_LEN {
            return None;
        }
        let typed_sig = raw[140..140 + sig_len].to_vec();
        Some(Self {
            shred_version,
            slot,
            vote_account,
            ml_dsa_address,
            block_id,
            bank_hash,
            typed_sig,
        })
    }

    /// Verifies that `typed_sig` is a valid FIPS-204 ML-DSA-44 signature over the
    /// canonical finality message and that `ml_dsa_address` is the exact SIMD-0759 PDA
    /// of the embedded 1,312-byte public key.
    pub fn verify_crypto(&self) -> bool {
        let Ok((tsig, rest)) = TypedSignature::from_prefixed_bytes(&self.typed_sig) else {
            return false;
        };
        if !rest.is_empty() || tsig.scheme() != SignatureScheme::MlDsa44 {
            return false;
        }
        let msg = build_finality_message(
            self.shred_version,
            self.slot,
            self.block_id,
            self.bank_hash,
        );
        let addr = Address::new_from_array(self.ml_dsa_address.to_bytes());
        tsig.verify(&addr, &msg)
    }

    pub fn pk_sha256_hex(&self) -> String {
        let pk_slice = self
            .typed_sig
            .get(2..2 + ML_DSA_44_PUBLIC_KEY_BYTES)
            .unwrap_or(&[]);
        hex_encode(&hashv(&[pk_slice]).to_bytes())
    }

    pub fn sig_sha256_hex(&self) -> String {
        let sig_start = 2 + ML_DSA_44_PUBLIC_KEY_BYTES;
        let sig_slice = self.typed_sig.get(sig_start..).unwrap_or(&[]);
        hex_encode(&hashv(&[sig_slice]).to_bytes())
    }
}

/// Splits a serialized `PqFinalityVote` into <= 984-byte QUIC datagrams.
pub fn fragment_vote(vote_bytes: &[u8], msg_id: u64) -> Vec<Bytes> {
    let chunks: Vec<&[u8]> = vote_bytes.chunks(FRAG_PAYLOAD_MAX).collect();
    let total = chunks.len() as u8;
    chunks
        .into_iter()
        .enumerate()
        .map(|(idx, chunk)| {
            let mut pkt = Vec::with_capacity(FRAG_HEADER_LEN + chunk.len());
            pkt.extend_from_slice(PQ_FINALITY_MAGIC);
            pkt.extend_from_slice(&msg_id.to_le_bytes());
            pkt.push(idx as u8);
            pkt.push(total);
            pkt.extend_from_slice(chunk);
            Bytes::from(pkt)
        })
        .collect()
}

struct PartialAssembly {
    created_at: Instant,
    seq: u64,
    total: u8,
    received_mask: u16,
    parts: Vec<Option<Vec<u8>>>,
}

#[derive(Default)]
struct FragmentAssembler {
    inflight: HashMap<(Pubkey, u64), PartialAssembly>,
    next_seq: u64,
}

impl FragmentAssembler {
    fn push(&mut self, sender: Pubkey, datagram: &[u8]) -> Option<Vec<u8>> {
        if datagram.len() < FRAG_HEADER_LEN || &datagram[0..4] != PQ_FINALITY_MAGIC {
            return None;
        }
        let msg_id = u64::from_le_bytes(datagram[4..12].try_into().ok()?);
        let idx = datagram[12];
        let total = datagram[13];
        // Enforce exact 4-fragment ML-DSA-44 geometry up front.
        if total != PQ_FRAG_COUNT || idx >= PQ_FRAG_COUNT {
            return None;
        }
        let payload = &datagram[FRAG_HEADER_LEN..];
        let expected_len = if idx < PQ_FRAG_COUNT - 1 {
            FRAG_PAYLOAD_MAX
        } else {
            PQ_LAST_FRAG_PAYLOAD_LEN
        };
        if payload.len() != expected_len {
            return None;
        }

        let key = (sender, msg_id);
        // Always allow completing fragments for already-inflight assemblies before capacity checks.
        if let Some(entry) = self.inflight.get_mut(&key) {
            if entry.total != total {
                self.inflight.remove(&key);
                return None;
            }
            let bit = 1u16 << idx;
            if (entry.received_mask & bit) == 0 {
                entry.parts[idx as usize] = Some(payload.to_vec());
                entry.received_mask |= bit;
            }
            let full_mask = (1u16 << total) - 1;
            if entry.received_mask == full_mask {
                let done = self.inflight.remove(&key)?;
                let mut out = Vec::with_capacity(PQ_VOTE_WIRE_LEN);
                for part in done.parts {
                    out.extend_from_slice(&part?);
                }
                return Some(out);
            }
            return None;
        }

        // Enforce strict per-sender cap: evict the oldest assembly for this sender.
        loop {
            let mut count = 0usize;
            let mut oldest: Option<((Pubkey, u64), (Instant, u64))> = None;
            for (&k, v) in &self.inflight {
                if k.0 == sender {
                    count += 1;
                    let order = (v.created_at, v.seq);
                    if oldest.is_none_or(|(_, best)| order < best) {
                        oldest = Some((k, order));
                    }
                }
            }
            if count < MAX_INFLIGHT_PER_SENDER {
                break;
            }
            if let Some((evict_key, _)) = oldest {
                self.inflight.remove(&evict_key);
            } else {
                break;
            }
        }

        let now = Instant::now();
        if self.inflight.len() >= MAX_INFLIGHT_ASSEMBLIES {
            self.inflight
                .retain(|_, v| now.duration_since(v.created_at) < ASSEMBLY_TTL);
            if self.inflight.len() >= MAX_INFLIGHT_ASSEMBLIES {
                return None;
            }
        }

        let seq = self.next_seq;
        self.next_seq = self.next_seq.wrapping_add(1);
        let mut parts = vec![None; total as usize];
        parts[idx as usize] = Some(payload.to_vec());
        self.inflight.insert(
            key,
            PartialAssembly {
                created_at: now,
                seq,
                total,
                received_mask: 1u16 << idx,
                parts,
            },
        );
        None
    }
}

#[derive(Clone, Debug)]
struct VerifiedSignerRecord {
    ml_dsa_address: Pubkey,
    pk_sha256: String,
    sig_sha256: String,
    stake: u64,
}

/// Manages local ML-DSA-44 consensus signing, peer vote reassembly/verification,
/// >= 66.67% stake quorum gating before `set_root`, and atomic certificate export.
pub struct PqFinalityGate {
    enabled: bool,
    strict_non_voting: bool,
    threshold_bps: u64,
    cert_path: Option<PathBuf>,
    explicit_keypair: Option<Arc<MlDsa44Keypair>>,
    derived_keypairs: HashMap<Pubkey, Arc<MlDsa44Keypair>>,
    configured_pins: HashMap<Pubkey, Pubkey>,
    epoch_pins: HashMap<(Epoch, Pubkey), Pubkey>,
    assembler: FragmentAssembler,
    /// Verified ML-DSA-44 votes indexed by `(slot, block_id, bank_hash)` -> `(vote_account -> record)`.
    verified_by_block: BTreeMap<(Slot, BlockId, Hash), HashMap<Pubkey, VerifiedSignerRecord>>,
    /// Tracks first verified `(block_id, bank_hash)` per `(slot, vote_account)` to reject equivocation.
    voted_in_slot: BTreeMap<Slot, HashMap<Pubkey, (BlockId, Hash)>>,
    /// Tracks slots we already signed & broadcast to guarantee at most one block signed per slot.
    own_signed_blocks: BTreeMap<Slot, (BlockId, Hash, Vec<Bytes>)>,
    next_msg_id: u64,
    verified_votes_total: u64,
    rejected_votes_total: u64,
    last_cert_write: Instant,
    last_hold_warn: Instant,
}

fn initial_msg_id() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(1)
        .max(1)
}

impl PqFinalityGate {
    pub fn disabled() -> Self {
        Self {
            enabled: false,
            strict_non_voting: false,
            threshold_bps: DEFAULT_THRESHOLD_BPS,
            cert_path: None,
            explicit_keypair: None,
            derived_keypairs: HashMap::new(),
            configured_pins: HashMap::new(),
            epoch_pins: HashMap::new(),
            assembler: FragmentAssembler::default(),
            verified_by_block: BTreeMap::new(),
            voted_in_slot: BTreeMap::new(),
            own_signed_blocks: BTreeMap::new(),
            next_msg_id: initial_msg_id(),
            verified_votes_total: 0,
            rejected_votes_total: 0,
            last_cert_write: Instant::now() - Duration::from_secs(60),
            last_hold_warn: Instant::now() - Duration::from_secs(60),
        }
    }

    pub fn from_env(has_transport_channel: bool) -> Self {
        let env_enabled = match std::env::var("PQSOL_PQ_FINALITY") {
            Ok(v) => !matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "false" | "off"),
            Err(_) => has_transport_channel,
        };
        if !env_enabled {
            return Self::disabled();
        }
        let strict_non_voting = std::env::var("PQSOL_PQ_FINALITY_STRICT_NON_VOTING")
            .ok()
            .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "on"));
        let threshold_bps = std::env::var("PQSOL_PQ_FINALITY_THRESHOLD_BPS")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .map(|v| v.clamp(5001, 10000))
            .unwrap_or(DEFAULT_THRESHOLD_BPS);
        let cert_path = std::env::var("PQSOL_PQ_FINALITY_CERT_PATH")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .map(PathBuf::from);
        let explicit_keypair = std::env::var("PQSOL_PQ_CONSENSUS_KEYPAIR")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .map(|path| match load_ml_dsa_seed_file(&path) {
                Ok(kp) => {
                    info!(
                        "PQSOL PQ finality: loaded ML-DSA-44 consensus keypair {} from {}",
                        Pubkey::new_from_array(kp.address().to_bytes()),
                        path
                    );
                    Arc::new(kp)
                }
                Err(err) => {
                    panic!(
                        "PQSOL PQ finality: fatal error loading PQSOL_PQ_CONSENSUS_KEYPAIR={path}: {err}"
                    );
                }
            });
        let configured_pins = std::env::var("PQSOL_PQ_VALIDATOR_KEYS")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .map(|path| match load_validator_key_pins(&path) {
                Ok(pins) => pins,
                Err(err) => {
                    panic!(
                        "PQSOL PQ finality: fatal error loading PQSOL_PQ_VALIDATOR_KEYS={path}: {err}"
                    );
                }
            })
            .unwrap_or_default();

        info!(
            "PQSOL PQ finality gate ACTIVE (scheme=ml-dsa-44, threshold={}bps, cert_path={:?}, pins={})",
            threshold_bps,
            cert_path,
            configured_pins.len()
        );

        Self {
            enabled: true,
            strict_non_voting,
            threshold_bps,
            cert_path,
            explicit_keypair,
            derived_keypairs: HashMap::new(),
            configured_pins,
            epoch_pins: HashMap::new(),
            assembler: FragmentAssembler::default(),
            verified_by_block: BTreeMap::new(),
            voted_in_slot: BTreeMap::new(),
            own_signed_blocks: BTreeMap::new(),
            next_msg_id: initial_msg_id(),
            verified_votes_total: 0,
            rejected_votes_total: 0,
            last_cert_write: Instant::now() - Duration::from_secs(60),
            last_hold_warn: Instant::now() - Duration::from_secs(60),
        }
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    /// True if rooting MUST wait for >= threshold_bps ML-DSA-44 finality stake.
    pub fn enforces_root_gate(&self, has_voting_keys: bool) -> bool {
        self.enabled && (has_voting_keys || self.strict_non_voting)
    }

    fn get_or_derive_keypair(&mut self, voter_keypair: &Keypair) -> Arc<MlDsa44Keypair> {
        if let Some(ref kp) = self.explicit_keypair {
            return kp.clone();
        }
        let pubkey = Pubkey::new_from_array(voter_keypair.to_bytes()[32..64].try_into().unwrap());
        self.derived_keypairs
            .entry(pubkey)
            .or_insert_with(|| {
                let raw = voter_keypair.to_bytes();
                let seed = hashv(&[PQ_KEY_DERIVE_DOMAIN, &raw[0..32]]).to_bytes();
                let kp = Arc::new(MlDsa44Keypair::from_seed(&seed));
                info!(
                    "PQSOL PQ finality: derived ML-DSA-44 consensus key {} for voter {}",
                    Pubkey::new_from_array(kp.address().to_bytes()),
                    pubkey
                );
                kp
            })
            .clone()
    }

    /// Signs a finalized block with this validator's ML-DSA-44 consensus key,
    /// ingests our own vote locally, and returns QUIC datagram fragments to broadcast.
    pub fn sign_and_broadcast_own_vote(
        &mut self,
        my_identity: Pubkey,
        vote_account: Pubkey,
        voter_keypair: &Keypair,
        shred_version: u16,
        slot: Slot,
        block_id: BlockId,
        bank_hash: Hash,
        bank: &Bank,
    ) -> Option<Vec<Bytes>> {
        if !self.enabled {
            return None;
        }
        if let Some((prev_block_id, prev_bank_hash, _)) = self.own_signed_blocks.get(&slot) {
            if *prev_block_id != block_id || *prev_bank_hash != bank_hash {
                warn!(
                    "PQSOL PQ finality: refusing to equivocate for slot {slot} \
                     (already signed block_id={prev_block_id} bank_hash={prev_bank_hash}, \
                     refusing block_id={block_id} bank_hash={bank_hash})"
                );
            }
            return None;
        }
        let kp = self.get_or_derive_keypair(voter_keypair);
        let ml_dsa_address = Pubkey::new_from_array(kp.address().to_bytes());
        let msg = build_finality_message(shred_version, slot, block_id, bank_hash);
        let sig = match kp.try_sign(&msg) {
            Ok(sig) => sig,
            Err(err) => {
                error!("PQSOL PQ finality: ML-DSA-44 sign failed for slot {slot}: {err}");
                return None;
            }
        };
        let mut typed_sig = Vec::with_capacity(ML_DSA_44_PREFIXED_SIG_LEN);
        typed_sig.push(SignatureScheme::MlDsa44 as u8);
        typed_sig.push(kp.bump());
        typed_sig.extend_from_slice(kp.public_key());
        typed_sig.extend_from_slice(&sig);

        let vote = PqFinalityVote {
            shred_version,
            slot,
            vote_account,
            ml_dsa_address,
            block_id,
            bank_hash,
            typed_sig,
        };
        let wire = vote.to_bytes();
        let msg_id = self.next_msg_id;
        self.next_msg_id = self.next_msg_id.wrapping_add(1).max(1);
        let fragments = fragment_vote(&wire, msg_id);

        // Verify and ingest our own ML-DSA-44 vote through the exact same path as peer votes.
        // Pass slot.saturating_sub(1) as root_slot because `bank` here is the target finalized bank.
        let accepted = self.ingest_verified_vote(
            my_identity,
            true,
            vote,
            shred_version,
            slot.saturating_sub(1),
            bank,
        );
        if !accepted {
            return None;
        }
        self.own_signed_blocks
            .insert(slot, (block_id, bank_hash, fragments.clone()));
        Some(fragments)
    }

    /// Returns cached fragments for unrooted own-signed blocks (highest-slot-first, capped at 4 slots / 16 datagrams).
    pub fn pending_own_fragments(&self, min_slot_exclusive: Slot) -> Vec<Bytes> {
        let mut out = Vec::with_capacity(MAX_REBROADCAST_SLOTS * PQ_FRAG_COUNT as usize);
        for (_, (_, _, frags)) in self
            .own_signed_blocks
            .range((Bound::Excluded(min_slot_exclusive), Bound::Unbounded))
            .rev()
            .take(MAX_REBROADCAST_SLOTS)
        {
            out.extend(frags.iter().cloned());
        }
        out
    }

    /// Reassembles an incoming QUIC datagram fragment from `sender` and verifies if complete.
    /// Returns `true` if a new valid ML-DSA-44 vote was accepted.
    pub fn ingest_fragment(
        &mut self,
        sender: Pubkey,
        datagram: &[u8],
        expected_shred_version: u16,
        bank: &Bank,
    ) -> bool {
        if !self.enabled {
            return false;
        }
        let Some(full_bytes) = self.assembler.push(sender, datagram) else {
            return false;
        };
        let Some(vote) = PqFinalityVote::from_bytes(&full_bytes) else {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            warn!("PQSOL PQ finality: rejected malformed vote wire bytes from {sender}");
            return false;
        };
        self.ingest_verified_vote(sender, false, vote, expected_shred_version, bank.slot(), bank)
    }

    fn ingest_verified_vote(
        &mut self,
        sender_identity: Pubkey,
        is_self: bool,
        vote: PqFinalityVote,
        expected_shred_version: u16,
        root_slot: Slot,
        bank: &Bank,
    ) -> bool {
        if vote.shred_version != expected_shred_version {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            return false;
        }
        if (root_slot > 0 && vote.slot <= root_slot)
            || vote.slot > root_slot.saturating_add(MAX_PQ_VOTE_SLOT_WINDOW)
        {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            return false;
        }
        let epoch = bank.epoch_schedule().get_epoch(vote.slot);
        let Some(epoch_stakes) = bank.epoch_stakes(epoch) else {
            return false;
        };
        let stake = epoch_stakes.vote_account_stake(&vote.vote_account);
        if stake == 0 {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            warn!(
                "PQSOL PQ finality: rejected unstaked vote_account {} from {}",
                vote.vote_account, sender_identity
            );
            return false;
        }
        // For remote peers, verify sender_identity owns this vote_account in epoch_stakes.
        if !is_self {
            let owns_vote = epoch_stakes
                .node_id_to_vote_accounts()
                .get(&sender_identity)
                .is_some_and(|node_votes| node_votes.vote_accounts.contains(&vote.vote_account));
            if !owns_vote {
                self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
                warn!(
                    "PQSOL PQ finality: rejected spoofed vote_account {} from peer {}",
                    vote.vote_account, sender_identity
                );
                return false;
            }
        }
        // Explicit static pin check if configured.
        if let Some(pinned) = self.configured_pins.get(&vote.vote_account)
            && *pinned != vote.ml_dsa_address
        {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            warn!(
                "PQSOL PQ finality: rejected unpinned ML-DSA key {} for {} (expected {})",
                vote.ml_dsa_address, vote.vote_account, pinned
            );
            return false;
        }
        // Per-epoch first-seen key pin prevents equivocation across multiple ML-DSA keys.
        if let Some(pinned) = self.epoch_pins.get(&(epoch, vote.vote_account))
            && *pinned != vote.ml_dsa_address
        {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            warn!(
                "PQSOL PQ finality: rejected ML-DSA key switch {} for {} in epoch {}",
                vote.ml_dsa_address, vote.vote_account, epoch
            );
            return false;
        }
        // Reject equivocating votes for the same (slot, vote_account) and skip duplicates before crypto verify.
        if let Some(&(prev_block_id, prev_bank_hash)) = self
            .voted_in_slot
            .get(&vote.slot)
            .and_then(|m| m.get(&vote.vote_account))
        {
            if prev_block_id != vote.block_id || prev_bank_hash != vote.bank_hash {
                self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
                warn!(
                    "PQSOL PQ finality: REJECTED EQUIVOCATING ML-DSA-44 vote for slot {} from {} \
                     (vote_account={}, existing=({}, {}), got=({}, {}))",
                    vote.slot,
                    sender_identity,
                    vote.vote_account,
                    prev_block_id,
                    prev_bank_hash,
                    vote.block_id,
                    vote.bank_hash
                );
            }
            return false;
        }
        let block_key = (vote.slot, vote.block_id, vote.bank_hash);
        if self
            .verified_by_block
            .get(&block_key)
            .is_some_and(|m| m.contains_key(&vote.vote_account))
        {
            return false;
        }
        // Full NIST FIPS-204 ML-DSA-44 cryptographic verification.
        if !vote.verify_crypto() {
            self.rejected_votes_total = self.rejected_votes_total.saturating_add(1);
            warn!(
                "PQSOL PQ finality: REJECTED INVALID ML-DSA-44 signature for slot {} from {} (vote_account={})",
                vote.slot, sender_identity, vote.vote_account
            );
            return false;
        }

        self.epoch_pins
            .entry((epoch, vote.vote_account))
            .or_insert(vote.ml_dsa_address);
        self.voted_in_slot
            .entry(vote.slot)
            .or_default()
            .insert(vote.vote_account, (vote.block_id, vote.bank_hash));

        let signers = self.verified_by_block.entry(block_key).or_default();
        let inserted = signers
            .insert(
                vote.vote_account,
                VerifiedSignerRecord {
                    ml_dsa_address: vote.ml_dsa_address,
                    pk_sha256: vote.pk_sha256_hex(),
                    sig_sha256: vote.sig_sha256_hex(),
                    stake,
                },
            )
            .is_none();
        if inserted {
            self.verified_votes_total = self.verified_votes_total.saturating_add(1);
        }
        inserted
    }

    /// Returns `(signed_stake, total_stake, has_quorum)` for `(slot, block_id, bank_hash)`.
    pub fn quorum_status(
        &self,
        slot: Slot,
        block_id: BlockId,
        bank_hash: Hash,
        bank: &Bank,
    ) -> (u64, u64, bool) {
        let epoch = bank.epoch_schedule().get_epoch(slot);
        let Some(epoch_stakes) = bank.epoch_stakes(epoch) else {
            return (0, 0, false);
        };
        let total_stake = epoch_stakes.total_stake();
        let signed_stake = self
            .verified_by_block
            .get(&(slot, block_id, bank_hash))
            .map(|m| m.values().fold(0u64, |acc, r| acc.saturating_add(r.stake)))
            .unwrap_or(0);
        let ok = meets_quorum(signed_stake, total_stake, self.threshold_bps);
        (signed_stake, total_stake, ok)
    }

    pub fn has_quorum(&mut self, slot: Slot, block_id: BlockId, bank_hash: Hash, bank: &Bank) -> bool {
        let (signed_stake, total_stake, ok) = self.quorum_status(slot, block_id, bank_hash, bank);
        if !ok && self.last_hold_warn.elapsed() >= Duration::from_secs(2) {
            self.last_hold_warn = Instant::now();
            warn!(
                "PQSOL PQ finality gate HOLDING root for slot {}: ML-DSA-44 stake {}/{} (< {}bps required)",
                slot, signed_stake, total_stake, self.threshold_bps
            );
        }
        ok
    }

    /// Exports latest verified ML-DSA-44 finality certificate and prunes old slot state.
    pub fn on_rooted(
        &mut self,
        rooted_slot: Slot,
        block_id: BlockId,
        bank_hash: Hash,
        shred_version: u16,
        bank: &Bank,
    ) {
        if !self.enabled {
            return;
        }
        if let Some(ref path) = self.cert_path
            && self.last_cert_write.elapsed() >= Duration::from_secs(1)
        {
            let (signed_stake, total_stake, has_quorum) =
                self.quorum_status(rooted_slot, block_id, bank_hash, bank);
            if has_quorum {
                let signers: Vec<serde_json::Value> = self
                    .verified_by_block
                    .get(&(rooted_slot, block_id, bank_hash))
                    .map(|m| {
                        m.iter()
                            .map(|(va, r)| {
                                serde_json::json!({
                                    "voteAccount": va.to_string(),
                                    "mlDsaAddress": r.ml_dsa_address.to_string(),
                                    "pkSha256": r.pk_sha256,
                                    "sigSha256": r.sig_sha256,
                                    "stake": r.stake,
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let quorum_bps = if total_stake > 0 {
                    ((signed_stake as u128).saturating_mul(10_000) / (total_stake as u128)) as u64
                } else {
                    0
                };
                let now_secs = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_secs())
                    .unwrap_or(0);
                let payload = serde_json::json!({
                    "protocol": "pqsol-simd-0772-v1",
                    "scheme": "ml-dsa-44",
                    "enforced": true,
                    "thresholdBps": self.threshold_bps,
                    "slot": rooted_slot,
                    "blockId": block_id.to_string(),
                    "bankHash": bank_hash.to_string(),
                    "shredVersion": shred_version,
                    "signedStake": signed_stake,
                    "totalStake": total_stake,
                    "quorumBps": quorum_bps,
                    "signerCount": signers.len(),
                    "verifiedVotesTotal": self.verified_votes_total,
                    "rejectedVotesTotal": self.rejected_votes_total,
                    "updatedAtUnix": now_secs,
                    "signers": signers,
                });
                if let Ok(text) = serde_json::to_string_pretty(&payload) {
                    let tmp = path.with_extension("json.tmp");
                    if fs::write(&tmp, text).is_ok() {
                        let _ = fs::rename(&tmp, path);
                        self.last_cert_write = Instant::now();
                    }
                }
            }
        }

        // Prune state older than rooted_slot and previous epochs.
        let current_epoch = bank.epoch_schedule().get_epoch(rooted_slot);
        self.verified_by_block
            .retain(|(slot, _, _), _| *slot > rooted_slot);
        self.own_signed_blocks
            .retain(|slot, _| *slot > rooted_slot);
        self.voted_in_slot.retain(|&s, _| s > rooted_slot);
        self.epoch_pins.retain(|&(ep, _), _| ep >= current_epoch);
    }
}

/// Overflow-safe basis-points quorum check (`signed * 10_000 >= total * threshold_bps`).
pub fn meets_quorum(signed_stake: u64, total_stake: u64, threshold_bps: u64) -> bool {
    if total_stake == 0 {
        return false;
    }
    (signed_stake as u128).saturating_mul(10_000)
        >= (total_stake as u128).saturating_mul(threshold_bps as u128)
}

fn load_ml_dsa_seed_file(path: &str) -> Result<MlDsa44Keypair, String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let val: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let hex = val
        .get("seedHex")
        .and_then(|v| v.as_str())
        .ok_or_else(|| "missing seedHex field".to_string())?;
    let bytes = hex_decode(hex).ok_or_else(|| "invalid hex in seedHex".to_string())?;
    let seed: [u8; 32] = bytes
        .try_into()
        .map_err(|_| "seedHex must decode to 32 bytes".to_string())?;
    Ok(MlDsa44Keypair::from_seed(&seed))
}

fn load_validator_key_pins(path: &str) -> Result<HashMap<Pubkey, Pubkey>, String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let map: HashMap<String, String> = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let mut out = HashMap::new();
    for (va, pq) in map {
        let va_pk: Pubkey = va.parse().map_err(|_| format!("bad vote pubkey {va}"))?;
        let pq_pk: Pubkey = pq.parse().map_err(|_| format!("bad pq pubkey {pq}"))?;
        out.insert(va_pk, pq_pk);
    }
    Ok(out)
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn hex_decode(s: &str) -> Option<Vec<u8>> {
    let s = s.trim();
    if s.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    for i in (0..s.len()).step_by(2) {
        let byte = u8::from_str_radix(&s[i..i + 2], 16).ok()?;
        out.push(byte);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_signed_vote(seed: [u8; 32], shred_version: u16, slot: Slot) -> PqFinalityVote {
        let kp = MlDsa44Keypair::from_seed(&seed);
        let ml_dsa_address = Pubkey::new_from_array(kp.address().to_bytes());
        let vote_account = Pubkey::new_unique();
        let block_id = BlockId::from(Hash::new_unique());
        let bank_hash = Hash::new_unique();
        let msg = build_finality_message(shred_version, slot, block_id, bank_hash);
        let sig = kp.try_sign(&msg).unwrap();
        let mut typed_sig = Vec::with_capacity(ML_DSA_44_PREFIXED_SIG_LEN);
        typed_sig.push(SignatureScheme::MlDsa44 as u8);
        typed_sig.push(kp.bump());
        typed_sig.extend_from_slice(kp.public_key());
        typed_sig.extend_from_slice(&sig);
        PqFinalityVote {
            shred_version,
            slot,
            vote_account,
            ml_dsa_address,
            block_id,
            bank_hash,
            typed_sig,
        }
    }

    #[test]
    fn pq_vote_sign_fragment_reassemble_verify_and_reject_forgery() {
        let vote = make_signed_vote([7u8; 32], 5209, 42);
        assert!(vote.verify_crypto());

        let wire = vote.to_bytes();
        assert_eq!(wire.len(), PQ_VOTE_WIRE_LEN);

        // Fragmentation produces 4 datagrams, each <= 984 B (< 1280 B QUIC MTU).
        let frags = fragment_vote(&wire, 99);
        assert_eq!(frags.len(), 4);
        for f in &frags {
            assert!(f.len() <= 984);
            assert_eq!(&f[0..4], PQ_FINALITY_MAGIC);
        }

        // Reassemble out-of-order.
        let mut asm = FragmentAssembler::default();
        let sender = Pubkey::new_unique();
        assert!(asm.push(sender, &frags[2]).is_none());
        assert!(asm.push(sender, &frags[0]).is_none());
        assert!(asm.push(sender, &frags[3]).is_none());
        let rebuilt = asm.push(sender, &frags[1]).expect("complete vote");
        let parsed = PqFinalityVote::from_bytes(&rebuilt).unwrap();
        assert_eq!(parsed, vote);
        assert!(parsed.verify_crypto());

        // 1-bit flip in ML-DSA-44 signature MUST be rejected.
        let mut forged = parsed.clone();
        forged.typed_sig[2000] ^= 0x01;
        assert!(!forged.verify_crypto());

        // Wrong bank_hash MUST be rejected.
        let mut wrong_hash = parsed.clone();
        wrong_hash.bank_hash = Hash::new_unique();
        assert!(!wrong_hash.verify_crypto());

        // Wrong shred_version MUST be rejected.
        let mut wrong_shred = parsed.clone();
        wrong_shred.shred_version = 1234;
        assert!(!wrong_shred.verify_crypto());

        // Wrong ml_dsa_address MUST be rejected.
        let mut wrong_addr = parsed;
        wrong_addr.ml_dsa_address = Pubkey::new_unique();
        assert!(!wrong_addr.verify_crypto());
    }

    #[test]
    fn quorum_threshold_6667bps_and_60pct_exact() {
        assert!(!meets_quorum(0, 0, 6000));
        assert!(!meets_quorum(599, 1000, 6000));
        assert!(meets_quorum(600, 1000, 6000));
        assert!(meets_quorum(1000, 1000, 6000));
        assert!(!meets_quorum(666, 1000, DEFAULT_THRESHOLD_BPS));
        assert!(meets_quorum(667, 1000, DEFAULT_THRESHOLD_BPS));
        assert!(!meets_quorum(2, 3, DEFAULT_THRESHOLD_BPS));
        assert!(meets_quorum(2001, 3000, DEFAULT_THRESHOLD_BPS));
        assert_eq!(DEFAULT_THRESHOLD_BPS, 6667);
    }

    fn make_test_bank_and_validators() -> (
        Bank,
        Vec<solana_runtime::genesis_utils::ValidatorVoteKeypairs>,
    ) {
        use solana_runtime::genesis_utils::{
            ValidatorVoteKeypairs, create_genesis_config_with_vote_accounts,
        };
        let validators = vec![
            ValidatorVoteKeypairs::new_rand(),
            ValidatorVoteKeypairs::new_rand(),
        ];
        let genesis =
            create_genesis_config_with_vote_accounts(1_000_000_000, &validators, vec![100, 100]);
        let bank = Bank::new_for_tests(&genesis.genesis_config);
        (bank, validators)
    }

    fn make_enabled_gate() -> PqFinalityGate {
        let mut gate = PqFinalityGate::disabled();
        gate.enabled = true;
        gate
    }

    fn sign_vote_for(
        kp: &MlDsa44Keypair,
        vote_account: Pubkey,
        shred_version: u16,
        slot: Slot,
        block_id: BlockId,
        bank_hash: Hash,
    ) -> PqFinalityVote {
        let ml_dsa_address = Pubkey::new_from_array(kp.address().to_bytes());
        let msg = build_finality_message(shred_version, slot, block_id, bank_hash);
        let sig = kp.try_sign(&msg).unwrap();
        let mut typed_sig = Vec::with_capacity(ML_DSA_44_PREFIXED_SIG_LEN);
        typed_sig.push(SignatureScheme::MlDsa44 as u8);
        typed_sig.push(kp.bump());
        typed_sig.extend_from_slice(kp.public_key());
        typed_sig.extend_from_slice(&sig);
        PqFinalityVote {
            shred_version,
            slot,
            vote_account,
            ml_dsa_address,
            block_id,
            bank_hash,
            typed_sig,
        }
    }

    #[test]
    fn c01_inflight_completion_not_blocked_and_per_sender_eviction() {
        let mut asm = FragmentAssembler::default();
        let honest_sender = Pubkey::new_unique();
        let honest_vote = make_signed_vote([11u8; 32], 5209, 10);
        let honest_frags = fragment_vote(&honest_vote.to_bytes(), 777);

        // Enforce exact 4-fragment geometry up front.
        let mut bad_total = honest_frags[0].to_vec();
        bad_total[13] = 5;
        assert!(asm.push(honest_sender, &bad_total).is_none());
        let mut bad_idx = honest_frags[0].to_vec();
        bad_idx[12] = 4;
        assert!(asm.push(honest_sender, &bad_idx).is_none());
        let mut short_frag0 = honest_frags[0].to_vec();
        short_frag0.pop();
        assert!(asm.push(honest_sender, &short_frag0).is_none());
        let mut wrong_frag3 = honest_frags[3].to_vec();
        wrong_frag3.push(0);
        assert!(asm.push(honest_sender, &wrong_frag3).is_none());
        assert!(asm.inflight.is_empty());

        // Start honest inflight vote with frags 0..2.
        assert!(asm.push(honest_sender, &honest_frags[0]).is_none());
        assert!(asm.push(honest_sender, &honest_frags[1]).is_none());
        assert!(asm.push(honest_sender, &honest_frags[2]).is_none());

        // Flood with 260 distinct spammers (above old 256 cap) and even hit global 4096 cap.
        for i in 0..MAX_INFLIGHT_ASSEMBLIES {
            let spammer = Pubkey::new_unique();
            let mut pkt = honest_frags[0].to_vec();
            pkt[4..12].copy_from_slice(&(10_000u64 + i as u64).to_le_bytes());
            assert!(asm.push(spammer, &pkt).is_none());
        }
        assert_eq!(asm.inflight.len(), MAX_INFLIGHT_ASSEMBLIES);

        // Honest completing fragment (idx=3) MUST still succeed even when table is full!
        let rebuilt = asm
            .push(honest_sender, &honest_frags[3])
            .expect("completing fragment must bypass capacity check");
        assert_eq!(PqFinalityVote::from_bytes(&rebuilt).unwrap(), honest_vote);

        // Per-sender cap (MAX_INFLIGHT_PER_SENDER = 4) must evict oldest msg_id for that sender.
        let mut asm2 = FragmentAssembler::default();
        let spammer = Pubkey::new_unique();
        for msg_id in 1..=5u64 {
            let frags = fragment_vote(&honest_vote.to_bytes(), msg_id);
            assert!(asm2.push(spammer, &frags[0]).is_none());
        }
        assert!(!asm2.inflight.contains_key(&(spammer, 1)));
        for msg_id in 2..=5u64 {
            assert!(asm2.inflight.contains_key(&(spammer, msg_id)));
        }
    }

    #[test]
    fn c07_equivocation_rejected_and_own_signed_blocks_single_per_slot() {
        use solana_signer::Signer;
        let (bank, validators) = make_test_bank_and_validators();
        let node_id = validators[0].node_keypair.pubkey();
        let vote_account = validators[0].vote_keypair.pubkey();
        let voter_kp = &validators[0].node_keypair;
        let shred_version = 5209;
        let mut gate = make_enabled_gate();

        let kp = MlDsa44Keypair::from_seed(&[21u8; 32]);
        let block_a = BlockId::from(Hash::new_unique());
        let hash_a = Hash::new_unique();
        let block_b = BlockId::from(Hash::new_unique());
        let hash_b = Hash::new_unique();

        // First remote vote for slot 10 succeeds.
        let vote_a = sign_vote_for(&kp, vote_account, shred_version, 10, block_a, hash_a);
        assert!(gate.ingest_verified_vote(node_id, false, vote_a, shred_version, 0, &bank));
        assert_eq!(gate.verified_votes_total, 1);
        assert_eq!(gate.rejected_votes_total, 0);

        // Equivocating second vote for slot 10 with different block_id/bank_hash is rejected.
        let vote_b = sign_vote_for(&kp, vote_account, shred_version, 10, block_b, hash_b);
        assert!(!gate.ingest_verified_vote(node_id, false, vote_b, shred_version, 0, &bank));
        assert_eq!(gate.verified_votes_total, 1);
        assert_eq!(gate.rejected_votes_total, 1);

        // Own validator refuses to sign a second block for the same slot.
        let mut own_gate = make_enabled_gate();
        let first = own_gate.sign_and_broadcast_own_vote(
            node_id,
            vote_account,
            voter_kp,
            shred_version,
            12,
            block_a,
            hash_a,
            &bank,
        );
        assert!(first.is_some());
        let second = own_gate.sign_and_broadcast_own_vote(
            node_id,
            vote_account,
            voter_kp,
            shred_version,
            12,
            block_b,
            hash_b,
            &bank,
        );
        assert!(second.is_none());
        assert_eq!(own_gate.own_signed_blocks.len(), 1);
        assert_eq!(own_gate.own_signed_blocks.get(&12).unwrap().0, block_a);
    }

    #[test]
    fn c09_c10_slot_window_dedupe_pruning_and_rebroadcast_cap() {
        use solana_signer::Signer;
        let (bank, validators) = make_test_bank_and_validators();
        let node_id = validators[0].node_keypair.pubkey();
        let vote_account = validators[0].vote_keypair.pubkey();
        let voter_kp = &validators[0].node_keypair;
        let shred_version = 5209;
        let mut gate = make_enabled_gate();

        let kp = MlDsa44Keypair::from_seed(&[31u8; 32]);
        let block_id = BlockId::from(Hash::new_unique());
        let bank_hash = Hash::new_unique();

        // Out-of-window future slot is rejected before crypto verify.
        let mut future_vote = sign_vote_for(
            &kp,
            vote_account,
            shred_version,
            MAX_PQ_VOTE_SLOT_WINDOW + 1,
            block_id,
            bank_hash,
        );
        future_vote.typed_sig[2000] ^= 0xff;
        assert!(!gate.ingest_verified_vote(node_id, false, future_vote, shred_version, 0, &bank));
        assert_eq!(gate.rejected_votes_total, 1);

        // Slot <= root_slot (when root_slot > 0) is rejected before crypto verify.
        let old_vote = sign_vote_for(&kp, vote_account, shred_version, 5, block_id, bank_hash);
        assert!(!gate.ingest_verified_vote(node_id, false, old_vote, shred_version, 5, &bank));
        assert_eq!(gate.rejected_votes_total, 2);

        // Valid vote accepted once; duplicate ignored cleanly (no crypto verify, no reject bump).
        let valid_vote = sign_vote_for(&kp, vote_account, shred_version, 20, block_id, bank_hash);
        assert!(gate.ingest_verified_vote(
            node_id,
            false,
            valid_vote.clone(),
            shred_version,
            5,
            &bank
        ));
        assert_eq!(gate.verified_votes_total, 1);
        assert_eq!(gate.rejected_votes_total, 2);

        let mut dup_corrupt_sig = valid_vote;
        dup_corrupt_sig.typed_sig[2000] ^= 0xff;
        assert!(!gate.ingest_verified_vote(
            node_id,
            false,
            dup_corrupt_sig,
            shred_version,
            5,
            &bank
        ));
        assert_eq!(gate.verified_votes_total, 1);
        assert_eq!(gate.rejected_votes_total, 2);

        // Rebroadcast cap: highest-slot-first, max 4 slots (16 datagrams).
        let mut rb_gate = make_enabled_gate();
        for slot in 10..=15u64 {
            assert!(
                rb_gate
                    .sign_and_broadcast_own_vote(
                        node_id,
                        vote_account,
                        voter_kp,
                        shred_version,
                        slot,
                        BlockId::from(Hash::new_unique()),
                        Hash::new_unique(),
                        &bank,
                    )
                    .is_some()
            );
        }
        let rb = rb_gate.pending_own_fragments(9);
        assert_eq!(rb.len(), 16);
        let first_msg_id = u64::from_le_bytes(rb[0][4..12].try_into().unwrap());
        let last_slot_msg_id =
            u64::from_le_bytes(rb_gate.own_signed_blocks.get(&15).unwrap().2[0][4..12].try_into().unwrap());
        assert_eq!(first_msg_id, last_slot_msg_id);

        // on_rooted prunes voted_in_slot and epoch_pins from older epochs.
        rb_gate.epoch_pins.insert((0, vote_account), Pubkey::new_unique());
        let next_epoch = 1;
        let next_epoch_first_slot = bank.epoch_schedule().get_first_slot_in_epoch(next_epoch);
        rb_gate.on_rooted(next_epoch_first_slot, block_id, bank_hash, shred_version, &bank);
        assert!(rb_gate.voted_in_slot.is_empty());
        assert!(rb_gate.epoch_pins.is_empty());
        assert!(rb_gate.own_signed_blocks.is_empty());
    }
}
