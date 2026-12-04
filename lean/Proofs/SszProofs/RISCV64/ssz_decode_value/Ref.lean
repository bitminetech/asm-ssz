import SszProofs.RISCV64.ssz_decode_value.Tail

/-! Facts of the entry that the paths read: the bytes the call only reads (`RO`: the
descriptor, the `Ctx`, the slot) keep their entry value under `Frm`, are readable, and pass
the footprint check; the node, slot and `Ctx` words are such bytes. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Contract.L0 (sharedReads ApartFromShared)
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)

local notation "ofN" => BitVec.ofNat 64

/-- A byte the call reads and never writes. -/
def RO (C : Call) (p : Addr) : Prop := readable C.m C.a p ∧ ¬writable C.m C.a p

/-- The eight bytes of a word the call only reads. -/
def RO8 (C : Call) (q : Addr) : Prop := ∀ i < 8, RO C (q + ofN i)

theorem addr3 {x k i : Nat} (h : x + k + i < 2 ^ 64) : (ofN x + ofN k + ofN i).toNat = x + k + i := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_ofN_small h]

section
variable {C : Call} (g : Good C)
include g

theorem Good.roStack {p : Addr} (h : RO C p) : ¬Machine.stack C.B C.e p := fun hs => (g.adm.stackApart p hs).2.1 h.1

theorem Good.roKeep {mem : Memory} (F : Frm C mem) {p : Addr} (h : RO C p) :
    mem.read8 p = C.e.cpu.mem.read8 p := by
  rw [g.adm.memory]
  by_contra hne
  rcases F.chg p hne with hs | hw
  · exact g.roStack h hs
  · exact h.2 hw

theorem Good.roKeep64 {mem : Memory} (F : Frm C mem) {q : Addr} (h : RO8 C q) :
    mem.read64 q = C.e.cpu.mem.read64 q :=
  Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => g.roKeep F (h i hi)

theorem Good.roR {q : Addr} (h : RO8 C q) : C.e.cpu.mem.canRead q 8 = true :=
  Ssz.RISCV64.Bytes.canRead_of_bytes _ _ _ fun i hi => g.adm.readPerm _ (h i hi).1

theorem Good.roQ {q : Addr} (h : RO8 C q) : Q C (.read q .double) :=
  Footprint.ok_read _ _ fun i hi _ _ => Or.inl (h i (by simpa [Width.bytes] using hi)).1

omit g in
theorem notW_of {p : Addr} (hc : ¬Within C.a.cursor 16 p)
    (hv : writes C.m C.a = true → ¬valueRegion C.m C.a p) : ¬writable C.m C.a p :=
  fun hW => Or.elim hW hc (fun hwv => hv (And.left hwv) (And.right hwv))

/-- A byte of the value region is no shared byte. -/
theorem Good.regionShared {p : Addr} (hw : writes C.m C.a = true) :
    valueRegion C.m C.a p → ¬sharedReads C.m C.a.ctx C.a.desc p := by
  intro hv
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  obtain ⟨_, _, _, h4⟩ := hap p hv
  exact h4

/-- A byte of the value region is no slot byte. -/
theorem Good.regionSlot {p : Addr} (hw : writes C.m C.a = true) :
    valueRegion C.m C.a p → ¬Within C.a.slot 32 p := by
  intro hv
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  obtain ⟨_, h2, _⟩ := hap p hv
  exact h2

/-- A shared byte (descriptor, `Ctx`, `sha`, zero roots) is read only. -/
theorem Good.sharedRO {p : Addr} (h : sharedReads C.m C.a.ctx C.a.desc p) : RO C p := by
  refine ⟨Or.inl h, notW_of (C := C) (p := p) ?_ fun hw hv => ?_⟩
  · intro hc
    obtain ⟨_, _, _, _, _, _, _, _, _, hsh, _⟩ := g.ent
    obtain ⟨a1, a2, a3, a4⟩ := hsh
    unfold Within at hc
    unfold sharedReads Ssz.Layout.descriptorBytes Within at h
    unfold Apart at a1 a2 a3 a4
    rcases h with h | h | h | h <;> omega
  · have := Good.regionShared (p := p) g hw
    exact this hv h

/-- A slot byte is read only. -/
theorem Good.slotByteRO {p : Addr} (h : Within C.a.slot 32 p) : RO C p := by
  refine ⟨Or.inr (Or.inl h), notW_of (C := C) (p := p) ?_ fun hw hv => ?_⟩
  · intro hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcs, _⟩ := g.ent
    unfold Within at h hc; unfold Apart at hcs; omega
  · have := Good.regionSlot (p := p) g hw
    exact this hv h

theorem Good.slotFit : C.a.slot % 8 = 0 ∧ C.a.slot + 32 ≤ 2 ^ 64 := by
  obtain ⟨-, -, h8, hf, -⟩ := g.ent
  exact ⟨h8, hf⟩

/-- Slot word `k`. -/
theorem Good.slotRO {k : Nat} (hk : k + 8 ≤ 32) : RO8 C (ofN C.a.slot + ofN k) := by
  intro i hi
  obtain ⟨-, hf⟩ := g.slotFit
  apply g.slotByteRO
  unfold Within; rw [addr3 (by omega)]; omega

theorem Good.slotAl' {k : Nat} (hk : k + 8 ≤ 32) (h8 : k % 8 = 0) : (ofN C.a.slot + ofN k).toNat % 8 = 0 := by
  obtain ⟨s8, hf⟩ := g.slotFit
  rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]; omega

/-- The descriptor layout of the entry. -/
theorem Good.desc : C.a.desc % 8 = 0 ∧ C.a.desc + (D C.m C.a).size ≤ 2 ^ 64 ∧
    48 ≤ (D C.m C.a).nodesOffset ∧ (D C.m C.a).nodesOffset % 8 = 0 ∧
    (D C.m C.a).nodesOffset + 72 * (D C.m C.a).nodesCount ≤ (D C.m C.a).fieldsOffset ∧
    (D C.m C.a).fieldsOffset % 8 = 0 ∧
    (D C.m C.a).fieldsOffset + 32 * (D C.m C.a).fieldsCount ≤ (D C.m C.a).size := by
  obtain ⟨⟨⟨h8, hf, ho, hoa, hnf, hfa, hff, -⟩, -⟩, -⟩ := g.ent
  exact ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩

theorem Good.descRO {x : Nat} (h1 : C.a.desc ≤ x) (h2 : x + 8 ≤ C.a.desc + (D C.m C.a).size) :
    RO8 C (ofN x) := by
  intro i hi
  obtain ⟨-, hf, -⟩ := g.desc
  apply g.sharedRO
  refine Or.inl ?_
  have e : (ofN x + ofN i).toNat = x + i := by
    rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]
  show C.a.desc ≤ (ofN x + ofN i).toNat ∧ (ofN x + ofN i).toNat < C.a.desc + (D C.m C.a).size
  rw [e]; omega

omit g in
/-- Node record `j`: its address. -/
theorem nodeAddr_eq (m : Bytes) (a : Args) (j : Nat) :
    (D m a).nodeAddr j = a.desc + (D m a).nodesOffset + 72 * j := rfl

/-- Word `k` of node record `j` is read only. -/
theorem Good.nodeRO {j : Nat} (hj : j < (D C.m C.a).nodesCount) {k : Nat} (hk : k + 8 ≤ 72) :
    RO8 C (ofN ((D C.m C.a).nodeAddr j) + ofN k) := by
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := g.desc
  have : 72 * j + 72 ≤ 72 * (D C.m C.a).nodesCount := by omega
  rw [nodeAddr_eq, ← BitVec.ofNat_add]
  exact g.descRO (by omega) (by omega)

theorem Good.nodeAl {j : Nat} (hj : j < (D C.m C.a).nodesCount) {k : Nat} (hk : k + 8 ≤ 72) (h8 : k % 8 = 0) :
    (ofN ((D C.m C.a).nodeAddr j) + ofN k).toNat % 8 = 0 := by
  obtain ⟨d8, hf, ho, hoa, hnf, hfa, hff⟩ := g.desc
  have : 72 * j + 72 ≤ 72 * (D C.m C.a).nodesCount := by omega
  rw [nodeAddr_eq, ← BitVec.ofNat_add, toNat_ofN_small (by omega)]
  omega

/-- The node argument is node record `nodeIndex`. -/
theorem Good.node_eq : C.a.node = (D C.m C.a).nodeAddr (nodeIndex C.m C.a) ∧
    nodeIndex C.m C.a < (D C.m C.a).nodesCount := by
  obtain ⟨-, ⟨j, hj, hn⟩, -⟩ := g.ent
  have : nodeIndex C.m C.a = j := by
    unfold nodeIndex; rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  rw [this]; exact ⟨hn, hj⟩

theorem Good.argRO {k : Nat} (hk : k + 8 ≤ 72) : RO8 C (ofN C.a.node + ofN k) := by
  obtain ⟨hn, hj⟩ := g.node_eq
  rw [hn]; exact g.nodeRO hj hk

theorem Good.argAl {k : Nat} (hk : k + 8 ≤ 72) (h8 : k % 8 = 0) : (ofN C.a.node + ofN k).toNat % 8 = 0 := by
  obtain ⟨hn, hj⟩ := g.node_eq
  rw [hn]; exact g.nodeAl hj hk h8

/-- `Ctx` word `k`. -/
theorem Good.ctxFit : C.a.ctx % 8 = 0 ∧ C.a.ctx + 64 ≤ 2 ^ 64 := by
  obtain ⟨⟨-, h8, hf, -⟩, -⟩ := g.ent
  exact ⟨h8, hf⟩

theorem Good.ctxRO {k : Nat} (hk : k + 8 ≤ 64) : RO8 C (ofN C.a.ctx + ofN k) := by
  intro i hi
  obtain ⟨-, hf⟩ := g.ctxFit
  apply g.sharedRO
  refine Or.inr (Or.inl ?_)
  unfold Within; rw [addr3 (by omega)]; omega

theorem Good.ctxAl {k : Nat} (hk : k + 8 ≤ 64) (h8 : k % 8 = 0) : (ofN C.a.ctx + ofN k).toNat % 8 = 0 := by
  obtain ⟨c8, hf⟩ := g.ctxFit
  rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]; omega

end

end Ssz.RISCV64.ssz_decode_value
