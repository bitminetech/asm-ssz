import SszProofs.X86_64.ssz_encode_value.Simp
import SszReference.Reference.EncodeWalk

/-! Loads of descriptor, `Ctx` and slot bytes; `Base`, the registers and memory every
path after the head keeps; ENTER and the head (offsets 0 to 0x2e). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The node record and the slot of the call. -/
abbrev nd (m : Bytes) (a : Args) : TypeNode := nodeRec (D m a) (nodeIndex m a)
abbrev sl (m : Bytes) (a : Args) : SlotRef := slotRef m a

/-- The registers and memory every path after the head keeps. -/
structure Base (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.node
  r13 : u.regs.get .r13 = nv a.cursor
  mem : MemOK e m a u.mem
  kind : u64At u.mem.read (R e - 136 + 32) = (nd m a).kind
  /-- Local 72: `cursor.out` at entry, kept for a refusal (label 280). -/
  saved : u64At u.mem.read (R e - 136 + 72) = out m a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem dv : DescriptorValid m a.desc := h.entry.1.1

theorem layout : a.desc + (D m a).size ≤ 2 ^ 64 ∧ descFixed ≤ (D m a).nodesOffset ∧
    (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).fieldsOffset ∧
    (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size := by
  obtain ⟨_, hfit, h1, _, h2, _, h3, _⟩ := h.dv
  exact ⟨hfit, h1, by unfold nodeStride at h2; exact h2, by unfold fieldStride at h3; exact h3⟩

theorem desc_readable (x : Nat) (lo : a.desc ≤ x) (hi : x < a.desc + (D m a).size) : readable m a (nv x) := by
  have l := h.layout.1
  refine Or.inl (Or.inl ?_)
  show a.desc ≤ (nv x).toNat ∧ (nv x).toNat < a.desc + (descriptorAt m a.desc).size
  rw [nv_toNat (by omega)]; exact ⟨lo, hi⟩

theorem node_idx : nodeIndex m a < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr (nodeIndex m a) := by
  obtain ⟨i, hi, hn⟩ := h.entry.2.1
  have : nodeIndex m a = i := by
    show (D m a).nodeIndex a.node = i
    rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  rw [this]; exact ⟨hi, hn⟩

theorem node_bytes (k : Nat) (hk : k < 72) : a.desc ≤ a.node + k ∧ a.node + k < a.desc + (D m a).size := by
  obtain ⟨hi, hn⟩ := h.node_idx
  obtain ⟨_, l1, l2, l3⟩ := h.layout
  rw [hn]
  unfold Descriptor.nodeAddr nodeStride
  have hb : (D m a).base = a.desc := rfl
  rw [hb]
  have : 72 * nodeIndex m a + 72 ≤ 72 * (D m a).nodesCount := by
    have := Nat.mul_le_mul_left 72 (show nodeIndex m a + 1 ≤ (D m a).nodesCount by omega); omega
  omega

theorem node_load {M : Mem} (ok : MemOK e m a M) (k : Nat) (hk : k + 8 ≤ 72) :
    M.readSize .q (nv (a.node + k)) = nv (u64At m (a.node + k)) := by
  have l := h.layout.1
  refine h.load_frozen ok _ (fun j hj => ⟨?_, ?_⟩)
  · have := h.node_bytes (k + j) (by omega)
    rw [Nat.add_assoc]; exact h.desc_readable _ this.1 this.2
  · have := h.node_bytes (k + j) (by omega)
    obtain ⟨_, _, _, _, _, _, _, cS, _⟩ := h.entry
    intro w
    refine apart_within cS.1 (p := nv (a.node + k + j)) ?_ ⟨w.1, by have := w.2; omega⟩
    show a.desc ≤ (nv _).toNat ∧ (nv _).toNat < a.desc + (D m a).size
    rw [nv_toNat (by omega)]; omega

theorem node_safe (k : Nat) (hk : k + 8 ≤ 72) : SafeAcc e m a [⟨false, nv (a.node + k), 8⟩] := by
  have l := h.layout.1
  have := h.node_bytes (k + 7) (by omega)
  refine h.safe_read _ _ (by omega) (fun j hj => ?_)
  have := h.node_bytes (k + j) (by omega)
  rw [Nat.add_assoc]; exact h.desc_readable _ this.1 this.2

theorem node_field (k : Nat) : u64At m (a.node + k) = u64At m ((D m a).nodeAddr (nodeIndex m a) + k) := by
  rw [← h.node_idx.2]

theorem kind_eq : u64At m a.node = (nd m a).kind := by
  calc u64At m (a.node) = u64At m ((D m a).nodeAddr (nodeIndex m a)) := by
        conv_lhs => rw [h.node_idx.2]
    _ = _ := rfl
theorem length_eq : u64At m (a.node + 8) = (nd m a).length := by
  calc u64At m (a.node + 8) = u64At m ((D m a).nodeAddr (nodeIndex m a) + 8) := by
        conv_lhs => rw [h.node_idx.2]
    _ = _ := rfl
theorem element_eq : u64At m (a.node + 16) = (nd m a).element := by
  calc u64At m (a.node + 16) = u64At m ((D m a).nodeAddr (nodeIndex m a) + 16) := by
        conv_lhs => rw [h.node_idx.2]
    _ = _ := rfl
theorem sszSize_eq : u64At m (a.node + 24) = (nd m a).sszSize := by
  calc u64At m (a.node + 24) = u64At m ((D m a).nodeAddr (nodeIndex m a) + 24) := by
        conv_lhs => rw [h.node_idx.2]
    _ = _ := rfl

/-! ## Ctx and slot -/

theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1

theorem ctx_readable (k : Nat) (hk : k < 64) : readable m a (nv (a.ctx + k)) := by
  have := h.ctxFits
  refine Or.inl (Or.inr (Or.inl ?_))
  show a.ctx ≤ (nv (a.ctx + k)).toNat ∧ (nv (a.ctx + k)).toNat < a.ctx + 64
  rw [nv_toNat (by omega)]; omega

theorem ctx_load {M : Mem} (ok : MemOK e m a M) (k : Nat) (hk : k + 8 ≤ 64) :
    M.readSize .q (nv (a.ctx + k)) = nv (u64At m (a.ctx + k)) := by
  have := h.ctxFits
  refine h.load_frozen ok _ (fun j hj => ⟨by rw [Nat.add_assoc]; exact h.ctx_readable _ (by omega), ?_⟩)
  obtain ⟨_, _, _, _, _, _, _, cS, _⟩ := h.entry
  intro w
  refine apart_within cS.2.1 (p := nv (a.ctx + k + j)) ?_ ⟨w.1, by have := w.2; omega⟩
  show a.ctx ≤ (nv _).toNat ∧ (nv _).toNat < a.ctx + 64
  rw [nv_toNat (by omega)]; omega

theorem ctx_safe (k : Nat) (hk : k + 8 ≤ 64) : SafeAcc e m a [⟨false, nv (a.ctx + k), 8⟩] := by
  have := h.ctxFits
  exact h.safe_read _ _ (by omega) (fun j hj => by rw [Nat.add_assoc]; exact h.ctx_readable _ (by omega))

theorem slotFits : a.slot + 32 ≤ 2 ^ 64 := h.entry.2.2.2.1

theorem slot_readable (k : Nat) (hk : k < 32) : readable m a (nv (a.slot + k)) := by
  have := h.slotFits
  refine Or.inr (Or.inl ?_)
  show a.slot ≤ (nv (a.slot + k)).toNat ∧ (nv (a.slot + k)).toNat < a.slot + 32
  rw [nv_toNat (by omega)]; omega

theorem slot_load {M : Mem} (ok : MemOK e m a M) (k : Nat) (hk : k + 8 ≤ 32) :
    M.readSize .q (nv (a.slot + k)) = nv (u64At m (a.slot + k)) := by
  have := h.slotFits
  refine h.load_frozen ok _ (fun j hj => ⟨by rw [Nat.add_assoc]; exact h.slot_readable _ (by omega), ?_⟩)
  obtain ⟨_, _, _, _, _, _, _, _, cSl, _⟩ := h.entry
  intro w
  apply apart_within (show Apart a.cursor 8 a.slot 32 by unfold Apart at cSl ⊢; omega) _ w
  show a.slot ≤ (nv _).toNat ∧ (nv _).toNat < a.slot + 32
  rw [nv_toNat (by omega)]; omega

theorem slot_safe (k : Nat) (hk : k + 8 ≤ 32) : SafeAcc e m a [⟨false, nv (a.slot + k), 8⟩] := by
  have := h.slotFits
  exact h.safe_read _ _ (by omega) (fun j hj => by rw [Nat.add_assoc]; exact h.slot_readable _ (by omega))

theorem slot_safe0 : SafeAcc e m a [⟨false, nv a.slot, 8⟩] := by simpa using h.slot_safe 0 (by decide)
theorem node_safe0 : SafeAcc e m a [⟨false, nv a.node, 8⟩] := by simpa using h.node_safe 0 (by decide)
theorem ctx_safe0 : SafeAcc e m a [⟨false, nv a.ctx, 8⟩] := by simpa using h.ctx_safe 0 (by decide)
theorem slot_load0 {M : Mem} (ok : MemOK e m a M) : M.readSize .q (nv a.slot) = nv (u64At m a.slot) := by
  simpa using h.slot_load ok 0 (by decide)
theorem node_load0 {M : Mem} (ok : MemOK e m a M) : M.readSize .q (nv a.node) = nv (u64At m a.node) := by
  simpa using h.node_load ok 0 (by decide)
theorem ctx_load0 {M : Mem} (ok : MemOK e m a M) : M.readSize .q (nv a.ctx) = nv (u64At m a.ctx) := by
  simpa using h.ctx_load ok 0 (by decide)

theorem rsp_sub (k : Nat) (hk : k ≤ 136) : e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv (R e - k) := by
  have r := h.rR
  rw [h.rspR]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega), nv_toNat (by omega)]
  omega

theorem stack_sub (d : Val) (hd : d.toNat ≤ 136) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have r := h.rR
  have : e.cpu.regs.get .rsp - d = nv (R e - d.toNat) := by
    rw [← h.rsp_sub d.toNat hd]; simp
  rw [this, nv_add, nv_toNat (show j < 2 ^ 64 by omega),
    show R e - d.toNat + j = R e - 136 + (136 - d.toNat + j) by omega]
  exact h.frame_stack _ (by omega)

theorem depth_sub (k : Nat) (hk : k ≤ 136) : (e.cpu.regs.get .rsp + 8 - nv (R e - k)).toNat ≤ e.bound := by
  have r := h.rR
  have b := h.bound144
  rw [h.rspR]
  rw [BitVec.toNat_sub, BitVec.toNat_add, nv_toNat (by omega), nv_toNat (by omega)]
  rw [show (8 : Val).toNat = 8 from rfl]
  by_cases c : R e + 8 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt c]
    rw [show 2 ^ 64 - (R e - k) + (R e + 8) = (8 + k) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show R e + 8 = 2 ^ 64 by omega, Nat.mod_self,
      show 2 ^ 64 - (R e - k) + 0 = 8 + k by omega, Nat.mod_eq_of_lt (by omega)]; omega

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ e.bound := h.depth_sub 136 (le_refl _)

/-! ## ENTER and the head -/

theorem sp_eq : SP e = nv (R e - 136) := rfl

def pEnter : List (Nat × Instr) := [(0, i0), (1, i1), (2, i2), (4, i4), (6, i6), (8, i8), (10, i10)]

end Setup

end Ssz.X86_64.ssz_encode_value
