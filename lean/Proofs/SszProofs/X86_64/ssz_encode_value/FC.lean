import SszProofs.X86_64.ssz_encode_value.FB

/-! Label 41 (pass 1), offsets 403 to 432: the loop test and the test of field `k`'s
variable flag. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

def pF1 : List (Nat × Instr) := [(411, i411), (416, i416)]
theorem l_pF1 : pathListed pF1 = true := by decide +kernel
theorem l_421 : listed ev 421 [i421] = true := by decide +kernel
def pF2 : List (Nat × Instr) := [(423, i423), (427, i427)]
theorem l_pF2 : pathListed pF2 = true := by decide +kernel
def pF3 : List (Nat × Instr) := [(432, i432)]
theorem l_pF3 : pathListed pF3 = true := by decide +kernel
theorem l_440 : listed ev 440 [i440] = true := by decide +kernel

theorem shl5_toNat (k : Nat) (hk : 32 * k < 2 ^ 64) : ((nv k <<< 5) * 1 : Val).toNat = 32 * k := by
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, show (1 : Val).toNat = 1 from rfl, nv_toNat (by omega)]
  simp only [Nat.shiftLeft_eq, Nat.mul_one]
  omega

theorem fieldAddr_add (D : Descriptor) (x k : Nat) : D.fieldAddr x + 32 * k = D.fieldAddr (x + k) := by
  unfold Descriptor.fieldAddr fieldStride; rw [Nat.mul_add]; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem fk_lt {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) : (nd m a).element + k < (D m a).fieldsCount := by
  have := h.fields_le hbd; omega

set_option maxHeartbeats 8000000 in
/-- Offsets 403 to 413 with `k` below the count. -/
theorem f1_cmp {v k : Nat} {u : Cpu} (L : LoopF1 e m a u v k) (hk : k < (FS m a).length) :
    ∃ tr t, Piece e m a u t tr 3 ∧ Base e m a t ∧ t.rip = pcAt e.link 423 ∧ t.mem = u.mem ∧
      t.regs = u.regs.set .rax (nv k) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pF1 u := by
    simp only [pF1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pF1 pA
  set ua := runPath pF1 u with hua
  have fa : ua.rip = pcAt e.link 421 ∧ Cc.ae.eval ua.flags = decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv k) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 421 .ae 0x5e 2 l_421 517 (by decide) (by rw [ev_offset]; decide) fa.1
  have cl : (FS m a).length < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  have hz : decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) = false := by
    rw [nv_toNat cl, nv_toNat (by omega)]; simp only [decide_eq_false_iff_not]; omega
  rw [fa.2.1, hz] at pj
  simp only [Bool.false_eq_true, if_false] at pj
  exact ⟨_, _, qA.append pj, hba.rip _, rfl, fa.2.2.1, fa.2.2.2.1⟩

set_option maxHeartbeats 8000000 in
/-- Offsets 403 to 432: the jump to 441 for a fixed field, the fall to 434 for a variable one;
`rcx` holds the field record. -/
theorem f1_test {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu}
    (L : LoopF1 e m a u v k) (hk : k < (FS m a).length) :
    ∃ tr t, Piece e m a u t tr 7 ∧ Base e m a t ∧
      t.rip = pcAt e.link (if fieldVariable (FS m a)[k] then 442 else 449) ∧ t.mem = u.mem ∧
      t.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → t.regs.get g = u.regs.get g) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have hj := h.fk_lt hbd hk
  obtain ⟨tr0, u1, q0, hb1, rip1, mem1, regs1⟩ := h.f1_cmp L hk
  have rax1 : u1.regs.get .rax = nv k := by rw [regs1, Regs.get_set_same]
  have rbp1 : u1.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element) := by
    rw [regs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact L.rbp
  have k5 : ((nv k <<< 5) * 1 : Val).toNat = 32 * k := shl5_toNat k (by
    have := h.fieldJ_bytes hj 0 (by decide); have := h.layout.1
    unfold Descriptor.fieldAddr fieldStride at *; omega)
  have pB : PathOk e m a pF2 u1 := by
    simp only [pF2]
    ev_path [hb1.live, rip1, hb1.rsp, SP, h.text_of hb1.mem, dsp, rax1]
  obtain ⟨trB, qB⟩ := path_piece _ u1 l_pF2 pB
  set ub := runPath pF2 u1 with hub
  have fb : ub.rip = pcAt e.link 432 ∧ ub.mem = u1.mem ∧ ub.ms = none ∧ ub.flags.df = false ∧
      ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → ub.regs.get g = u1.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (ev_path [pF2, hub, hb1.live, rip1, rax1, rbp1, hb1.df, df_shift, k5, fieldAddr_add])
    intro g n1 n2
    ev_path [pF2, hub, hb1.live, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  have hbb : Base e m a ub := ⟨fb.2.2.1, fb.2.2.2.1, by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rsp,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rbx,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r12,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r13, by rw [fb.2.1]; exact hb1.mem,
    by rw [fb.2.1]; exact hb1.kind,
      by rw [fb.2.1]; exact hb1.saved⟩
  have FL := h.fieldJ_load hbb.mem hj 24 (by decide)
  have pC : PathOk e m a pF3 ub := by
    simp only [pF3]
    ev_path [hbb.live, fb.1, fb.2.2.2.2.1, FL, h.text_of hbb.mem, hbb.rsp, SP, dsp]
    exact h.fieldJ_safe hj 24 (by decide)
  obtain ⟨trC, qC⟩ := path_piece _ ub l_pF3 pC
  set uc := runPath pF3 ub with huc
  have fc : uc.rip = pcAt e.link 440 ∧ uc.mem = ub.mem ∧ uc.regs = ub.regs ∧ uc.ms = none ∧ uc.flags.df = false ∧
      Cc.e.eval uc.flags = decide ((nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 24)) &&& 1#64) = 0#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF3, huc, hbb.live, fb.1, fb.2.2.2.2.1, FL, fb.2.2.2.1, df_logic,
        ssz_get_generalized_index.e_logic]
    rfl
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2.1, by rw [fc.2.2.1]; exact hbb.rsp,
    by rw [fc.2.2.1]; exact hbb.rbx, by rw [fc.2.2.1]; exact hbb.r12, by rw [fc.2.2.1]; exact hbb.r13,
    by rw [fc.2.1]; exact hbb.mem, by rw [fc.2.1]; exact hbb.kind,
      by rw [fc.2.1]; exact hbb.saved⟩
  have pj := h.jcc_base hbc 440 .e 0x7 2 l_440 449 (by decide) (by rw [ev_offset]; decide) fc.1
  have fv : fieldVariable (FS m a)[k] = decide (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 24) % 2 = 1) := by
    rw [h.fs_get k hk]; rfl
  rw [fc.2.2.2.2.2, and1_zero _ (u64_lt _ _), ← fv] at pj
  refine ⟨_, _, ((q0.append qB).append qC).append pj, hbc.rip _, ?_, ?_, ?_, ?_⟩
  · show pcAt e.link _ = _
    cases fieldVariable (FS m a)[k] <;> rfl
  · show uc.mem = u.mem
    rw [fc.2.1, fb.2.1, mem1]
  · show uc.regs.get .rcx = _
    rw [fc.2.2.1]; exact fb.2.2.2.2.1
  · intro g n1 n2
    show uc.regs.get g = _
    rw [fc.2.2.1, fb.2.2.2.2.2 g n1 n2, regs1, Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

end Setup

end Ssz.X86_64.ssz_encode_value
