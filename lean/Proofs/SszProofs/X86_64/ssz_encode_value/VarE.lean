import SszProofs.X86_64.ssz_encode_value.VarD

/-! Label 71 from the loop head to offset 818: the test against the count, the write mode
test, and in write mode the offset store (offsets 784 to 815). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- Offsets 784 to 796: the loop test falls through when `k < c`. -/
theorem var_test {ee c A k : Nat} {u : Cpu} (L : LoopV e m a u ee c A k) (hk : k < c) :
    ∃ tr t, Piece e m a u t tr 3 ∧ Base e m a t ∧ t.rip = pcAt e.link 796 ∧ t.mem = u.mem ∧
      t.regs = u.regs.set .rax (nv k) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pV1 u := by
    simp only [pV1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pV1 pA
  set ua := runPath pV1 u with hua
  have fa : ua.rip = pcAt e.link 794 ∧ Cc.ae.eval ua.flags = decide ((nv c).toNat ≤ (nv k).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv k) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind⟩
  have pj := h.jcc_base hba 794 .ae 0x52 2 l_794 878 (by decide) (by rw [ev_offset]; decide) fa.1
  have cl : c < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  have hz : decide ((nv c).toNat ≤ (nv k).toNat) = false := by
    rw [nv_toNat cl, nv_toNat (by omega)]; simp only [decide_eq_false_iff_not]; omega
  rw [fa.2.1, hz] at pj
  simp only [Bool.false_eq_true, if_false] at pj
  exact ⟨_, _, qA.append pj, hba.rip _, rfl, fa.2.2.1, fa.2.2.2.1⟩

end Setup

end Ssz.X86_64.ssz_encode_value
