import SszProofs.X86_64.ssz_encode_value.Run60

/-! Label 20 (offsets 0x7d to 0x98): a fixed-size vector at `p`, its `length` elements in
place; the jump to label 60. The register form of the `NODE` macro. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

def pVec : List (Nat × Instr) := [(133, i133), (138, i138), (142, i142), (145, i145), (150, i150), (155, i155)]
theorem l_pVec : pathListed pVec = true := by decide +kernel
theorem l_160 : listed ev 160 [i160] = true := by decide +kernel
theorem ex130 (s : Cpu) : extraAccesses i138 s = [] := by simp [extraAccesses, Crypto.X86_64.operandAccess]
theorem ex347 (s : Cpu) : extraAccesses i355 s = [] := by simp [extraAccesses, Crypto.X86_64.operandAccess]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `NODE`: node number `x` times 72 plus `ctx.nodes` is the node's address. -/
theorem node_ptr (x : Nat) : nv x * 0x48#64 + nv (u64At m a.ctx) = nv ((D m a).nodeAddr x) := by
  have hc : u64At m a.ctx = a.desc + (D m a).nodesOffset := h.entry.1.2.2.2.1
  have hb : (D m a).base = a.desc := rfl
  unfold Descriptor.nodeAddr nodeStride
  rw [hc, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- Label 20 to label 60. -/
theorem vec_run (hf : (sl m a).form = 0) (hs : (nd m a).sszSize ≠ 0) (hk : (nd m a).kind ≠ kindContainer)
    (hv : (nd m a).kind = kindVector) {u : Cpu} (V : AtVec e m a u (sl m a).p) :
    ∃ tr t, Piece e m a u t tr 7 ∧ At60 e m a t (nd m a).element (nd m a).length (sl m a).p ∧
      encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems (nd m a).element (nd m a).length (sl m a).p := by
  have hb := V.base
  have r := h.rR
  have hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems (nd m a).element (nd m a).length (sl m a).p := by
    have hf' : (slotRef m a).form = formPlace := hf
    unfold encBody
    rw [if_neg (by rw [hf']; decide), if_neg hs, if_neg hk, if_pos hv]
  have E16 := h.node_load hb.mem 16 (by decide)
  rw [h.element_eq] at E16
  have L8 := h.node_load hb.mem 8 (by decide)
  rw [h.length_eq] at L8
  have C0 := h.ctx_load0 hb.mem
  have pl : (sl m a).p < 2 ^ 64 := u64_lt _ _
  have pA : PathOk e m a pVec u := by
    simp only [pVec]
    ev_path [hb.live, V.rip, hb.rsp, hb.r12, hb.rbx, h.text_of hb.mem, h.depth_sub 136 (by decide), SP, E16,
      L8, C0, ex130]
    have m1 := h.memOK_store hb.mem 40 (by decide) (nv (nd m a).length)
    exact ⟨h.node_safe 16 (by decide), h.ctx_safe0, h.node_safe 8 (by decide), h.safe_frame true 40 8 (by decide),
      h.text_of m1, h.safe_frame true 48 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pVec pA
  set ua := runPath pVec u with hua
  set M := (u.mem.writeSize .q (nv (R e - 136 + 40)) (nv (nd m a).length)).writeSize .q (nv (R e - 136 + 48))
    (nv (sl m a).p) with hM
  have fa : ua.rip = pcAt e.link 160 ∧ ua.mem = M ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rbp = nv (nd m a).element * 0x48#64 + nv (u64At m a.ctx) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pVec, hua, hb.live, V.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, SP, E16, L8, C0, hb.df, df_mul, df_add,
        V.r14]
    all_goals rfl
  rw [h.node_ptr] at fa
  have hba : Base e m a ua := ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact h.memOK_store (h.memOK_store hb.mem 40 (by decide) _) 48 (by decide) _,
    by rw [fa.2.1, hM, h.local_other _ 48 32 (by omega) (by omega) (by omega),
      h.local_other _ 40 32 (by omega) (by omega) (by omega)]; exact hb.kind,
      by rw [fa.2.1, hM, h.local_other _ 48 72 (by omega) (by omega) (by omega),
      h.local_other _ 40 72 (by omega) (by omega) (by omega)]; exact hb.saved⟩
  have pj := h.jmp_base hba 160 0x1fa 5 l_160 671 (by decide) (by rw [ev_offset]; decide) fa.1
  have ll : (nd m a).length < 2 ^ 64 := by rw [← h.length_eq]; exact u64_lt _ _
  refine ⟨_, _, qA.append pj, ⟨hba.rip _, rfl, fa.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩, hbd⟩
  · show u64At ua.mem.read _ = _
    rw [fa.2.1, hM, h.local_other _ 48 40 (by omega) (by omega) (by omega), h.local_same _ 40 (by omega),
      nv_toNat ll]
  · show u64At ua.mem.read _ = _
    rw [fa.2.1, hM, h.local_same _ 48 (by omega), nv_toNat pl]
  · show Out m a ua.mem _
    rw [fa.2.1, hM]
    exact h.out_frame (h.out_frame V.out0 (Nat.zero_le _) 40 (by omega) _) (Nat.zero_le _) 48 (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
