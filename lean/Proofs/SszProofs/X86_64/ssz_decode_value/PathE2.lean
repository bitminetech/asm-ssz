import SszProofs.X86_64.ssz_decode_value.PathE1

/-! Group (e) on x86-64: reads (safety and values) and label 50's head (offsets 1360 to 1390).

- `Setup.rdN`: a word of a node record through a register that holds its address.
- `Setup.rdS`: a local of the frame. `Setup.rdC`: a cursor word. `Setup.rdX`: a ctx word.
- `Setup.e_head`: 1360 to 1384: the element's node address, its `ssz_size`, the local 0x48; to
  label 60 (1619) when the element's size is 0, else to 1390. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub e_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step)
open Ssz.X86_64.ssz_get_generalized_index (sub_cf)

theorem b_sub (a b : Val) (f : Flags) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, sub_cf]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sf1 {A : Val} {w : Bool} {nb : Nat}
    (hs : ∀ j < nb, stack e (A + BitVec.ofNat 64 j) ∨ code e.link (A + BitVec.ofNat 64 j) ∨
      Allowed m a w (A + BitVec.ofNat 64 j)) : SafeAcc e (Allowed m a) [⟨w, A, nb⟩] := by
  intro acc hacc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
  subst hacc
  exact hs j hj

/-- A word of a node record, read through a register holding the node's address. -/
theorem rdN {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) {jn : Nat} (hj : jn < (D m a).nodesCount)
    {b : Val} (hb : b = nv ((D m a).nodeAddr jn)) (k : Nat) (hk : k + 8 ≤ 72) :
    SafeAcc e (Allowed m a) [⟨false, b + BitVec.ofNat 64 k, 8⟩] ∧
      s.mem.readSize .q (b + BitVec.ofNat 64 k) = nv (u64At m ((D m a).nodeAddr jn + k)) := by
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl ?_)))), ?_⟩
  · rw [hb]
    rw [show nv ((D m a).nodeAddr jn) + BitVec.ofNat 64 k + BitVec.ofNat 64 i =
      nv ((D m a).nodeAddr jn + k) + BitVec.ofNat 64 i by rw [← BitVec.ofNat_add]]
    exact h.node_safe hj k hk i hi
  · rw [hb, ← BitVec.ofNat_add]
    exact h.node_word g.cur hj k hk

/-- A local of the frame. -/
theorem rdS {s : Cpu} (co : Core e m a s) (d : Nat) (hd : d + 8 ≤ 168) :
    SafeAcc e (Allowed m a) [⟨false, s.regs.get .rsp + BitVec.ofNat 64 d, 8⟩] ∧
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 d) = lw e s d := by
  refine ⟨h.sf1 (fun i hi => Or.inl ?_), by rw [h.rsp_add co]⟩
  rw [co.fr.rsp]; exact h.stack_local d hd i hi

/-- The word `pos` of the cursor, through R13. -/
theorem rdC0 {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) :
    SafeAcc e (Allowed m a) [⟨false, s.regs.get .r13 + 0x0#64, 8⟩] ∧
      s.mem.readSize .q (s.regs.get .r13 + 0x0#64) = nv st.pos := by
  have co := g.core
  rw [co.fr.r13]
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl (h.cursor_readable _ (h.cursor_byte 0 i (Or.inl rfl) hi)))))), ?_⟩
  rw [BitVec.add_zero, u64_read s.mem.read s.mem (fun _ => rfl), g.cur.pos]

/-- The word `next` of the cursor, through R13. -/
theorem rdC8 {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) :
    SafeAcc e (Allowed m a) [⟨false, s.regs.get .r13 + 0x8#64, 8⟩] ∧
      s.mem.readSize .q (s.regs.get .r13 + 0x8#64) = nv st.next := by
  have co := g.core
  rw [co.fr.r13]
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl (h.cursor_readable _ (h.cursor_byte 8 i (Or.inr rfl) hi)))))), ?_⟩
  rw [h.cur8']
  exact g.cur.nextWord

/-- A word of the context, through RBX. -/
theorem rdX {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) (k : Nat) (hk : k + 8 ≤ 64) :
    SafeAcc e (Allowed m a) [⟨false, s.regs.get .rbx + BitVec.ofNat 64 k, 8⟩] ∧
      s.mem.readSize .q (s.regs.get .rbx + BitVec.ofNat 64 k) = nv (u64At m (a.ctx + k)) := by
  have co := g.core
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  rw [co.rbx]
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl ?_)))), ?_⟩
  · rw [show nv a.ctx + BitVec.ofNat 64 k + BitVec.ofNat 64 i = nv (a.ctx + k + i) by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]]
    left; right; left
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  · rw [show nv a.ctx + BitVec.ofNat 64 k = nv (a.ctx + k) by rw [← BitVec.ofNat_add]]
    apply h.shared_word g.cur (a.ctx + k) (by omega)
    intro q hq
    right; left; unfold Within at hq ⊢; omega

/-- The node of the call is its own record. -/
theorem selfN {s : Cpu} (co : Core e m a s) : s.regs.get .r12 = nv ((D m a).nodeAddr (nodeIndex m a)) := by
  rw [co.r12, node_self h.entry]

theorem nodeIdx_lt : nodeIndex m a < (D m a).nodesCount :=
  Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry

end Setup

end Ssz.X86_64.ssz_decode_value
