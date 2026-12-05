import SszProofs.ARM64.ssz_deserialize.Paths2

/-!
`ssz_deserialize`: what the rest of a run gives (`Rest`), the BUFFER_TOO_SMALL exit
(`small_path`) and the end of the other paths from label 89 (`finish`): the status of the
walk, the size store and LEAVE.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- What the rest of a run from `u` gives, towards the guarantees: `n` bounds its events. -/
structure Rest (e : Env) (m : Bytes) (a : Args) (n : Nat) (u fn : State) (L : List Event) : Prop where
  walk : Walk e.base e.sha (ret e) u fn L
  good : GoodH e m a L
  len : L.length ≤ n
  back : Returned e fn
  res : spec.result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p)
  kept : ∀ p, ¬writable m a p → ¬stack e p → fn.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem small_path (he : entry m a) (A : Adm e m a)
    (sm : scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ fn L, Rest e m a 40 u fn L := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_bcond_taken (ret := ret e) (d := 8364) c0 ho.pc (by decide) i7752 (by decide)
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small c1 j1.pc (leave_ok A (Wc := fun _ => False) (B := 0) (fun _ h => h.elim))
  refine ⟨fn, _, ⟨s1.walk w, ?_, ?_, ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · exact (good_pev A 7752).append ((good_pev A 8364).append (good_leave A))
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0]; exact res_small he sm _
  · intro p hw hs
    rw [out.mem, j1.mem, ho.mem]
    exact m0_byte A hs

/-- The end of the run from label 89 when the first pass refused: X0 is the code, not 0. -/
theorem finish_err (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {t : State} (h : At89C e m a t)
    (z : t.readReg64 (.gpr 0#5) ≠ 0#64) :
    ∃ fn L, Rest e m a 40 t fn L := by
  have lo : LeaveOk e.state (Wall e m a) :=
    leave_ok A (Wc := writable m a) (B := 4384) (fun p hw hs => notStack A (Or.inr hw) hs)
  have hv := h.verdict
  obtain ⟨fn, w, out⟩ := tail_err h.ctx h.pc lo z
  refine ⟨fn, _, ⟨w, ?_, ?_, ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · exact (good_pev A 8056).append (good_leave A)
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · cases hd : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) with
    | error c =>
      rw [hd] at hv
      exact res_err he big hd (by rw [out.x0]; exact hv.1)
    | ok r => rw [hd] at hv; exact absurd hv.1 z
  · intro p hw hs
    rw [out.mem]; exact h.kept p (fun hp => hw (Or.inr hp)) hs

end

end Ssz.ARM64.ssz_deserialize
