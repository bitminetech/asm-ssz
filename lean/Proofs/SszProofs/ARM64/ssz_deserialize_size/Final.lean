import SszProofs.ARM64.ssz_deserialize_size.Paths2

/-!
`ssz_deserialize_size`: what the rest of a run gives (`Rest`), the BUFFER_TOO_SMALL exit
(`small_path`) and the end of the other paths from label 89 (`finish`): the status of the
walk, the size store and LEAVE.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2 Ssz.Reference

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

theorem size_fit (he : entry m a) : a.size + 8 ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, _, hF, _⟩ := he
  unfold Fits at hF; exact hF

theorem cw_size (he : entry m a) (A : Adm e m a) :
    ∀ k, k < 8 → (m0 e.state).canWrite (BitVec.ofNat 64 a.size + BitVec.ofNat 64 k) 1 = true := by
  intro k hk
  have sF := size_fit he
  show (s0 e.state).mem.canWrite _ 1 = true
  rw [m0_eq, enter_canWrite]
  refine (A.writePerm _ (Or.inl ?_)).2
  unfold Ssz.Layout.Within
  rw [ofNat_add64, toNat_ofNat_lt (by omega)]
  omega

theorem small_path (he : entry m a) (A : Adm e m a)
    (sm : scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ fn L, Rest e m a 40 u fn L := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_bcond_taken (ret := ret e) (d := 8888) c0 ho.pc (by decide) i8568 (by decide)
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small c1 j1.pc (leave_ok A (Wc := fun _ => False) (B := 0) (fun _ h => h.elim))
  refine ⟨fn, _, ⟨s1.walk w, ?_, ?_, ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · exact (good_pev A 8568).append ((good_pev A 8888).append (good_leave A))
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0]; exact res_small he sm _
  · intro p hw hs
    rw [out.mem, j1.mem, ho.mem]
    exact m0_byte A hs

/-- Events from the final status check, including the size store on success. -/
def finishTrace (base : BitVec 64) (s : State) (ok : Bool) : List Event :=
  if ok then
    [pev base 8872 (S0 s), aev base 8876 (S0 s) true (rZ s + 0#64), pev base 8880 (S0 s),
      pev base 8884 (S0 s)] ++ leaveTrace base 8892 (S0 s) 160
  else
    pev base 8872 (S0 s) :: leaveTrace base 8892 (S0 s) 160

/-- The end of the run from label 89: X0 holds the status of the walk. -/
theorem finish_trace (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {t : State} (h : At89C e m a t) :
    ∃ fn, Rest e m a 40 t fn (finishTrace e.base e.state (decide (t.readReg64 (.gpr 0#5) = 0#64))) := by
  have lo : LeaveOk e.state (Wall e m a) :=
    leave_ok A (Wc := writable m a) (B := 4384) (fun p hw hs => notStack A (Or.inr hw) hs)
  have sF := size_fit he
  by_cases z : t.readReg64 (.gpr 0#5) = 0#64
  · have hv := h.verdict
    cases hd : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) with
    | error c => rw [hd] at hv; exact absurd z hv.2
    | ok r =>
      rw [hd] at hv
      obtain ⟨_, x26, r2⟩ := hv
      have wz : t.mem.canWrite (rZ e.state + 0#64) 8 = true := by
        rw [reg3 A]
        exact canWrite_range t.mem _ 8 0 8 (by omega) (fun k hk => by
          rw [(h.ctx.keep _).2]; exact cw_size he A k hk)
      obtain ⟨fn, w, out, memF⟩ := tail_ok h.ctx h.pc lo z h.x22 wz (fun p hp => by
        rw [reg3 A, BitVec.add_zero] at hp
        exact Or.inl (Or.inl ((within_nat_iff sF p).mp hp)))
      rw [decide_eq_true z]
      refine ⟨fn, ⟨w, ?_, ?_, ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
      · refine Good.append ?_ (good_leave A)
        apply good_of_own; intro ev hev
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · exact ok_pev A
        · rw [reg3 A, BitVec.add_zero]
          exact ok_wr A sF (fun p hp => Or.inl hp)
        · exact ok_pev A
        · exact ok_pev A
      · simp [finishTrace, leaveTrace] <;> omega
      · apply res_top he big (m' := fun p => fn.mem.read8 p)
        rw [hd]
        have x0v : (fn.readReg64 (x 0)).toNat = Status.OK := by rw [out.x0]; rfl
        refine ⟨x0v, ?_⟩
        unfold HoldsU64
        refine ⟨r2, ?_⟩
        rw [u64At_read64 _ fn.mem (fun _ => rfl), memF, reg3 A, BitVec.add_zero, read64_write64_same, x26,
          toNat_ofNat_lt r2]
      · intro p hw hs
        have hn : ¬Ssz.ARM64.Within (rZ e.state + 0#64) 8 p := by
          rw [reg3 A, BitVec.add_zero, within_nat_iff sF]; exact fun h' => hw (Or.inl h')
        rw [memF, read8_write64_out _ _ _ _ hn]
        exact h.kept p hw hs
  · have hv := h.verdict
    obtain ⟨fn, w, out⟩ := tail_err h.ctx h.pc lo z
    rw [decide_eq_false z]
    refine ⟨fn, ⟨w, ?_, ?_, ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
    · exact (good_pev A 8872).append (good_leave A)
    · simp [finishTrace, leaveTrace] <;> omega
    · apply res_top he big (m' := fun p => fn.mem.read8 p)
      cases hd : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) with
      | error c => rw [hd] at hv; rw [out.x0]; exact hv.1
      | ok r => rw [hd] at hv; exact absurd hv.1 z
    · intro p hw hs
      rw [out.mem]; exact h.kept p hw hs


/-- The end of the run from label 89, with its trace hidden. -/
theorem finish (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {t : State} (h : At89C e m a t) :
    ∃ fn L, Rest e m a 40 t fn L := by
  obtain ⟨fn, result⟩ := finish_trace he A big h
  exact ⟨fn, _, result⟩

end

end Ssz.ARM64.ssz_deserialize_size
