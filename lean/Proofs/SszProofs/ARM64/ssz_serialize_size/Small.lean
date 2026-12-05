import SszProofs.ARM64.ssz_serialize_size.Close

/-!
`ssz_serialize_size` and `ssz_serialize`: what the rest of a run gives (`Fin`), the
BUFFER_TOO_SMALL path of the scratch check (`small_path`: B.CC taken, MOV X0, #1, LEAVE),
and the start of the other path (`to_call`: B.CC not taken, SETUP_CTX and the arguments).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- What the rest of a run from `u` gives, towards the guarantees: `n` bounds its events,
`st` is the status in X0. -/
structure Fin (e : Env) (R W : Address → Prop) (m : Bytes) (n : Nat) (u fn : State) (Lst : List Event) : Prop where
  walk : Walk e.base e.sha (ret e) u fn Lst
  good : GoodH e R W Lst
  len : Lst.length ≤ n
  back : Returned e fn
  kept : ∀ p, ¬W p → ¬stack e p → fn.mem.read8 p = m p

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem small_path (h : Off o0) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (sm : scratchSize m sc < (rootNode m t).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut o0 e.base e.state u) :
    ∃ fn Lst, Fin e R W m 9 u fn Lst ∧ fn.readReg64 (x 0) = 1#64 := by
  obtain ⟨u1, s1, c1, j1⟩ := zstep_bcond_taken (ret := ret e) (d := o0 + smO o0) c0 ho.pc (by zp) (c72 h)
    (bc_tgt h) (by rw [ho.flags, cc_iff L A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small h c1 j1.pc (al0 A) (frame_out A (fun _ h => h.elim)) (frame_perm A)
  refine ⟨fn, _, ⟨s1.walk w, (good_pev1 A (o0 + 72)).append ((good_pev1 A (o0 + smO o0)).append (good_leave A)), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, out.x0⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · intro p hw hs
    rw [out.mem, j1.mem, c0.same p (notWr A (Nat.zero_le _) id hs)]
    exact m0_byte A hs

/-- From the head to the first BL: B.CC not taken, SETUP_CTX, the slot, the cursor and the
arguments. -/
theorem to_call (h : Off o0) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut o0 e.base e.state u) :
    ∃ u2, Seg e.base e.sha (ret e) u u2 (pev e.base (o0 + 72) (S0 e.state) :: setTr o0 e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e W) u2 ∧ SetOut o0 e.base e.state u2 := by
  have r := room A
  have al := al0 A
  have df := dfacts L
  obtain ⟨u1, s1, c1, j1⟩ := zstep_bcond_next (ret := ret e) c0 ho.pc (by zp) (c72 h)
    (by rw [ho.flags, cc_iff L A]; exact decide_eq_false big)
  have hin : SetIn o0 e.base e.state u1 :=
    ⟨by rw [j1.pc], by rw [j1.mem, ho.mem], by rw [c1.sp], by rw [j1.regs, ho.x0], by rw [j1.regs, ho.x20],
      by rw [j1.regs, ho.x21], by rw [j1.regs, ho.x22], by rw [j1.regs, ho.x23]⟩
  have cW : Ctx e.base e.sha (s0 e.state) F18 (Wall e W) u1 :=
    c1.widen fun p hp => by
      rcases hp with hp | hp | hp
      · exact hp.elim
      · have := S0_toNat r.1; omega
      · exact Or.inr (Or.inr hp)
  have hf := (scr_fit L).1
  have b := big_size L big
  obtain ⟨u2, s2, c2, so⟩ := setup_steps (ret := ret e) h cW hin al
    (fun k hk => cw_scr0 L A big (by omega))
    (fun p hp => by
      rw [reg2 A] at hp
      exact scr_wall L A big (c := 0) (n := 144) (by omega) p (by rw [Nat.add_zero]; exact hp))
    (fun k hk => cw_slot0 A hk)
    (fun p hp => Or.inr (Or.inr hp))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact rdT L A (by omega))
    (by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]; exact rdT L A (by omega))
    (by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]; exact rdN L A (by omega))
  exact ⟨u2, s1.trans s2, c2, so⟩

end

end Ssz.ARM64.ssz_serialize_size
