import SszProofs.ARM64.ssz_child_level.Run
import SszProofs.ARM64.ssz_value_level.Footprint

/-!
The footprint of the events of `ssz_child_level` (`trC`), machine side: every
event has its stack base at most 128 bytes below the entry SP, calls only
`base + 128`, writes `Wr` bytes and reads `R` bytes, given the facts `MFoot`
(the frame in both, the walk fields in `Wr`, the loads in `R`) and, for the
callee's events, the callee's footprint `Good` (value_level `Footprint.lean`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- An event in the footprint. -/
structure GoodC (S tgt : BitVec 64) (R Wr : BitVec 64 → Prop) (ev : Event) : Prop where
  low : (S - ev.low).toNat ≤ 128
  target : ev.target = none ∨ ev.target = some tgt
  acc : ∀ x ∈ ev.accesses, (x.write = true → ∀ p, Within x.address x.bytes p → Wr p) ∧
    (x.write = false → ∀ p, Within x.address x.bytes p → R p)

def AllC (S tgt : BitVec 64) (R Wr : BitVec 64 → Prop) (l : List Event) : Prop := ∀ ev ∈ l, GoodC S tgt R Wr ev

section

variable {S tgt : BitVec 64} {R Wr : BitVec 64 → Prop}

theorem ac_nil : AllC S tgt R Wr [] := fun _ h => by cases h

theorem ac_cons {ev : Event} {l : List Event} (h : GoodC S tgt R Wr ev) (t : AllC S tgt R Wr l) :
    AllC S tgt R Wr (ev :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact t y hy

theorem ac_append {l r : List Event} (h : AllC S tgt R Wr l) (t : AllC S tgt R Wr r) : AllC S tgt R Wr (l ++ r) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · exact t y hy

theorem gc_plain {pc low : BitVec 64} (hl : (S - low).toNat ≤ 128) : GoodC S tgt R Wr (plainEvent pc low) :=
  ⟨hl, Or.inl rfl, fun y hy => by simp [plainEvent] at hy⟩

theorem gc_r {base A L0 : BitVec 64} {o : Nat} (hl : (S - L0).toNat ≤ 128) (h : Rd8 R A) :
    GoodC S tgt R Wr (aev base o L0 false A) := by
  refine ⟨hl, Or.inl rfl, fun y hy => ?_⟩
  simp only [aev, List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact ⟨fun hw => (by cases hw), fun _ p hp => h p hp⟩

theorem gc_w {base A L0 : BitVec 64} {o : Nat} (hl : (S - L0).toNat ≤ 128) (h : Rd8 Wr A) :
    GoodC S tgt R Wr (aev base o L0 true A) := by
  refine ⟨hl, Or.inl rfl, fun y hy => ?_⟩
  simp only [aev, List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact ⟨fun _ p hp => h p hp, fun hw => by cases hw⟩

theorem gc_pair {pc low A : BitVec 64} {w : Bool} (hl : (S - low).toNat ≤ 128)
    (h1 : Rd8 (fun p => R p ∧ Wr p) A) (h2 : Rd8 (fun p => R p ∧ Wr p) (A + 8#64)) :
    GoodC S tgt R Wr (pairEvent pc low w A) := by
  refine ⟨hl, Or.inl rfl, fun y hy => ?_⟩
  simp only [pairEvent, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨fun _ p hp => (h1 p hp).2, fun _ p hp => (h1 p hp).1⟩
  · exact ⟨fun _ p hp => (h2 p hp).2, fun _ p hp => (h2 p hp).1⟩

theorem gc_bl {base L0 : BitVec 64} {o : Nat} (hl : (S - L0).toNat ≤ 128) :
    GoodC S (base + BitVec.ofNat 64 128) R Wr (blEv base o L0) :=
  ⟨hl, Or.inr rfl, fun y hy => by simp [blEv] at hy⟩

end

/-- The loads of the scan: the `flags` of each of `n` records from `P` are bytes of `R`. -/
def ScanRd (R : BitVec 64 → Prop) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, P => Rd8 R (P + 24#64) ∧ ScanRd R n (P + 32#64)

/-- The machine facts of the footprint of a call from `s`. -/
structure MFoot (s : State) (R Wr : BitVec 64 → Prop) : Prop where
  frame : ∀ p, Within (S0 s) 128 p → R p ∧ Wr p
  walk : ∀ p, Within (cL s + 64#64) 16 p → Wr p
  rI : Rd8 R (cX s + 0#64)
  rM : Rd8 R (cL s + 0#64)
  rA : Rd8 R (cL s + 16#64)
  fixed : cM s = 1#64 → Rd8 R (cL s + 24#64) ∧ Rd8 R (cL s + 32#64)
  var : cM s = 2#64 → Rd8 R (cL s + 64#64) ∧ Rd8 R (cL s + 72#64) ∧ Rd8 R (cL s + 24#64) ∧
    ∀ k, k < nOf (m0 s) (cL s) (cI s) → Rd8 R (vAt (m0 s) k (v0Of (m0 s) (cL s) (cI s)) + 0#64)
  cont : cM s ≠ 1#64 → cM s ≠ 2#64 → cM s ≠ 4#64 → Rd8 R (cN (m0 s) (cL s) + 16#64) ∧ Rd8 R (cC s + 8#64) ∧
    Rd8 R (cL s + 24#64) ∧ Rd8 R (cR (m0 s) (cL s) (cC s) (cI s) + 8#64) ∧
    Rd8 R (cR (m0 s) (cL s) (cC s) (cI s) + 0#64) ∧ Rd8 R (cC s + 0#64)
  pos : cM s = 4#64 → Rd8 R (cN (m0 s) (cL s) + 16#64) ∧ Rd8 R (cC s + 8#64) ∧ Rd8 R (cN (m0 s) (cL s) + 8#64) ∧
    ScanRd R ((m0 s).read64 (cN (m0 s) (cL s) + 8#64)).toNat (r0Of (m0 s) (cL s) (cC s)) ∧
    Rd8 R (cL s + 24#64) ∧
    ∀ k, posIdx s = some k →
      Rd8 R (r0Of (m0 s) (cL s) (cC s) + BitVec.ofNat 64 (32 * k) + 8#64) ∧
      Rd8 R (r0Of (m0 s) (cL s) (cC s) + BitVec.ofNat 64 (32 * k) + 0#64) ∧ Rd8 R (cC s + 0#64)

section

variable {base : BitVec 64} {s : State} {R Wr : BitVec 64 → Prop}

theorem low_S0 (s : State) : (s.sp - S0 s).toNat ≤ 128 := by
  rw [S0_eq]
  have : s.sp - (s.sp + (0 - BitVec.ofNat 64 128)) = BitVec.ofNat 64 128 := by bv_omega
  rw [this]; decide

theorem low_sp (s : State) : (s.sp - s.sp).toNat ≤ 128 := by simp

theorem fr8 (F : MFoot s R Wr) (c : Nat) (hc : c + 8 ≤ 128) :
    Rd8 (fun p => R p ∧ Wr p) (S0 s + BitVec.ofNat 64 c) := fun p hp =>
  F.frame p (within_shift_n (c := c) (n := 128) (hc := hc) (hn := by norm_num) (h := hp))

theorem fr8' (F : MFoot s R Wr) (c : Nat) (hc : c + 8 ≤ 128) {A : BitVec 64} (hA : A = S0 s + BitVec.ofNat 64 c) :
    Rd8 (fun p => R p ∧ Wr p) A := by rw [hA]; exact fr8 F c hc

theorem frW (F : MFoot s R Wr) (c : Nat) (hc : c + 8 ≤ 128) {A : BitVec 64} (hA : A = S0 s + BitVec.ofNat 64 c) :
    Rd8 Wr A := fun p hp => (fr8' F c hc hA p hp).2

theorem enter_good (F : MFoot s R Wr) {tgt : BitVec 64} :
    AllC s.sp tgt R Wr (enterTrace base 624 s.sp 128) := by
  have e0 : s.sp + (0 - BitVec.ofNat 64 128) = S0 s := (S0_eq s).symm
  unfold enterTrace
  simp only [e0]
  have l1 := low_S0 s
  have l0 := low_sp s
  refine ac_cons (gc_pair l0 (fr8' F 0 (by omega) (by simp)) (fr8' F 8 (by omega) rfl)) ?_
  refine ac_cons (gc_plain l1) ?_
  refine ac_cons (gc_pair l1 (fr8' F 16 (by omega) rfl) (fr8' F 24 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 32 (by omega) rfl) (fr8' F 40 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 48 (by omega) rfl) (fr8' F 56 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 64 (by omega) rfl) (fr8' F 72 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 80 (by omega) rfl) (fr8' F 88 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  exact ac_nil

theorem leave_good (F : MFoot s R Wr) {tgt : BitVec 64} :
    AllC s.sp tgt R Wr (leaveTrace base 940 (S0 s) 128) := by
  unfold leaveTrace
  have l1 := low_S0 s
  have lsp : (s.sp - (S0 s + BitVec.ofNat 64 128)).toNat ≤ 128 := by
    rw [S0_eq, BitVec.add_assoc]; simp
  refine ac_cons (gc_pair l1 (fr8' F 80 (by omega) rfl) (fr8' F 88 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 64 (by omega) rfl) (fr8' F 72 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 48 (by omega) rfl) (fr8' F 56 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 32 (by omega) rfl) (fr8' F 40 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 16 (by omega) rfl) (fr8' F 24 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
  refine ac_cons (gc_pair l1 (fr8' F 0 (by omega) (by simp)) (fr8' F 8 (by omega) rfl)) ?_
  refine ac_cons (gc_plain lsp) ?_
  exact ac_nil

theorem loop_good {tgt : BitVec 64} (mem : Memory) :
    ∀ n v, (∀ k, k < n → Rd8 R (vAt mem k v + 0#64)) → AllC s.sp tgt R Wr (loopTr base (S0 s) mem n v)
  | 0, _, _ => by
    unfold loopTr
    exact ac_cons (gc_plain (low_S0 s)) (ac_cons (gc_plain (low_S0 s)) ac_nil)
  | n + 1, v, h => by
    unfold loopTr
    have l1 := low_S0 s
    refine ac_append ?_ (loop_good mem n _ fun k hk => by have := h (k + 1) (by omega); simpa [vAt] using this)
    refine ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 (h 0 (by omega))) ?_))
    exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil))

theorem walk8 (F : MFoot s R Wr) (c : Nat) (hc : c + 8 ≤ 16) {A : BitVec 64}
    (hA : A = cL s + 64#64 + BitVec.ofNat 64 c) : Rd8 Wr A := fun p hp => by
  rw [hA] at hp
  exact F.walk p (within_shift_n (c := c) (n := 16) (hc := hc) (hn := by norm_num) (h := hp))

theorem head_good (F : MFoot s R Wr) {tgt : BitVec 64} (rE : Rd8 R (cN (m0 s) (cL s) + 16#64))
    (rF : Rd8 R (cC s + 8#64)) :
    AllC s.sp tgt R Wr (contHead base (S0 s) (cL s) (cC s) (m0 s)) := by
  have l1 := low_S0 s
  unfold contHead
  exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 F.rA) (ac_cons (gc_r l1 rE)
    (ac_cons (gc_r l1 rF) (ac_cons (gc_plain l1) ac_nil)))))

theorem tail_good (F : MFoot s R Wr) {tgt R' : BitVec 64} (rB : Rd8 R (cL s + 24#64)) (rMO : Rd8 R (R' + 8#64))
    (rFN : Rd8 R (R' + 0#64)) (rNB : Rd8 R (cC s + 0#64)) :
    AllC s.sp tgt R Wr (contTail base (S0 s) (cL s) (cC s) R') := by
  have l1 := low_S0 s
  unfold contTail
  refine ac_cons (gc_r l1 rB) (ac_cons (gc_r l1 rMO) (ac_cons (gc_plain l1) (ac_cons (gc_w l1 (frW F 96 (by omega) rfl)) ?_)))
  refine ac_cons (gc_w l1 (frW F 104 (by omega) rfl)) (ac_cons (gc_w l1 (frW F 112 (by omega) rfl)) ?_)
  exact ac_cons (gc_r l1 rFN) (ac_cons (gc_r l1 rNB) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)))

theorem scan_good {tgt : BitVec 64} (mem : Memory) (I : BitVec 64) :
    ∀ n P, ScanRd R n P → AllC s.sp tgt R Wr (scanTr base (S0 s) mem I n P)
  | 0, _, _ => by
    unfold scanTr
    exact ac_cons (gc_plain (low_S0 s)) ac_nil
  | n + 1, P, h => by
    unfold scanTr
    have l1 := low_S0 s
    refine ac_cons (gc_plain l1) (ac_cons (gc_r l1 h.1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1)
      (ac_cons (gc_plain l1) ?_))))
    split
    · exact ac_nil
    · exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (scan_good mem I n _ h.2)))

theorem mode_good (F : MFoot s R Wr) {tgt : BitVec 64} : AllC s.sp tgt R Wr (modeTr base s) := by
  have l1 := low_S0 s
  unfold modeTr
  by_cases h1 : cM s = 1#64
  · rw [if_pos h1]
    obtain ⟨r24, r32⟩ := F.fixed h1
    unfold fieldsTrace
    refine ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 r24) (ac_cons (gc_r l1 r32) ?_)))
    refine ac_cons (gc_plain l1) (ac_cons (gc_w l1 (frW F 96 (by omega) rfl)) ?_)
    refine ac_cons (gc_w l1 (frW F 104 (by omega) rfl)) (ac_cons (gc_w l1 (frW F 112 (by omega) rfl)) ?_)
    exact ac_cons (gc_r l1 F.rA) (ac_cons (gc_plain l1) ac_nil)
  rw [if_neg h1]
  by_cases h2 : cM s = 2#64
  · rw [if_pos h2]
    obtain ⟨r64, r72, r24, rl⟩ := F.var h2
    refine ac_append (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)) ?_
    unfold varTr
    refine ac_append (ac_append (ac_append ?_ ?_) (loop_good _ _ _ rl)) ?_
    · refine ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 r64) (ac_cons (gc_r l1 r72) ?_)))
      exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)
    · split
      · exact ac_cons (gc_plain l1) (ac_cons (gc_r l1 r24) ac_nil)
      · exact ac_nil
    · unfold varEnd
      refine ac_cons (gc_w l1 (walk8 F 0 (by omega) (by simp))) ?_
      refine ac_cons (gc_w l1 (walk8 F 8 (by omega) (by rw [BitVec.add_assoc]; rfl))) ?_
      refine ac_cons (gc_w l1 (frW F 96 (by omega) rfl)) (ac_cons (gc_w l1 (frW F 104 (by omega) rfl)) ?_)
      refine ac_cons (gc_plain l1) (ac_cons (gc_w l1 (frW F 112 (by omega) rfl)) ?_)
      exact ac_cons (gc_r l1 F.rA) (ac_cons (gc_plain l1) ac_nil)
  · rw [if_neg h2]
    by_cases h4 : cM s = 4#64
    · rw [if_pos h4]
      obtain ⟨rE, rF, rLn, rSc, rB, rT⟩ := F.pos h4
      refine ac_append (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)) ?_
      unfold posTr posPre
      refine ac_append (ac_append (ac_append (head_good F rE rF) ?_) (scan_good _ _ _ _ rSc)) ?_
      · exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 rLn) (ac_cons (gc_plain l1) ac_nil)))
      · generalize hq : scanK (m0 s) (cI s) ((m0 s).read64 (cN (m0 s) (cL s) + 8#64)).toNat
          (r0Of (m0 s) (cL s) (cC s)) = r
        cases r with
        | none => exact ac_nil
        | some k =>
          obtain ⟨t1, t2, t3⟩ := rT k hq
          exact tail_good F rB t1 t2 t3
    · rw [if_neg h4]
      obtain ⟨rE, rF, rB, rMO, rFN, rNB⟩ := F.cont h1 h2 h4
      refine ac_append (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)) ?_
      unfold contTr
      refine ac_append (ac_append (head_good F rE rF) ?_) (tail_good F rB rMO rFN rNB)
      exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil)))

theorem pre_good (F : MFoot s R Wr) {tgt : BitVec 64} : AllC s.sp tgt R Wr (preTr base s) := by
  have l1 := low_S0 s
  unfold preTr
  refine ac_append (ac_append (ac_append (enter_good F) ?_) (mode_good F)) ?_
  · unfold proTrace
    exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 F.rI) (ac_cons (gc_plain l1)
      (ac_cons (gc_r l1 F.rM) ac_nil))))
  · unfold argTrace
    exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_plain l1) ac_nil))

/-- The events of the gap path (no field at the position) in the footprint. -/
theorem gap_good (F : MFoot s R Wr) {tgt : BitVec 64} :
    AllC s.sp tgt R Wr (gapTr base s ++ leaveTrace base 940 (S0 s) 128) := by
  have l1 := low_S0 s
  unfold gapTr
  refine ac_append (ac_append (ac_append (ac_append (enter_good F) ?_) (mode_good F))
    (ac_cons (gc_plain l1) ac_nil)) (leave_good F)
  unfold proTrace
  exact ac_cons (gc_plain l1) (ac_cons (gc_plain l1) (ac_cons (gc_r l1 F.rI) (ac_cons (gc_plain l1)
    (ac_cons (gc_r l1 F.rM) ac_nil))))

/-- The callee's events in our footprint. -/
theorem callee_good {u : State} {P : BitVec 64 → Prop} {tgt : BitVec 64} (hsp : (callState u blOff).sp = S0 s)
    (hP : ∀ p, P p → R p) (hL : ∀ p, Within (Lv (callState u blOff)) 80 p → Wr p)
    (g : AllGood base (callState u blOff).sp (Lv (callState u blOff)) P (trOf base (callState u blOff))) :
    AllC s.sp tgt R Wr (trOf base (callState u blOff)) := by
  intro ev hev
  have G := g ev hev
  refine ⟨by rw [G.low, hsp]; exact low_S0 s, Or.inl G.target, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := G.acc y hy
  exact ⟨fun hw p hp => hL p (h1 hw p hp), fun hw p hp => hP p (h2 hw p hp)⟩

theorem trC_good {u : State} {P : BitVec 64 → Prop} (F : MFoot s R Wr) (hsp : (callState u blOff).sp = S0 s)
    (hP : ∀ p, P p → R p) (hL : ∀ p, Within (Lv (callState u blOff)) 80 p → Wr p)
    (g : AllGood base (callState u blOff).sp (Lv (callState u blOff)) P (trOf base (callState u blOff))) :
    AllC s.sp (base + BitVec.ofNat 64 128) R Wr (trC base s u) := by
  unfold trC
  refine ac_append (pre_good F) (ac_cons (gc_bl (low_S0 s)) (ac_append (callee_good hsp hP hL g) ?_))
  exact ac_cons (gc_plain (low_S0 s)) (ac_cons (gc_plain (low_S0 s)) (leave_good F))

end

end Ssz.ARM64.ssz_child_level
