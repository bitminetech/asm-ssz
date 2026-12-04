import SszProofs.RISCV64.ssz_child_level.Walk

/-! The positions mode of `ssz_child_level` (local offsets 0x82 to 0xb4): the scan over the
field records of the container node for the first field whose layout position is `index`
(`flags` shifted right by 8), against `posScan` and `posAddrs`. A hit continues at the field
record (shared with fields mode, `fieldsTail`); a miss runs off the end of the table and goes to
the gap exit. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_child_level.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The address of the first field record of the container node. -/
def pb (P : Pub) : Nat := P.flds + 32 * P.elem

/-- At the scan loop head: `t1` the record `i`, `t5` the end of the table. -/
def viewS (a : Args) (P : Pub) (i : Nat) : Regs :=
  regsOf ([(6, ofN (pb P + 32 * i)), (30, ofN (pb P + 32 * P.len))] ++ coreL a P)

/-- At the field record: `t1` is the record `r`. -/
def viewQ (a : Args) (P : Pub) (r : Nat) : Regs := regsOf ([(6, ofN (pb P + 32 * r))] ++ coreL a P)

theorem tkEq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .eq (ofN x) (ofN y) = decide (x = y) := by
  simp only [Branch.taken, beq_iff_eq]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false]
    apply decide_eq_false
    intro e; apply h
    have := congrArg BitVec.toNat e
    rwa [toNat_of hx, toNat_of hy] at this

theorem shrN (f : Nat) (hf : f < 2 ^ 64) : ofN f >>> (8 : BitVec 6).toNat = ofN (f / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (by omega : f / 256 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  rfl

theorem tkEqT {f y : Nat} (hf : f < 2 ^ 64) (hy : y < 2 ^ 64) (h : f / 256 = y) :
    Branch.taken .eq (ofN f >>> (8 : BitVec 6).toNat) (ofN y) = true := by
  rw [shrN f hf, tkEq (by omega) hy]; simpa using h

theorem tkEqF {f y : Nat} (hf : f < 2 ^ 64) (hy : y < 2 ^ 64) (h : f / 256 ≠ y) :
    Branch.taken .eq (ofN f >>> (8 : BitVec 6).toNat) (ofN y) = false := by
  rw [shrN f hf, tkEq (by omega) hy]; simpa using h

theorem step32 (b i : Nat) : ofN (b + 32 * (i + 1)) = ofN (b + 32 * i) + 0x20 := by
  rw [show (0x20 : Addr) = ofN 32 from rfl, ofN_add]; congr 1

/-- The accesses of one record that the scan passes, and of the record it stops at. -/
def posMiss (base : Addr) (r : Nat) : List Access :=
  [.fetch (base + ofN 0x2c0) 4, .fetch (base + ofN 0x2c4) 4, .read (ofN r + 0x18) .double,
    .fetch (base + ofN 0x2c8) 4, .fetch (base + ofN 0x2cc) 4, .fetch (base + ofN 0x2d0) 4,
    .fetch (base + ofN 0x2d4) 2]

def posHit (base : Addr) (r : Nat) : List Access :=
  [.fetch (base + ofN 0x2c0) 4, .fetch (base + ofN 0x2c4) 4, .read (ofN r + 0x18) .double,
    .fetch (base + ofN 0x2c8) 4, .fetch (base + ofN 0x2cc) 4]

/-- The accesses of the scan: `b` is true when it stops at a record, false when it runs off the end. -/
def posAcc (base : Addr) : List Nat → Bool → List Access
  | [], _ => [.fetch (base + ofN 0x2c0) 4]
  | r :: rs, b => if rs = [] ∧ b = true then posHit base r else posMiss base r ++ posAcc base rs b

theorem posAddrs_hit (m : Bytes) (b len idx i : Nat) (hi : i < len) (h : u64At m (b + 32 * i + 24) / 256 = idx) :
    posAddrs m b len idx i = [b + 32 * i] := by
  rw [posAddrs, if_pos hi, if_pos h]

theorem posAddrs_miss (m : Bytes) (b len idx i : Nat) (hi : i < len) (h : ¬u64At m (b + 32 * i + 24) / 256 = idx) :
    posAddrs m b len idx i = (b + 32 * i) :: posAddrs m b len idx (i + 1) := by
  rw [posAddrs, if_pos hi, if_neg h]

theorem posScan_hit (m : Bytes) (b len idx i : Nat) (hi : i < len) (h : u64At m (b + 32 * i + 24) / 256 = idx) :
    posScan m b len idx i = i := by
  rw [posScan, if_pos hi, if_pos h]

theorem posScan_miss (m : Bytes) (b len idx i : Nat) (hi : i < len) (h : ¬u64At m (b + 32 * i + 24) / 256 = idx) :
    posScan m b len idx i = posScan m b len idx (i + 1) := by
  rw [posScan, if_pos hi, if_neg h]

theorem posScan_end (m : Bytes) (b len idx i : Nat) (hi : ¬i < len) : posScan m b len idx i = len := by
  rw [posScan, if_neg hi]

theorem posAddrs_end (m : Bytes) (b len idx i : Nat) (hi : ¬i < len) : posAddrs m b len idx i = [] := by
  rw [posAddrs, if_neg hi]

theorem posScan_le (m : Bytes) (b len idx : Nat) : ∀ n i, len - i = n → i ≤ len → i ≤ posScan m b len idx i ∧
    posScan m b len idx i ≤ len := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    rw [posScan_end m b len idx i (by omega)]; omega
  | succ n ih =>
    intro i hn hi
    by_cases hc : u64At m (b + 32 * i + 24) / 256 = idx
    · rw [posScan_hit m b len idx i (by omega) hc]; omega
    · rw [posScan_miss m b len idx i (by omega) hc]
      have := ih (i + 1) (by omega) (by omega)
      omega

theorem posAddrs_ne (m : Bytes) (b len idx i : Nat) (hi : i < len) : posAddrs m b len idx i ≠ [] := by
  rw [posAddrs, if_pos hi]; simp

/-- Two memories that agree on the `flags` words the scan reads give the same scan. -/
theorem posScan_congr (m₁ m₂ : Bytes) (b len idx : Nat) :
    ∀ n i, len - i = n → (∀ r ∈ posAddrs m₁ b len idx i, u64At m₁ (r + 24) = u64At m₂ (r + 24)) →
      posScan m₁ b len idx i = posScan m₂ b len idx i ∧ posAddrs m₁ b len idx i = posAddrs m₂ b len idx i := by
  intro n
  induction n with
  | zero =>
    intro i hn _
    rw [posScan_end m₁ b len idx i (by omega), posScan_end m₂ b len idx i (by omega),
      posAddrs_end m₁ b len idx i (by omega), posAddrs_end m₂ b len idx i (by omega)]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro i hn h
    have hlt : i < len := by omega
    have h0 : u64At m₁ (b + 32 * i + 24) = u64At m₂ (b + 32 * i + 24) := h _ (by rw [posAddrs, if_pos hlt]; simp)
    by_cases hc : u64At m₁ (b + 32 * i + 24) / 256 = idx
    · have hc2 : u64At m₂ (b + 32 * i + 24) / 256 = idx := by rw [← h0]; exact hc
      rw [posScan_hit m₁ b len idx i hlt hc, posScan_hit m₂ b len idx i hlt hc2,
        posAddrs_hit m₁ b len idx i hlt hc, posAddrs_hit m₂ b len idx i hlt hc2]
      exact ⟨rfl, rfl⟩
    · have hc2 : ¬u64At m₂ (b + 32 * i + 24) / 256 = idx := by rw [← h0]; exact hc
      rw [posScan_miss m₁ b len idx i hlt hc, posScan_miss m₂ b len idx i hlt hc2,
        posAddrs_miss m₁ b len idx i hlt hc, posAddrs_miss m₂ b len idx i hlt hc2]
      obtain ⟨e1, e2⟩ := ih (i + 1) (by omega) (fun r hr => h r (by
        rw [posAddrs, if_pos hlt, if_neg hc]; exact List.mem_cons_of_mem _ hr))
      exact ⟨e1, by rw [e2]⟩

/-- The scan loop from record `i`. -/
theorem posLoop {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hm : P.mode = modePositions) :
    ∀ n i, P.len - i = n → i ≤ P.len → (∀ r ∈ posAddrs m (pb P) P.len P.idx i, ReadOk m a (r + 24)) →
      (posScan m (pb P) P.len P.idx i < P.len →
        RQ base e m a 0x2c0 (W0 e m) (viewS a P i) 0x2e8 (W0 e m) (viewQ a P (posScan m (pb P) P.len P.idx i))
          (posAcc base (posAddrs m (pb P) P.len P.idx i) true) (6 * (posScan m (pb P) P.len P.idx i - i) + 4)) ∧
      (¬posScan m (pb P) P.len P.idx i < P.len →
        RQ base e m a 0x2c0 (W0 e m) (viewS a P i) 0x318 (W0 e m) (viewS a P P.len)
          (posAcc base (posAddrs m (pb P) P.len P.idx i) false) (6 * (P.len - i) + 1)) := by
  have S := g.safe
  have V := pubv g
  have IF := inFrame_enterP g
  have idl : P.idx < 2 ^ 64 := by rw [← (pubv g).2.1]; exact u64_lt _ _
  have endl : pb P + 32 * P.len < 2 ^ 64 := by have := S.posEnd hm; unfold pb; omega
  intro n
  induction n with
  | zero =>
    intro i hn hi hr
    have hi' : i = P.len := by omega
    subst hi'
    have hnf : ¬posScan m (pb P) P.len P.idx P.len < P.len := by
      rw [posScan_end m _ _ _ _ (by omega)]; omega
    refine ⟨fun h => absurd h hnf, fun _ => ?_⟩
    rw [posAddrs_end m _ _ _ _ (by omega)]
    refine RQ.cast (RQ.weaken (q1 (brT at_a0 (by img) (by decide) rfl rfl
      (tk_geu_t (x := pb P + 32 * P.len) (y := pb P + 32 * P.len) endl endl (le_refl _)) (by decide))) ?_) rfl (by omega)
    · intro x v hx; exact hx
  | succ n ih =>
    intro i hn hi hr
    have hlt : i < P.len := by omega
    have hrd : ReadOk m a (pb P + 32 * i + 24) := hr _ (by
      rw [posAddrs, if_pos hlt]; simp)
    have iL : pb P + 32 * i < pb P + 32 * P.len := by omega
    have iL' : pb P + 32 * i < 2 ^ 64 := by omega
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g hrd (away_frameP g hrd IF) (ofN_add _ _)
    have fl : u64At m (pb P + 32 * i + 24) < 2 ^ 64 := u64_lt _ _
    by_cases hc : u64At m (pb P + 32 * i + 24) / 256 = P.idx
    · rw [posScan_hit m _ _ _ _ hlt hc, posAddrs_hit m _ _ _ _ hlt hc]
      refine ⟨fun _ => ?_, fun h => absurd hlt h⟩
      refine RQ.cast (RQ.weaken ((((
        q1 (brF at_a0 (by img) (by decide) rfl rfl (tk_geu_f iL' endl iL))).trans
        (q2 (load at_a4 (by img) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
        (q1 (srliR at_a8 (by img) (by decide) rfl (by decide) rfl))).trans
        (q1 (brT at_ac (by img) (by decide) rfl rfl (tkEqT fl idl hc) (by decide)))) ?_) ?_ (by omega)
      · unfold viewQ coreL coreS fixL; wk
      · simp [posAcc, posHit]
    · rw [posScan_miss m _ _ _ _ hlt hc, posAddrs_miss m _ _ _ _ hlt hc]
      have rest := ih (i + 1) (by omega) (by omega) (fun r hr' => hr r (by
        rw [posAddrs, if_pos hlt, if_neg hc]; exact List.mem_cons_of_mem _ hr'))
      have step : RQ base e m a 0x2c0 (W0 e m) (viewS a P i) 0x2c0 (W0 e m) (viewS a P (i + 1))
          (posMiss base (pb P + 32 * i)) 6 := by
        refine RQ.cast (RQ.weaken ((((((
          q1 (brF at_a0 (by img) (by decide) rfl rfl (tk_geu_f iL' endl iL))).trans
          (q2 (load at_a4 (by img) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
          (q1 (srliR at_a8 (by img) (by decide) rfl (by decide) rfl))).trans
          (q1 (brF at_ac (by img) (by decide) rfl rfl (tkEqF fl idl hc)))).trans
          (q1 (addiR at_b0 (by img) (by decide) rfl (by decide) rfl))).trans
          (q1 (jumpR at_b4 (by img) (by decide) (by decide)))) ?_) ?_ rfl
        · unfold viewS coreL coreS fixL; rw [step32]; wk
        · simp [posMiss]
      constructor
      · intro hf
        refine RQ.cast (step.trans (rest.1 hf)) ?_ (by have := (posScan_le m (pb P) P.len P.idx _ (i + 1) rfl (by omega)).1; omega)
        have hne := posAddrs_ne m (pb P) P.len P.idx (i + 1) (by
          have := (posScan_le m (pb P) P.len P.idx _ (i + 1) rfl (by omega)).1; omega)
        simp [posAcc, hne]
      · intro hf
        refine RQ.cast (step.trans (rest.2 hf)) ?_ (by omega)
        simp [posAcc]

/-- From the mode test to the scan loop head. -/
theorem posHead (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x2c0 W0 (fun _ _ => viewS a P 0) 13 := by
  have h1 : P.mode ≠ modeFixed := by rw [hm]; decide
  have h2 : P.mode ≠ modeVariable := by rw [hm]; decide
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have X := pub_ef g h1 h2
    have Y := pub_pos g hm
    have S := g.safe
    have ml := mode_lt g
    have IF := inFrame_enterP g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_level g.ent (k := 16) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 16) (by decide) (by decide)) IF) (ofN_add _ _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (S.elem h1 h2) (away_frameP g (S.elem h1 h2) IF) (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g (S.len hm) (away_frameP g (S.len hm) IF) (ofN_add _ _)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g (S.ctx8 h1 h2) (away_frameP g (S.ctx8 h1 h2) IF) (ofN_add _ _)
    have e6 : ofN (pb P + 32 * 0) = (ofN P.elem <<< (5 : BitVec 6).toNat) + ofN P.flds := by
      rw [show (5 : BitVec 6).toNat = 5 from rfl, shl5, ofN_add]; congr 1; unfold pb; omega
    have e30 : ofN (pb P + 32 * P.len) =
        (ofN P.len <<< (5 : BitVec 6).toNat) + ((ofN P.elem <<< (5 : BitVec 6).toNat) + ofN P.flds) := by
      rw [show (5 : BitVec 6).toNat = 5 from rfl, shl5, shl5, ofN_add, ofN_add]; congr 1; unfold pb; omega
    refine RQ.weaken (((((((((((((
      q1 (brT at_28 (by img) (by decide) rfl rfl (tk_ne_t (y := 1) ml (by decide) h1) (by decide))).trans
      (q1 (liR at_46 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT at_48 (by img) (by decide) rfl rfl (tk_ne_t (y := 2) ml (by decide) h2) (by decide)))).trans
      (q1 (liR at_82 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_84 (by img) (by decide) rfl rfl (tk_ne_f (y := 4) ml (by decide) hm)))).trans
      (q2 (load at_88 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q2 (load at_8c (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [X.1]))) q2')).trans
      (q2 (load at_90 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [Y.1]))) q3')).trans
      (q2 (load at_94 (by img) (by decide) rfl (by decide) rfl l4 c4 (v4.trans (by rw [X.2]))) q4')).trans
      (q1 (slliR at_98 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (addR at_9a (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q1 (slliR at_9c (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (addR at_9e (by img) (by decide) rfl (by decide) rfl rfl))) ?_
    unfold viewS coreL coreS fixL; rw [e6, e30]; wk) (le_refl _)

/-- The scan finds a record: from the loop head to the record. -/
theorem posFound (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hf : P.hit < P.len) :
    RunG base a P 0x2c0 W0 (fun _ _ => viewS a P 0) 0x2e8 W0 (fun _ _ => viewT a P) (6 * P.hit + 4) := by
  refine ⟨posAcc base P.ps true, 6 * P.hit + 4, le_refl _, fun e m g => ?_⟩
  have Y := pub_pos g hm
  have hr : ∀ r ∈ posAddrs m (pb P) P.len P.idx 0, ReadOk m a (r + 24) := by
    have := g.safe.scan hm
    rw [Y.2.2.2] at this
    exact this
  have hs : posScan m (pb P) P.len P.idx 0 = P.hit := by rw [Y.2.2.1]; rfl
  have ps : P.ps = posAddrs m (pb P) P.len P.idx 0 := Y.2.2.2
  obtain ⟨F, -⟩ := posLoop g hm P.len 0 (by omega) (by omega) hr
  have F' := F (by rw [hs]; exact hf)
  rw [hs] at F'
  rw [ps]
  refine RQ.cast (RQ.weaken F' ?_) rfl (by omega)
  intro x v hx
  unfold viewT at hx; unfold viewQ
  rw [show ofN (P.flds + 32 * (P.elem + P.ridx)) = ofN (pb P + 32 * P.hit) from by
    rw [Y.2.1]; congr 1; unfold pb; omega] at hx
  exact hx

/-- The scan runs off the end of the table: from the loop head to the gap exit. -/
theorem posGap (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hg : P.hit = P.len) :
    RunG base a P 0x2c0 W0 (fun _ _ => viewS a P 0) 0x318 W0 (fun _ _ => viewS a P P.len) (6 * P.len + 1) := by
  refine ⟨posAcc base P.ps false, 6 * P.len + 1, le_refl _, fun e m g => ?_⟩
  have Y := pub_pos g hm
  have hr : ∀ r ∈ posAddrs m (pb P) P.len P.idx 0, ReadOk m a (r + 24) := by
    have := g.safe.scan hm
    rw [Y.2.2.2] at this
    exact this
  have hs : posScan m (pb P) P.len P.idx 0 = P.hit := by rw [Y.2.2.1]; rfl
  have ps : P.ps = posAddrs m (pb P) P.len P.idx 0 := Y.2.2.2
  obtain ⟨-, G⟩ := posLoop g hm P.len 0 (by omega) (by omega) hr
  have G' := G (by rw [hs, hg]; omega)
  rw [ps]
  refine RQ.cast G' rfl (by omega)

/-- Positions mode, a record found: to the callee's node. -/
theorem positionsFound (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hf : P.hit < P.len) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x30a (Wmid a P) (fun _ _ => viewN a P) (13 + (6 * P.hit + 4) + 11) :=
  ((posHead base a P hm).trans (posFound base a P hm hf)).trans
    (fieldsTail base a P (by rw [hm]; decide) (by rw [hm]; decide) (fun h => by omega))

/-- Positions mode, no field at the position: to the gap exit. -/
theorem positionsGap (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hg : P.hit = P.len) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x318 W0 (fun _ _ => viewS a P P.len) (13 + (6 * P.len + 1)) :=
  (posHead base a P hm).trans (posGap base a P hm hg)

end Ssz.RISCV64.ssz_child_level
