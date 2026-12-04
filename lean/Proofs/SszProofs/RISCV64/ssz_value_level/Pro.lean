import SszProofs.RISCV64.ssz_value_level.Prog

/-! The prologue of `ssz_value_level`: the four slot and node loads, the depth loop
(`depth` := bit length of `chunks − 1`, 0 for no chunks), and the six stores of
`depth` and the zero fields. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference (levelDepth bitLength)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_value_level.Listed
open Ssz.RISCV64.Machine (Env)

/-- A run that also checks the footprint of its accesses. -/
def RQ (base : Addr) (e : Env) (m : Bytes) (a : Args) (N : Nat) (W : List (Addr × Addr)) (R : Regs) (N' : Nat)
    (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  Run Tr base e.cpu N W R N' W' R' A n ∧ ∀ x ∈ A, Q e m a x

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args}

theorem RQ.trans {N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)} {R R1 R2 : Regs} {A1 A2 : List Access}
    {n1 n2 : Nat} (h1 : RQ base e m a N W R N1 W1 R1 A1 n1) (h2 : RQ base e m a N1 W1 R1 N2 W2 R2 A2 n2) :
    RQ base e m a N W R N2 W2 R2 (A1 ++ A2) (n1 + n2) :=
  ⟨h1.1.trans h2.1, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩

theorem RQ.weaken {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : RQ base e m a N W R N' W' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    RQ base e m a N W R N' W' R2 A n := ⟨h.1.weaken hw, h.2⟩

/-- An instruction whose only access is its fetch. -/
theorem q1 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    (h : Run Tr base e.cpu N W R N' W' R' [.fetch ad k] 1) : RQ base e m a N W R N' W' R' [.fetch ad k] 1 :=
  ⟨h, fun x hx => by simp at hx; subst hx; exact Footprint.ok_fetch _ _⟩

/-- An instruction with one data access. -/
theorem q2 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat} {y : Access}
    (h : Run Tr base e.cpu N W R N' W' R' [.fetch ad k, y] 1) (hy : Q e m a y) :
    RQ base e m a N W R N' W' R' [.fetch ad k, y] 1 :=
  ⟨h, fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · exact hy⟩

end

theorem RunB.ofQ {base : Addr} {a : Args} {P : Pub} {N N' : Nat} {W W' : Bytes → List (Addr × Addr)}
    {R R' : Bytes → Regs} {A : List Access} {n c : Nat}
    (h : ∀ e m, Good base e m a P → RQ base e m a N (W m) (R m) N' (W' m) (R' m) A n) (hn : n ≤ c) :
    RunB base a P N W R N' W' R' c := ⟨A, n, hn, h⟩

local notation "ofN" => BitVec.ofNat 64

/-- x0, a0 = ctx, a1 = node, a2 = slot, a3 = level. -/
def fixL (a : Args) : List (Nat × Addr) :=
  [(0, 0), (10, ofN a.ctx), (11, ofN a.node), (12, ofN a.slot), (13, ofN a.level)]

/-- After the four slot and node loads. -/
def viewA (a : Args) (P : Pub) (m : Bytes) : Regs :=
  regsOf ([(30, 0), (29, ofN P.chunks), (28, ofN P.kind), (7, ofN P.form), (6, ofN (slotB m a.slot)),
    (5, ofN P.p)] ++ fixL a)

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

theorem ofN_add (x k : Nat) : ofN x + ofN k = ofN (x + k) := (BitVec.ofNat_add x k).symm

macro "img" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_value_level.span_ge; omega))

/-- The public values are the loaded words. -/
theorem pubv {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    u64At m a.slot = P.p ∧ u64At m (a.slot + 16) = P.form ∧ u64At m a.node = P.kind ∧
      u64At m (a.node + 24) = P.ssz ∧ u64At m (a.node + 56) = P.chunks ∧ u64At m (a.node + 16) = P.elem ∧
      u64At m a.ctx = P.nodes := by
  have hp := g.pub
  subst hp
  unfold pubOf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pro1 (base : Addr) (a : Args) (P : Pub) :
    RunB base a P 0x90 (fun _ => []) (fun _ => regsOf (fixL a)) 0xa6 (fun _ => []) (viewA a P) 6 := by
  exact RunB.ofQ (fun e m g => by
    have S := g.safe
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g S.slot0 (InLevel.nil _) (add0 _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g S.slot8 (InLevel.nil _) (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g S.slot16 (InLevel.nil _) (ofN_add _ _)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g S.node0 (InLevel.nil _) (add0 _)
    obtain ⟨l5, c5, v5, q5'⟩ := ldOk g S.node56 (InLevel.nil _) (ofN_add _ _)
    have V := pubv g
    refine RQ.weaken ((((((q2 (load at_0 (by img) (by decide) rfl (by decide) rfl l1 c1
        (v1.trans (by rw [V.1]))) q1').trans
      (q2 (load at_4 (by img) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
      (q2 (load at_8 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [V.2.1]))) q3')).trans
      (q2 (load at_c (by img) (by decide) rfl (by decide) rfl l4 c4 (v4.trans (by rw [V.2.2.1]))) q4')).trans
      (q2 (load at_10 (by img) (by decide) rfl (by decide) rfl l5 c5 (v5.trans (by rw [V.2.2.2.2.1]))) q5')).trans
      (q1 (liR at_14 (by img) (by decide) rfl (by decide)))) ?_
    unfold viewA fixL; wk) (le_refl _)

/-! ## The depth loop (label 1) -/

/-- The fetches of the depth loop from its head, `k` iterations. -/
def loopAcc (base : Addr) : Nat → List Access
  | 0 => [.fetch (base + ofN 0xac) 4]
  | k + 1 => [.fetch (base + ofN 0xac) 4, .fetch (base + ofN 0xb0) 4, .fetch (base + ofN 0xb4) 2,
      .fetch (base + ofN 0xb6) 2] ++ loopAcc base k

theorem bitLength_succ {x : Nat} (h : x ≠ 0) : bitLength x = bitLength (x / 2) + 1 := by
  unfold bitLength
  rw [if_neg h]
  by_cases h1 : x = 1
  · subst h1; decide
  · rw [if_neg (by omega), Ssz.Proofs.Reference.ValueLevelWalk.log2_succ x (by omega)]

theorem bitLength_le : ∀ x, x < 2 ^ 64 → bitLength x ≤ 64 := by
  intro x hx
  unfold bitLength
  split
  · omega
  · have := Nat.log2_lt (n := x) (k := 64) (by omega) |>.mpr hx; omega

theorem loop {base : Addr} {e : Env} {m : Bytes} {a : Args} {W : List (Addr × Addr)} :
    ∀ x c (R : Regs), x < 2 ^ 64 → R 0 = some 0 → R 29 = some (ofN x) → R 30 = some (ofN c) →
    RQ base e m a 0xac W R 0xb8 W
      (Function.update (Function.update R 29 (some 0)) 30 (some (ofN (c + bitLength x))))
      (loopAcc base (bitLength x)) (4 * bitLength x + 1) := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro c R hx h0 h29 h30
    by_cases x0 : x = 0
    · subst x0
      refine RQ.weaken (q1 (brT (T := 0xb8) at_1c (by img) (by decide) h29 h0 (by decide) (by decide))) ?_
      intro y v hy
      by_cases e30 : y = 30
      · subst e30; simp [bitLength] at hy; rw [h30, hy]
      · rw [Function.update_of_ne e30] at hy
        by_cases e29 : y = 29
        · subst e29; simp at hy; rw [h29, ← hy]
        · rwa [Function.update_of_ne e29] at hy
    · have step : RQ base e m a 0xac W R 0xac W _ _ _ := (((q1 (brF at_1c (by img) (by decide) h29 h0
        (by rw [tk_eq' hx]; simpa using x0))).trans
        (q1 (srliR at_20 (by img) (by decide) rfl (by decide) h29))).trans
        (q1 (addiR at_24 (by img) (by decide) rfl (by decide) (by rw [Function.update_of_ne (by decide)]; exact h30)))).trans
        (q1 (jumpR (T := 0xac) at_26 (by img) (by decide) (by decide)))
      have hs : ofN x >>> (1 : BitVec 6).toNat = ofN (x / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, toNat_of hx, toNat_of (by omega)]; rfl
      have rest := ih (x / 2) (by omega) (c + 1) (Function.update (Function.update R 29
          (some (ofN x >>> (1 : BitVec 6).toNat))) 30 (some (ofN c + 0x1))) (by omega)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h0)
        (by rw [Function.update_of_ne (by decide), Function.update_self, hs])
        (by rw [Function.update_self, BitVec.ofNat_add]; rfl)
      have hb := bitLength_succ x0
      have h := step.trans rest
      have e1 : c + 1 + bitLength (x / 2) = c + bitLength x := by omega
      have hR : (Function.update (Function.update (Function.update (Function.update R 29
          (some (ofN x >>> (1 : BitVec 6).toNat))) 30 (some (ofN c + 0x1))) 29 (some 0)) 30
          (some (ofN (c + 1 + bitLength (x / 2))))) =
          Function.update (Function.update R 29 (some 0)) 30 (some (ofN (c + bitLength x))) := by
        rw [e1]
        funext y
        simp only [Function.update_apply]
        split_ifs <;> rfl
      rw [hR] at h
      refine ⟨h.1.cast ?_ (by omega), fun z hz => h.2 z ?_⟩
      · rw [hb, loopAcc]; simp
      · rw [hb, loopAcc] at hz; simpa using hz

/-- The two loaded words of label 40 on a spine. -/
theorem pubv2 {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    u64At m (a.node + 8) = P.len ∧ u64At m (a.ctx + 8) = P.flds := by
  have hp := g.pub
  subst hp
  unfold pubOf
  exact ⟨rfl, rfl⟩

end Ssz.RISCV64.ssz_value_level
