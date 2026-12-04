import SszProofs.RISCV64.ssz_child_level.Pub

/-! The prologue of `ssz_child_level`: ENTER 32, the four argument moves and the load of
`index`, and the mode load and test (offsets 0x11f0 to 0x1218). -/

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

theorem RQ.strengthen {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R' : Regs} {A : List Access} {n : Nat}
    (h : RQ base e m a N W R1 N' W' R' A n) (hw : ∀ x v, R1 x = some v → R x = some v) :
    RQ base e m a N W R N' W' R' A n := ⟨h.1.strengthen hw, h.2⟩

theorem RQ.congrW {N N' : Nat} {W W1 W2 : List (Addr × Addr)} {R R' : Regs} {A : List Access} {n : Nat}
    (h : RQ base e m a N W R N' W1 R' A n) (hw : W1 = W2) : RQ base e m a N W R N' W2 R' A n := by
  subst hw; exact h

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

theorem RunG.ofQ {base : Addr} {a : Args} {P : Pub} {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)}
    {R R' : Env → Bytes → Regs} {A : List Access} {n c : Nat}
    (h : ∀ e m, Good base e m a P → RQ base e m a N (W e m) (R e m) N' (W' e m) (R' e m) A n) (hn : n ≤ c) :
    RunG base a P N W R N' W' R' c := ⟨A, n, hn, h⟩

theorem span_ge : 0x1380 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "img" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_child_level.span_ge; omega))

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

theorem ofN_add (x k : Nat) : ofN x + ofN k = ofN (x + k) := (BitVec.ofNat_add x k).symm

/-! ## The public values and the entry -/

theorem pubv {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    P.sp = e.cpu.reg 2 ∧ u64At m a.index = P.idx ∧ u64At m a.level = P.mode ∧
      u64At m (a.level + 16) = P.la ∧ u64At m (a.level + 24) = P.lb ∧ u64At m (a.level + 32) = P.lc ∧
      u64At m (a.level + 64) = P.wi ∧ u64At m (a.level + 72) = P.wv := by
  have hp := g.pub
  subst hp
  simp [pubOf, idxOf_eq, lvOf_eq, levelAt]

/-- A word of `level` is readable. -/
theorem rd_level {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 88) (hk8 : k % 8 = 0) :
    ReadOk m a (a.level + k) := by
  obtain ⟨-, -, lA, lF, -⟩ := ent
  unfold Fits levelSize at lF
  refine ⟨by omega, by omega, fun i hi => Or.inr (Or.inl ?_)⟩
  unfold Within levelSize; rw [toNat_of (by omega)]; omega

theorem rd_index {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.index := by
  obtain ⟨-, -, -, -, iA, iF, -⟩ := ent
  unfold Fits at iF
  refine ⟨iA, iF, fun i hi => Or.inr (Or.inr (Or.inl ?_))⟩
  unfold Within; rw [toNat_of (by omega)]; omega

/-- The frame stores of ENTER lie in the stack region. -/
theorem inFrame_enter (c : CPU) : InFrame (c.reg 2) (enterWrites c) := by
  intro w hw
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact ⟨96 - 8 * k, by omega, by omega, rfl⟩

theorem inFrame_enterP {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    InFrame P.sp (enterWrites e.cpu) := by
  rw [(pubv g).1]; exact inFrame_enter _

theorem away_frameP {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {x : Nat}
    (h : ReadOk m a x) {W : List (Addr × Addr)} (hW : InFrame P.sp W) : Away W (ofN x) := by
  rw [(pubv g).1] at hW; exact away_frame g.adm h hW

/-- One store into word `k` of the call's slot is a frame store. -/
theorem inFrame_one (sp : Addr) {imm v : Addr} {k : Nat} (hk : k ≤ 16) (hi : imm = ofN k) :
    InFrame sp [(sp + -(ofN 128) + imm, v)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw hi
  exact ⟨128 - k, by omega, by omega, by bv_omega⟩

/-! ## ENTER -/

/-- The entry view: the saved registers that the code writes, `sp`, and the arguments. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20),
    (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.index), (13, ofN a.child)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x11f0 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (128 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_2
  | 1, _ => exact at_4
  | 2, _ => exact at_6
  | 3, _ => exact at_8
  | 4, _ => exact at_a
  | 5, _ => exact at_c
  | 6, _ => exact at_e
  | 7, _ => exact at_10
  | 8, _ => exact at_12
  | 9, _ => exact at_14
  | 10, _ => exact at_16

theorem enterRun {base : Addr} {c0 : CPU} {a : Args} (big : 128 ≤ (c0.reg 2).toNat)
    (spA : (c0.reg 2).toNat % 16 = 0)
    (canW : ∀ j, 0 < j → j ≤ 96 → c0.mem.canWrite (c0.reg 2 - BitVec.ofNat 64 j) 1 = true) :
    Run Tr base c0 0x11f0 [] (view0 a c0) 0x1208 (enterWrites c0)
      (Function.update (view0 a c0) 2 (some (c0.reg 2 + -(ofN 128)))) (enterAcc base 0x11f0 (c0.reg 2)) 12 := by
  intro pl s st
  have s2 : s.reg 2 = c0.reg 2 := st.known 2 _ rfl
  have sv : ∀ k, k < 11 → s.reg (savedReg k) = c0.reg (savedReg k) := by
    intro k hk
    match k, hk with
    | 0, _ => exact st.frame 1 rfl
    | 1, _ => exact st.known 9 _ rfl
    | 2, _ => exact st.known 18 _ rfl
    | 3, _ => exact st.known 19 _ rfl
    | 4, _ => exact st.known 20 _ rfl
    | 5, _ => exact st.frame 21 rfl
    | 6, _ => exact st.frame 22 rfl
    | 7, _ => exact st.frame 23 rfl
    | 8, _ => exact st.frame 24 rfl
    | 9, _ => exact st.frame 25 rfl
    | 10, _ => exact st.frame 26 rfl
  have hW : enterWrites s = enterWrites c0 := by
    unfold enterWrites
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range'_1] at hk
    rw [s2, sv k (by omega)]
  obtain ⟨t, g, pt, t2, tx, tm⟩ := Ssz.RISCV64.FrameMacros.enter (F := 128) 0 pl st.auth st.pc (by img)
    (by decide) (by decide) (by decide) (by rw [s2]; omega) (by rw [s2]; exact spA) at_0 listed_enter
    (by rw [s2]; exact canW)
  rw [s2] at g
  refine ⟨t, g, ⟨pt, by rw [tm, st.mem, hW]; rfl, g.auth, ?_, ?_⟩⟩
  · intro x hx
    have x2 : x ≠ 2 := by intro h; subst h; cases hx
    rw [tx x x2, st.frame x hx]
  · intro x v hx
    by_cases x2 : x = 2
    · subst x2; simp at hx; rw [t2, s2, ← hx]; rfl
    · rw [Function.update_of_ne x2] at hx
      rw [tx x x2, st.known x v hx]

/-! ## The prologue -/

/-- x0 and the four argument registers. -/
def fixL (a : Args) : List (Nat × Addr) :=
  [(0, 0), (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.index), (13, ofN a.child)]

/-- After the moves: `sp` lowered, s1 = ctx, s2 = level, s3 = index value, s4 = child. -/
def coreS (a : Args) (P : Pub) : List (Nat × Addr) :=
  [(2, P.sp + -(ofN 128)), (9, ofN a.ctx), (18, ofN a.level), (19, ofN P.idx), (20, ofN a.child)]

def coreL (a : Args) (P : Pub) : List (Nat × Addr) := coreS a P ++ fixL a

/-- x0 and the argument registers but a1. -/
def fixN (a : Args) : List (Nat × Addr) := [(0, 0), (10, ofN a.ctx), (12, ofN a.index), (13, ofN a.child)]

/-- At the mode test: t0 = mode, t1 = 1. -/
def viewM (a : Args) (P : Pub) : Regs := regsOf ([(5, ofN P.mode), (6, 1)] ++ coreL a P)

def W0 : Env → Bytes → List (Addr × Addr) := fun e _ => enterWrites e.cpu

theorem pre (base : Addr) (a : Args) (P : Pub) :
    RunG base a P 0x11f0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1218 W0 (fun _ _ => viewM a P) 18 := by
  exact RunG.ofQ (fun e m g => by
    have F := facts g.ent g.adm
    have V := pubv g
    have big : 128 ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
    have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
      intro j h0 hj
      exact (g.adm.stackPerm _ (by unfold Machine.stack bound; bv_omega)).2
    have E : RQ base e m a 0x11f0 [] (view0 a e.cpu) 0x1208 (enterWrites e.cpu)
        (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 128)))) (enterAcc base 0x11f0 P.sp) 12 := by
      rw [V.1]
      refine ⟨enterRun big F.spA canW, ?_⟩
      intro x hx
      simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
      rcases hx with rfl | ⟨k, hk, hx⟩
      · exact Footprint.ok_fetch _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Footprint.ok_fetch _ _
        · apply Footprint.ok_write
          intro i hi hs
          have hi' : i < 8 := hi
          exact absurd (by unfold Machine.stack bound slot; bv_omega) hs
    have IF := inFrame_enterP g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_index g.ent) (away_frameP g (rd_index g.ent) IF) (add0 _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (rd_level g.ent (k := 0) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 0) (by decide) (by decide)) IF) (add0 _)
    refine RQ.weaken ((((((E.trans
      (q1 (mvR at_18 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_1a (by img) (by decide) rfl (by decide) rfl))).trans
      (q2 (load at_1c (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.1]))) q1')).trans
      (q1 (mvR at_20 (by img) (by decide) rfl (by decide) rfl))).trans
      (q2 (load at_22 (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [Nat.add_zero, V.2.2.1]))) q2')).trans
      (q1 (liR at_26 (by img) (by decide) rfl (by decide)))) ?_
    unfold viewM coreL coreS fixL; rw [V.1]; wk) (le_refl _)

end Ssz.RISCV64.ssz_child_level
