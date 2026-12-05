import SszProofs.RISCV64.ssz_deserialize_size.Facts

/-! The prologue of `ssz_deserialize_size` (linked offsets 0x1930 to 0x196a): ENTER 64, the
argument moves, the root node address, and the loads of the two sizes it compares. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The public values of one call: the entry `sp` and the values the code reads. -/
structure Pub where
  sp : Addr
  nOff : Nat
  root : Nat
  fOff : Nat
  scr : Nat
  nScr : Nat
  nSsz : Nat
  nKind : Nat
  nMem : Nat
  bOff : Nat
  bCnt : Nat

def pubOf (e : Env) (m : Bytes) (a : Args) : Pub :=
  ⟨e.cpu.reg 2, nOff m a, rootI m a, fOff m a, scr m a, nScr m a, nSsz m a,
    nKind m a, nMem m a, bOff m a, bCnt m a⟩

/-- An admissible entry of the contract with public values `P`, at load base `base`. -/
structure Good (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  base : e.base = base
  ent : entry m a
  adm : Adm e m a
  pub : pubOf e m a = P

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

theorem q1 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    (h : Run Tr base e.cpu N W R N' W' R' [.fetch ad k] 1) : RQ base e m a N W R N' W' R' [.fetch ad k] 1 :=
  ⟨h, fun x hx => by simp at hx; subst hx; exact Footprint.ok_fetch _ _⟩

theorem q2 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat} {y : Access}
    (h : Run Tr base e.cpu N W R N' W' R' [.fetch ad k, y] 1) (hy : Q e m a y) :
    RQ base e m a N W R N' W' R' [.fetch ad k, y] 1 :=
  ⟨h, fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · exact hy⟩

end

/-- A block of at most `c` instructions whose accesses and count depend only on `base`,
`a` and `P`. -/
def RunG (base : Addr) (a : Args) (P : Pub) (N : Nat) (W : Env → Bytes → List (Addr × Addr))
    (R : Env → Bytes → Regs) (N' : Nat) (W' : Env → Bytes → List (Addr × Addr)) (R' : Env → Bytes → Regs)
    (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ ∀ e m, Good base e m a P → RQ base e m a N (W e m) (R e m) N' (W' e m) (R' e m) A n

theorem RunG.ofQ {base : Addr} {a : Args} {P : Pub} {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)}
    {R R' : Env → Bytes → Regs} {A : List Access} {n c : Nat}
    (h : ∀ e m, Good base e m a P → RQ base e m a N (W e m) (R e m) N' (W' e m) (R' e m) A n) (hn : n ≤ c) :
    RunG base a P N W R N' W' R' c := ⟨A, n, hn, h⟩

theorem RunG.trans {base : Addr} {a : Args} {P : Pub} {N N1 N2 : Nat} {W W1 W2 : Env → Bytes → List (Addr × Addr)}
    {R R1 R2 : Env → Bytes → Regs} {c1 c2 : Nat} (h1 : RunG base a P N W R N1 W1 R1 c1)
    (h2 : RunG base a P N1 W1 R1 N2 W2 R2 c2) : RunG base a P N W R N2 W2 R2 (c1 + c2) := by
  obtain ⟨A1, n1, l1, r1⟩ := h1
  obtain ⟨A2, n2, l2, r2⟩ := h2
  exact ⟨A1 ++ A2, n1 + n2, by omega, fun e m g => (r1 e m g).trans (r2 e m g)⟩

theorem span_ge : 0x1b00 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgS" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_deserialize_size.span_ge; omega))

macro "addrEqS" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.reduceToNat]; omega))

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

/-! ## The entry values -/

theorem pubv {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    P.sp = e.cpu.reg 2 ∧ nOff m a = P.nOff ∧ rootI m a = P.root ∧ fOff m a = P.fOff ∧ scr m a = P.scr ∧
      nScr m a = P.nScr ∧ nSsz m a = P.nSsz := by
  have hp := g.pub
  subst hp
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The other public values. -/
theorem pubv2 {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    nKind m a = P.nKind ∧ nMem m a = P.nMem ∧ bOff m a = P.bOff ∧ bCnt m a = P.bCnt := by
  have hp := g.pub
  subst hp
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Descriptor facts the code needs: the root node lies inside the descriptor. -/
theorem desc_facts {m : Bytes} {a : Args} (ent : entry m a) :
    a.type % 8 = 0 ∧ a.type + u64At m a.type ≤ 2 ^ 64 ∧ 48 ≤ nOff m a ∧ nOff m a % 8 = 0 ∧
      rootI m a < u64At m (a.type + 16) ∧ nOff m a + 72 * u64At m (a.type + 16) ≤ u64At m a.type ∧
      48 ≤ u64At m a.type := by
  obtain ⟨hv, -⟩ := ent
  obtain ⟨h8, hfit, hno, hna, hnf, -, hff, hr, -⟩ := hv
  unfold nOff rootI
  simp only [descriptorAt, descFixed, nodeStride, fieldStride, Fits] at *
  refine ⟨h8, hfit, hno, hna, hr, by omega, by omega⟩

/-- A word of the descriptor header is readable. -/
theorem rd_desc {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) :
    ReadOk m a (a.type + k) := by
  obtain ⟨tA, tF, no, -, -, -, s48⟩ := desc_facts ent
  refine ⟨by omega, by omega, fun i hi => Or.inl ?_⟩
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

/-- A word of the root node is readable. -/
theorem rd_node {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) :
    ReadOk m a (nd m a + k) := by
  obtain ⟨tA, tF, no, noA, hr, hnc, s48⟩ := desc_facts ent
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  unfold nd
  refine ⟨by omega, by omega, fun i hi => Or.inl ?_⟩
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

/-- The size word of the scratch is readable. -/
theorem rd_scr {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.scratch := by
  obtain ⟨-, -, ⟨sA, s8, sF⟩, -⟩ := ent
  unfold Fits at sF
  refine ⟨sA, by omega, fun i hi => Or.inr (Or.inr (Or.inr ?_))⟩
  unfold Within; rw [toNat_of (by omega)]; omega

/-- A header word of the serialized `ByteList` is readable. -/
theorem rd_bl {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 16) (hk8 : k % 8 = 0) :
    ReadOk m a (a.serialized + k) := by
  obtain ⟨-, ⟨bA, b24, -, bS, bF⟩, -⟩ := ent
  unfold Fits byteListSize byteListOffset at *
  refine ⟨by omega, by omega, fun i hi => Or.inr (Or.inl ?_)⟩
  unfold Within; rw [toNat_of (by omega)]; omega

/-! ## ENTER -/

/-- The entry view: `sp`, the saved registers that the code writes, and the arguments. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21), (22, c.reg 22),
    (10, ofN a.type), (11, ofN a.serialized), (12, ofN a.scratch), (13, ofN a.size)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x1930 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (160 - 96 + 8 * k)), 2⟩)) := by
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

theorem enterRun {base : Addr} {c0 : CPU} {a : Args} (big : 160 ≤ (c0.reg 2).toNat)
    (spA : (c0.reg 2).toNat % 16 = 0)
    (canW : ∀ j, 0 < j → j ≤ 96 → c0.mem.canWrite (c0.reg 2 - BitVec.ofNat 64 j) 1 = true) :
    Run Tr base c0 0x1930 [] (view0 a c0) 0x1948 (enterWrites c0)
      (Function.update (view0 a c0) 2 (some (c0.reg 2 + -(ofN 160)))) (enterAcc base 0x1930 (c0.reg 2)) 12 := by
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
    | 5, _ => exact st.known 21 _ rfl
    | 6, _ => exact st.known 22 _ rfl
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
  obtain ⟨t, g, pt, t2, tx, tm⟩ := Ssz.RISCV64.FrameMacros.enter (F := 160) 0 pl st.auth st.pc (by imgS)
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

/-- The frame stores of ENTER lie in the stack region. -/
def InFrame (sp : Addr) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, ∃ j, 8 ≤ j ∧ j ≤ 160 ∧ w.1 = sp - ofN j

theorem InFrame.append {sp : Addr} {W1 W2 : List (Addr × Addr)} (h1 : InFrame sp W1) (h2 : InFrame sp W2) :
    InFrame sp (W1 ++ W2) := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact h1 w h
  · exact h2 w h

theorem inFrame_enter (c : CPU) : InFrame (c.reg 2) (enterWrites c) := by
  intro w hw
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact ⟨96 - 8 * k, by omega, by omega, rfl⟩

/-- A readable u64 is away from every frame store. -/
theorem away_frame {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {x : Nat} (h : ReadOk m a x)
    {W : List (Addr × Addr)} (hW : InFrame (e.cpu.reg 2) W) : Away W (ofN x) := by
  intro w hw i hi
  obtain ⟨j, hj8, hj, hwj⟩ := hW w hw
  have ns := notStack adm (h.rd i hi)
  have big : 160 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; unfold bound at this; omega
  rw [hwj, ← BitVec.ofNat_add]
  unfold Machine.stack bound at ns
  generalize e.cpu.reg 2 = sp at ns big
  by_contra hc
  apply ns
  bv_omega

end Ssz.RISCV64.ssz_deserialize_size
