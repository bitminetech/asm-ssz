import SszProofs.RISCV64.ssz_value_level.Facts

/-! Blocks of `ssz_value_level` whose accesses and step count depend only on the
public values `P` (`RunB`), the side conditions of its loads and stores, and the
register views as lists. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.RISCV64.VL (Regs Run St)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Machine (Env)

/-- x0 and the registers that `ssz_value_level` writes. -/
def Tr (x : Reg) : Bool := [0, 5, 6, 7, 10, 14, 15, 16, 17, 28, 29, 30, 31].contains x.toNat

/-- A register view given as a list of (register number, value). -/
def regsOf (l : List (Nat × Addr)) : Regs := fun x => l.lookup x.toNat

/-- A block of at most `c` instructions whose accesses and count depend only on
`base`, `a` and `P`; views and stores may depend on the memory. -/
def RunB (base : Addr) (a : Args) (P : Pub) (N : Nat) (W : Bytes → List (Addr × Addr)) (R : Bytes → Regs)
    (N' : Nat) (W' : Bytes → List (Addr × Addr)) (R' : Bytes → Regs) (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ ∀ e m, Good base e m a P →
    Run Tr base e.cpu N (W m) (R m) N' (W' m) (R' m) A n ∧ ∀ x ∈ A, Q e m a x

section
variable {base : Addr} {a : Args} {P : Pub}

theorem RunB.of {N N' : Nat} {W W' : Bytes → List (Addr × Addr)} {R R' : Bytes → Regs} {A : List Access}
    {n c : Nat} (h : ∀ e m, Good base e m a P →
      Run Tr base e.cpu N (W m) (R m) N' (W' m) (R' m) A n ∧ ∀ x ∈ A, Q e m a x) (hn : n ≤ c) :
    RunB base a P N W R N' W' R' c := ⟨A, n, hn, h⟩

theorem RunB.trans {N N1 N2 : Nat} {W W1 W2 : Bytes → List (Addr × Addr)} {R R1 R2 : Bytes → Regs}
    {c1 c2 : Nat} (h1 : RunB base a P N W R N1 W1 R1 c1) (h2 : RunB base a P N1 W1 R1 N2 W2 R2 c2) :
    RunB base a P N W R N2 W2 R2 (c1 + c2) := by
  obtain ⟨A1, n1, l1, r1⟩ := h1
  obtain ⟨A2, n2, l2, r2⟩ := h2
  refine ⟨A1 ++ A2, n1 + n2, by omega, fun e m g => ⟨(r1 e m g).1.trans (r2 e m g).1, ?_⟩⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (r1 e m g).2 x h
  · exact (r2 e m g).2 x h

theorem RunB.mono {N N' : Nat} {W W' : Bytes → List (Addr × Addr)} {R R' : Bytes → Regs} {c c' : Nat}
    (h : RunB base a P N W R N' W' R' c) (hc : c ≤ c') : RunB base a P N W R N' W' R' c' := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, by omega, r⟩

theorem RunB.weaken {N N' : Nat} {W W' : Bytes → List (Addr × Addr)} {R R1 R2 : Bytes → Regs} {c : Nat}
    (h : RunB base a P N W R N' W' R1 c) (hw : ∀ m x v, R2 m x = some v → R1 m x = some v) :
    RunB base a P N W R N' W' R2 c := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, l, fun e m g => ⟨(r e m g).1.weaken (hw m), (r e m g).2⟩⟩

theorem RunB.congrW {N N' : Nat} {W W1 W2 : Bytes → List (Addr × Addr)} {R R' : Bytes → Regs} {c : Nat}
    (h : RunB base a P N W R N' W1 R' c) (hw : W1 = W2) : RunB base a P N W R N' W2 R' c := by
  subst hw; exact h

end

theorem regsOf_weaken {R : Regs} {l : List (Nat × Addr)}
    (h : ∀ p ∈ l, p.1 < 32 ∧ R (BitVec.ofNat 5 p.1) = some p.2) :
    ∀ x v, regsOf l x = some v → R x = some v := by
  intro x v hx
  unfold regsOf at hx
  induction l generalizing v with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨n, w⟩ := p
    simp only [List.lookup_cons] at hx
    split at hx
    · next e =>
      simp only [Option.some.injEq] at hx
      subst hx
      have := (h (n, w) (by simp)).2
      simp only [beq_iff_eq] at e
      have ex : x = BitVec.ofNat 5 n := by rw [← e]; simp
      rw [ex]; exact this
    · exact ih (fun p hp => h p (by simp [hp])) v hx

/-- Weaken a run's end view to a view list: `wk` checks each entry. -/
macro "wk" : tactic => `(tactic| (apply Ssz.RISCV64.ssz_value_level.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | decide | rfl))

/-! ## Stores into `level` -/

/-- Every store of `W` is a u64 inside the 96 bytes at `L`. -/
def InLevel (L : Nat) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, ∃ k, k ≤ 88 ∧ k % 8 = 0 ∧ w.1 = BitVec.ofNat 64 L + BitVec.ofNat 64 k

theorem InLevel.nil (L : Nat) : InLevel L [] := by intro w h; simp at h

theorem InLevel.snoc {L : Nat} {W : List (Addr × Addr)} (h : InLevel L W) {k : Nat} (hk : k ≤ 88)
    (hk8 : k % 8 = 0) (v : Addr)
    {ad : Addr} (hd : ad = BitVec.ofNat 64 L + BitVec.ofNat 64 k) : InLevel L (W ++ [(ad, v)]) := by
  intro w hw
  rcases List.mem_append.mp hw with h' | h'
  · exact h w h'
  · simp at h'; subst h'; exact ⟨k, hk, hk8, hd⟩

theorem toNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- A load apart from `level` sees the entry memory. -/
theorem read_outside (M : Memory) {W : List (Addr × Addr)} {L x : Nat} (hW : InLevel L W)
    (hL : L + 96 ≤ 2 ^ 64) (hx : x + 8 ≤ 2 ^ 64)
    (apart : ∀ i < 8, ¬Within L levelSize (BitVec.ofNat 64 (x + i))) :
    (writes M W).read64 (BitVec.ofNat 64 x) = M.read64 (BitVec.ofNat 64 x) := by
  apply Ssz.RISCV64.Mem.writes_read64_outside
  intro w hw i hi
  obtain ⟨k, hk, -, he⟩ := hW w hw
  have ap := apart i hi
  unfold Within levelSize at ap
  rw [toNat_of (by omega)] at ap
  rw [he, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
  omega


/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {mem : Memory} {m : Bytes} (h : ∀ p, mem.read8 p = m p) (x : Nat) :
    mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Ssz.RISCV64.ContractBridge.u64At_read64 m mem h x, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- The side conditions of a load of a `ReadSafe` u64 after stores into `level`. -/
theorem ldOk {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {x : Nat}
    (h : ReadSafe m a x) {W : List (Addr × Addr)} (hW : InLevel a.level W) {ad : Addr}
    (hd : ad = BitVec.ofNat 64 x) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canRead ad 8 = true ∧
      (writes e.cpu.mem W).read64 ad = BitVec.ofNat 64 (u64At m x) ∧ Q e m a (.read ad .double) := by
  subst hd
  have lv := g.safe.lvF
  have fit := h.fit
  unfold levelSize at lv
  refine ⟨by rw [toNat_of (by omega)]; exact h.al, ?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    rw [← BitVec.ofNat_add]
    exact g.adm.readPerm _ (h.rd i hi)
  · rw [read_outside _ hW lv fit h.ap]
    exact read64_u64 g.adm.memory x
  · apply Footprint.ok_read
    intro i hi _ _
    left; rw [← BitVec.ofNat_add]; exact h.rd i hi

/-- The side conditions of a store into field `k` of `level`. -/
theorem stOk {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {k : Nat}
    (hk : k ≤ 88) (hk8 : k % 8 = 0) {ad : Addr} (hd : ad = BitVec.ofNat 64 a.level + BitVec.ofNat 64 k) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q e m a (.write ad .double) := by
  have lv := g.safe.lvF
  have la := g.safe.lvA
  unfold levelSize at lv
  rw [← BitVec.ofNat_add] at hd
  subst hd
  have hw : ∀ i < 8, writable m a (BitVec.ofNat 64 (a.level + k + i)) := by
    intro i hi
    show Within _ _ _
    unfold Within levelSize
    rw [toNat_of (by omega)]
    omega
  refine ⟨by rw [toNat_of (by omega)]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canWrite_from
    intro i hi
    rw [← BitVec.ofNat_add]
    exact (g.adm.writePerm _ (hw i hi)).2
  · apply Footprint.ok_write
    intro i hi _ _
    rw [← BitVec.ofNat_add]
    exact hw i hi

theorem span_ge : 0x1280 ≤ Ssz.RISCV64.SailRun.imageSpan := by
  unfold Ssz.RISCV64.SailRun.imageSpan Image.shaOffset; omega

local notation "ofN" => BitVec.ofNat 64

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

theorem tk_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .eq (ofN x) (ofN y) = decide (x = y) := by
  simp only [Branch.taken, beq_iff_eq]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false]
    apply decide_eq_false
    intro e; apply h
    have := congrArg BitVec.toNat e
    rwa [toNat_of hx, toNat_of hy] at this

theorem tk_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ne (ofN x) (ofN y) = decide (x ≠ y) := by
  have := tk_eq hx hy
  simp only [Branch.taken, bne, Bool.not_eq_true'] at this ⊢
  rw [this]; by_cases h : x = y <;> simp [h]

theorem tk_ltu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ltu (ofN x) (ofN y) = decide (x < y) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]


theorem tk_eq' {x : Nat} {y : Addr} (hx : x < 2 ^ 64) : Branch.taken .eq (ofN x) y = decide (x = y.toNat) := by
  have := tk_eq hx y.isLt
  rwa [show ofN y.toNat = y from by apply BitVec.eq_of_toNat_eq; rw [toNat_of y.isLt]] at this

theorem tk_ne' {x : Nat} {y : Addr} (hx : x < 2 ^ 64) : Branch.taken .ne (ofN x) y = decide (x ≠ y.toNat) := by
  have := tk_ne hx y.isLt
  rwa [show ofN y.toNat = y from by apply BitVec.eq_of_toNat_eq; rw [toNat_of y.isLt]] at this

theorem tk_ltu' {x : Nat} {y : Addr} (hx : x < 2 ^ 64) : Branch.taken .ltu y (ofN x) = decide (y.toNat < x) := by
  have := tk_ltu y.isLt hx
  rwa [show ofN y.toNat = y from by apply BitVec.eq_of_toNat_eq; rw [toNat_of y.isLt]] at this

end Ssz.RISCV64.ssz_value_level
