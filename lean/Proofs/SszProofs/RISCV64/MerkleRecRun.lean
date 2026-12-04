import SszProofs.RISCV64.MerkleRecBase
import SszProofs.RISCV64.ContractBridge
import SszProofs.RISCV64.Mem
import SszProofs.RISCV64.FrameMacros
import SszProofs.RISCV64.LocalCallL

/-! Straight code of the recursive Merkle helpers: `VL.Run` blocks that also check the
footprint of their accesses against any predicate `Q` (`RQ`), register views as lists
(`regsOf`, tactic `wkr`), and word loads and stores of known bytes. -/

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64
open Ssz.Layout
open Ssz.RISCV64.VL (Regs Run St)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Machine (Env Bytes Address)

local notation "ofN" => BitVec.ofNat 64

/-- A run whose accesses all meet `Q`. -/
def RQ (Tr : Reg → Bool) (base : Addr) (c0 : CPU) (Q : Access → Prop) (N : Nat) (W : List (Addr × Addr)) (R : Regs)
    (N' : Nat) (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  Run Tr base c0 N W R N' W' R' A n ∧ ∀ x ∈ A, Q x

section
variable {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {Q : Access → Prop}

theorem RQ.trans {N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)} {R R1 R2 : Regs} {A1 A2 : List Access}
    {n1 n2 : Nat} (h1 : RQ Tr base c0 Q N W R N1 W1 R1 A1 n1) (h2 : RQ Tr base c0 Q N1 W1 R1 N2 W2 R2 A2 n2) :
    RQ Tr base c0 Q N W R N2 W2 R2 (A1 ++ A2) (n1 + n2) :=
  ⟨h1.1.trans h2.1, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩

theorem RQ.weaken {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : RQ Tr base c0 Q N W R N' W' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    RQ Tr base c0 Q N W R N' W' R2 A n := ⟨h.1.weaken hw, h.2⟩

theorem RQ.strengthen {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R' : Regs} {A : List Access} {n : Nat}
    (h : RQ Tr base c0 Q N W R1 N' W' R' A n) (hw : ∀ x v, R1 x = some v → R x = some v) :
    RQ Tr base c0 Q N W R N' W' R' A n := ⟨h.1.strengthen hw, h.2⟩

theorem RQ.congrW {N N' : Nat} {W W1 W2 : List (Addr × Addr)} {R R' : Regs} {A : List Access} {n : Nat}
    (h : RQ Tr base c0 Q N W R N' W1 R' A n) (hw : W1 = W2) : RQ Tr base c0 Q N W R N' W2 R' A n := by
  subst hw; exact h

theorem q1 (hf : ∀ ad k, Q (.fetch ad k)) {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    (h : Run Tr base c0 N W R N' W' R' [.fetch ad k] 1) : RQ Tr base c0 Q N W R N' W' R' [.fetch ad k] 1 :=
  ⟨h, fun x hx => by simp at hx; subst hx; exact hf _ _⟩

theorem q2 (hf : ∀ ad k, Q (.fetch ad k)) {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    {y : Access} (h : Run Tr base c0 N W R N' W' R' [.fetch ad k, y] 1) (hy : Q y) :
    RQ Tr base c0 Q N W R N' W' R' [.fetch ad k, y] 1 :=
  ⟨h, fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact hf _ _
    · exact hy⟩

end

/-- A register view given as a list of (register number, value). -/
def regsOf (l : List (Nat × Addr)) : Regs := fun x => l.lookup x.toNat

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

/-- Every register of a view list holds its value. -/
theorem regsOf_known {s : CPU} {l : List (Nat × Addr)} (h : ∀ x v, regsOf l x = some v → s.reg x = v)
    {n : Nat} {v : Addr} (hl : l.lookup n = some v) (hn : n < 32) : s.reg (BitVec.ofNat 5 n) = v :=
  h _ _ (by unfold regsOf; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hn]; exact hl)

/-- Weaken a run's end view to a view list: `wkr` checks each entry. -/
macro "wkr" : tactic => `(tactic| (apply Ssz.RISCV64.MerkleRec.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | decide | rfl))

theorem toNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {mem : Memory} {m : Bytes} (h : ∀ p, mem.read8 p = m p) (x : Nat) :
    mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Ssz.RISCV64.ContractBridge.u64At_read64 m mem h x, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- No store of `W` touches the 8 bytes at `x`. -/
def Away (W : List (Addr × Addr)) (x : Addr) : Prop :=
  ∀ w ∈ W, ∀ i < 8, 8 ≤ (x + BitVec.ofNat 64 i - w.1).toNat

open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

/-- ENTER `F - 96` as a `Run` from the entry state `c0`. -/
theorem enterRun {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {N F : Nat} {R : Regs}
    (hsv : ∀ s : CPU, (∀ x, Tr x = false → s.reg x = c0.reg x) → (∀ x v, R x = some v → s.reg x = v) →
      ∀ k, k < 11 → s.reg (savedReg k) = c0.reg (savedReg k))
    (hs2 : R 2 = some (c0.reg 2)) (tr2 : Tr 2 = true) (hN : N + 24 ≤ imageSpan) (even : N % 2 = 0)
    (hF : 96 ≤ F) (hF' : F < 2 ^ 32) (big : 96 ≤ (c0.reg 2).toNat) (spA : (c0.reg 2).toNat % 16 = 0)
    (listed0 : localAt N = some (.base (.scalar ⟨.addi 2 2 (-(BitVec.ofNat 64 F)), 2⟩)))
    (listed : ∀ k, k < 11 → localAt (N + 2 + 2 * k) =
      some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (F - 96 + 8 * k)), 2⟩)))
    (canW : ∀ j, 0 < j → j ≤ 96 → c0.mem.canWrite (c0.reg 2 - BitVec.ofNat 64 j) 1 = true) :
    Run Tr base c0 N [] R (N + 24) (enterWrites c0) (Function.update R 2 (some (c0.reg 2 + -(ofN F))))
      (enterAcc base N (c0.reg 2)) 12 := by
  intro pl s st
  have s2 : s.reg 2 = c0.reg 2 := st.known 2 _ hs2
  have sv := hsv s st.frame st.known
  have hW : enterWrites s = enterWrites c0 := by
    unfold enterWrites
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range'_1] at hk
    rw [s2, sv k (by omega)]
  obtain ⟨t, g, pt, t2, tx, tm⟩ := Ssz.RISCV64.FrameMacros.enter (F := F) 0 pl st.auth st.pc hN
    even hF hF' (by rw [s2]; omega) (by rw [s2]; exact spA) listed0 listed (by rw [s2]; exact canW)
  rw [s2] at g
  refine ⟨t, g, ⟨pt, by rw [tm, st.mem, hW]; rfl, g.auth, ?_, ?_⟩⟩
  · intro x hx
    have x2 : x ≠ 2 := by intro h; subst h; rw [tr2] at hx; cases hx
    rw [tx x x2, st.frame x hx]
  · intro x v hx
    by_cases x2 : x = 2
    · subst x2; simp at hx; rw [t2, s2, ← hx]; rfl
    · rw [Function.update_of_ne x2] at hx
      rw [tx x x2, st.known x v hx]

/-- Two nonempty byte ranges with no common byte are apart. -/
theorem apart_of_disj {a n b k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : a + n ≤ 2 ^ 64) (hb : b + k ≤ 2 ^ 64)
    (h : ∀ p : Address, Within a n p → ¬Within b k p) : Apart a n b k := by
  unfold Apart
  by_contra hc
  have hm : max a b < 2 ^ 64 := by omega
  apply h (ofN (max a b))
  · unfold Within; rw [toNat_of hm]; omega
  · unfold Within; rw [toNat_of hm]; omega

theorem near {p w : Addr} (h : (p - w).toNat < 8) : ∃ i, i < 8 ∧ p = w + ofN i :=
  ⟨(p - w).toNat, h, by bv_omega⟩

/-- A byte untouched by the stores keeps its value. -/
theorem writes_read8_keep {M : Memory} {W : List (Addr × Addr)} {p : Addr}
    (h : ∀ w ∈ W, ∀ i < 8, p ≠ w.1 + ofN i) : (writes M W).read8 p = M.read8 p := by
  apply Ssz.RISCV64.Mem.writes_read8_outside
  intro w hw
  by_contra hc
  obtain ⟨i, hi, he⟩ := near (Nat.lt_of_not_le hc)
  exact h w hw i hi he

/-- Stores into stack bytes keep `Chg`. -/
theorem Chg.writes {b : Nat} {e : Env} {Wr : Address → Prop} {m : Bytes} {M : Memory} (h : Chg b e Wr m M)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) :
    Chg b e Wr m (writes M W) := by
  intro p hp
  by_cases hk : ∀ w ∈ W, ∀ i < 8, p ≠ w.1 + ofN i
  · rw [writes_read8_keep hk] at hp; exact h p hp
  · push_neg at hk
    obtain ⟨w, hw, i, hi, rfl⟩ := hk
    exact Or.inl (hW w hw i hi)

/-- Stores into stack bytes leave every other byte. -/
theorem writes_keep_stack {b : Nat} {e : Env} {M : Memory} {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) {p : Addr} (hp : ¬Machine.stack b e p) :
    (writes M W).read8 p = M.read8 p :=
  writes_read8_keep fun w hw i hi he => hp (he ▸ hW w hw i hi)

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

theorem addZ (x : Addr) : x + 0x0 = x := BitVec.add_zero x

/-- Stores into stack or writable bytes keep `Chg`. -/
theorem Chg.writesW {b : Nat} {e : Env} {Wr : Address → Prop} {m : Bytes} {M : Memory} (h : Chg b e Wr m M)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ Wr (w.1 + ofN i)) :
    Chg b e Wr m (Ssz.RISCV64.Mem.writes M W) := by
  intro p hp
  by_cases hk : ∀ w ∈ W, ∀ i < 8, p ≠ w.1 + ofN i
  · rw [writes_read8_keep hk] at hp; exact h p hp
  · push_neg at hk
    obtain ⟨w, hw, i, hi, rfl⟩ := hk
    exact hW w hw i hi

/-- A `Level` buffer holds the same level when its 80 bytes are kept. -/
theorem holdsLevel_same {m m' : Bytes} {x : Nat} {l : Level} (h : HoldsLevel m x l) (hs : SameBytes m m' x 80) :
    HoldsLevel m' x l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have u : ∀ o, o + 8 ≤ 80 → u64At m' (x + o) = u64At m (x + o) := fun o ho =>
    Ssz.Proofs.Reference.Frame.u64_in hs o ho
  have u0 : u64At m' x = u64At m x := by have := u 0 (by omega); simpa using this
  exact ⟨⟨h0.1, u0.trans h0.2⟩, ⟨h1.1, (u 8 (by omega)).trans h1.2⟩, ⟨h2.1, (u 16 (by omega)).trans h2.2⟩,
    ⟨h3.1, (u 24 (by omega)).trans h3.2⟩, ⟨h4.1, (u 32 (by omega)).trans h4.2⟩, ⟨h5.1, (u 40 (by omega)).trans h5.2⟩,
    ⟨h6.1, (u 48 (by omega)).trans h6.2⟩, ⟨h7.1, (u 56 (by omega)).trans h7.2⟩, ⟨h8.1, (u 64 (by omega)).trans h8.2⟩,
    ⟨h9.1, (u 72 (by omega)).trans h9.2⟩⟩

/-- A shared byte is not in a buffer apart from the shared bytes. -/
theorem shared_notIn {m : Bytes} {c d w n : Nat} (hd : Ssz.Contract.L0.ApartFromShared m c d w n) {p : Address}
    (hp : Ssz.Contract.L0.sharedReads m c d p) : ¬Within w n p := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  unfold Apart at h1 h2 h3 h4
  unfold Ssz.Contract.L0.sharedReads descriptorBytes at hp
  unfold Within at *
  rcases hp with hp | hp | hp | hp <;> omega

/-- `Placed` from the entry's, when every changed byte is a stack or writable byte. -/
theorem placed_of_chg {r : Ssz.RISCV64.Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env}
    {m : Bytes} (adm : MachineL.Admissible r args b R W e m) {M : Memory} (au : Ssz.RISCV64.Bytes.Auth e.cpu.mem M)
    (chg : Chg b e W m M) : Ssz.RISCV64.SailRun.Placed e.base M := by
  refine LocalCallL.placed_of adm.placed au fun k hk => ?_
  by_contra hne
  rw [adm.memory] at hne
  have himg : Machine.image e (e.base + ofN k) := by
    unfold Machine.image
    rw [Ssz.RISCV64.Bytes.offset_toNat _ (by have := adm.placed.window.2; omega)]; exact hk
  rcases chg _ hne with h | h
  · exact (adm.stackApart _ h).1 himg
  · exact adm.dataApart _ h himg

end Ssz.RISCV64.MerkleRec
