import SszProofs.RISCV64.Mem
import SszProofs.RISCV64.Frame

/-! The ENTER and LEAVE macros of asm/core/riscv64 (`Frame.prologue F` and
`Frame.epilogue F`) as segments of `runCall`, for any frame size `F ≥ 96`.

ENTER: `addi sp, sp, -F`, then `sd` of ra, s1, …, s10 into the top 96 bytes of
the frame: slot `k` is `sp - (96 - 8k)` of the entry `sp`.
LEAVE: `ld` of the same registers from the same slots, `addi sp, sp, F`, `ret`. -/

namespace Ssz.RISCV64.FrameMacros

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt runCall)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)

/-- Slot `k` of the saved registers, below the entry `sp`. -/
def slot (sp : Addr) (k : Nat) : Addr := sp - BitVec.ofNat 64 (96 - 8 * k)

/-- The `k`th saved register: ra, s1, …, s10. -/
def savedReg (k : Nat) : Reg := Frame.saved.getD k 0

theorem savedReg_ne_two : ∀ k < 11, savedReg k ≠ 2 := by decide
theorem savedReg_ne_zero : ∀ k < 11, savedReg k ≠ 0 := by decide

def enterAcc (base : Addr) (N : Nat) (sp : Addr) : List Access :=
  .fetch (base + BitVec.ofNat 64 N) 2 :: (List.range' 0 11).flatMap fun k =>
    [.fetch (base + BitVec.ofNat 64 (N + 2 + 2 * k)) 2, .write (slot sp k) .double]

def enterWrites (s : CPU) : List (Addr × Addr) :=
  (List.range' 0 11).map fun k => (slot (s.reg 2) k, s.reg (savedReg k))

def leaveAcc (base : Addr) (N : Nat) (sp : Addr) : List Access :=
  ((List.range' 0 11).flatMap fun k =>
    [.fetch (base + BitVec.ofNat 64 (N + 2 * k)) 2, .read (slot sp k) .double]) ++
  [.fetch (base + BitVec.ofNat 64 (N + 22)) 2, .fetch (base + BitVec.ofNat 64 (N + 24)) 2]

theorem slot_toNat (sp : Addr) {k : Nat} (hk : k < 12) (big : 96 ≤ sp.toNat) :
    (slot sp k).toNat = sp.toNat - 96 + 8 * k := by
  unfold slot; bv_omega

theorem slot_aligned (sp : Addr) {k : Nat} (hk : k < 12) (big : 96 ≤ sp.toNat) (a : sp.toNat % 16 = 0) :
    (slot sp k).toNat % 8 = 0 := by
  rw [slot_toNat sp hk big]; omega

theorem slot_frame (sp : Addr) {F k : Nat} (hk : k < 12) (hF : 96 ≤ F) (hF' : F < 2 ^ 32) :
    sp + -(BitVec.ofNat 64 F) + BitVec.ofNat 64 (F - 96 + 8 * k) = slot sp k := by
  unfold slot; bv_omega

/-- The top 96 bytes below `sp`. -/
def InTop (sp p : Addr) : Prop := 0 < (sp - p).toNat ∧ (sp - p).toNat ≤ 96

theorem slot_apart_outside (sp p : Addr) {k : Nat} (hk : k < 12) (big : 96 ≤ sp.toNat) (h : ¬InTop sp p) :
    8 ≤ (p - slot sp k).toNat := by
  unfold InTop slot at *; bv_omega

theorem slot_apart (sp : Addr) {j k i : Nat} (hj : j < 12) (hk : k < 12) (ne : j ≠ k) (hi : i < 8)
    (big : 96 ≤ sp.toNat) : 8 ≤ (slot sp j + BitVec.ofNat 64 i - slot sp k).toNat := by
  unfold slot; bv_omega

theorem slot_top (sp : Addr) {k i : Nat} (hk : k < 12) (hi : i < 8) (big : 96 ≤ sp.toNat) :
    InTop sp (slot sp k + BitVec.ofNat 64 i) := by
  unfold InTop slot; bv_omega

/-- Bytes outside the top 96 bytes keep their value through ENTER's stores. -/
theorem enter_read8 (m : Memory) (s : CPU) (big : 96 ≤ (s.reg 2).toNat) (p : Addr)
    (h : ¬InTop (s.reg 2) p) : (writes m (enterWrites s)).read8 p = m.read8 p := by
  apply Ssz.RISCV64.Mem.writes_read8_outside
  intro w hw
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact slot_apart_outside _ p (by omega) big h

/-- Each slot holds its saved register after ENTER's stores. -/
theorem enter_read64 (m : Memory) (s : CPU) (big : 96 ≤ (s.reg 2).toNat) {k : Nat} (hk : k < 11) :
    (writes m (enterWrites s)).read64 (slot (s.reg 2) k) = s.reg (savedReg k) := by
  unfold enterWrites
  rw [Ssz.RISCV64.Mem.range'_split hk, List.map_append, List.map_cons]
  apply Ssz.RISCV64.Mem.writes_read64_at
  intro w hw i hi
  simp only [List.mem_map, List.mem_range'_1] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact slot_apart _ (by omega) (by omega) (by omega) hi big

/-! ## ENTER -/

theorem enter {base : Addr} {m0 : Memory} {s : CPU} {N F : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 24 ≤ imageSpan)
    (even : N % 2 = 0) (hF : 96 ≤ F) (hF' : F < 2 ^ 32) (big : 96 ≤ (s.reg 2).toNat)
    (spA : (s.reg 2).toNat % 16 = 0)
    (listed0 : localAt N = some (.base (.scalar ⟨.addi 2 2 (-(BitVec.ofNat 64 F)), 2⟩)))
    (listed : ∀ k, k < 11 → localAt (N + 2 + 2 * k) =
      some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (F - 96 + 8 * k)), 2⟩)))
    (canW : ∀ j, 0 < j → j ≤ 96 → m0.canWrite (s.reg 2 - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Seg base m0 s d t d (enterAcc base N (s.reg 2)) 12 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 24) ∧ t.reg 2 = s.reg 2 + -(BitVec.ofNat 64 F) ∧
      (∀ x, x ≠ 2 → t.reg x = s.reg x) ∧ t.mem = writes s.mem (enterWrites s) := by
  obtain ⟨t0, g0, p0, r0, m0e⟩ := Ssz.RISCV64.Ops.addi d placed auth pc (by omega) even listed0
  have h02 : t0.reg 2 = s.reg 2 + -(BitVec.ofNat 64 F) := by rw [r0]; rfl
  have h0x : ∀ x, x ≠ 2 → t0.reg x = s.reg x := by
    intro x hx; rw [r0, if_neg hx]; split
    · next z => subst z; simp [CPU.reg]
    · rfl
  have loop : ∀ k, k ≤ 11 → ∃ t, Seg base m0 t0 d t d ((List.range' 0 k).flatMap fun j =>
      [.fetch (base + BitVec.ofNat 64 (N + 2 + 2 * j)) 2, .write (slot (s.reg 2) j) .double]) k [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 2 + 2 * k) ∧ (∀ x, t.reg x = t0.reg x) ∧
      t.mem = writes t0.mem ((List.range' 0 k).map fun j => (slot (s.reg 2) j, s.reg (savedReg j))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨t0, Seg.refl d g0.auth, p0, fun _ => rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨t, g, pt, rt, mt⟩ := ih (by omega)
      have addr : t.reg 2 + BitVec.ofNat 64 (F - 96 + 8 * k) = slot (s.reg 2) k := by
        rw [rt, h02, slot_frame _ (by omega) hF hF']
      obtain ⟨u, gu, pu, ru, mu⟩ := Ssz.RISCV64.Ops.sd d placed g.auth pt (by omega) (by omega)
        (listed k (by omega)) (by rw [addr]; exact slot_aligned _ (by omega) big spA)
        (by rw [addr]; unfold slot
            exact Ssz.RISCV64.Mem.canWrite_below m0 _ 96 _ 8 (by omega) (by omega) big canW)
      rw [addr] at gu mu
      refine ⟨u, (g.trans gu).cast ?_ rfl rfl, ?_, fun x => (ru x).trans (rt x), ?_⟩
      · simp only [List.range'_concat, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, Nat.one_mul]
      · rw [pu, show N + 2 + 2 * k + 2 = N + 2 + 2 * (k + 1) by omega]
      · rw [mu, mt, rt, h0x _ (savedReg_ne_two k (by omega)), List.range'_concat, List.map_append,
          List.map_cons, List.map_nil, Nat.zero_add, Nat.one_mul, Ssz.RISCV64.Mem.writes_snoc]
  obtain ⟨t, g, pt, rt, mt⟩ := loop 11 (le_refl _)
  refine ⟨t, (g0.trans g).cast rfl rfl rfl, ?_, by rw [rt, h02], fun x hx => by rw [rt, h0x x hx], ?_⟩
  · rw [pt]
  · rw [mt, m0e]; rfl

/-! ## LEAVE -/

theorem leave {base : Addr} {m0 : Memory} {s : CPU} {N F : Nat} (sp : Addr) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 26 ≤ imageSpan)
    (even : N % 2 = 0) (hF : 96 ≤ F) (hF' : F < 2 ^ 32) (big : 96 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (spNow : s.reg 2 = sp + -(BitVec.ofNat 64 F))
    (listed : ∀ k, k < 11 → localAt (N + 2 * k) =
      some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (F - 96 + 8 * k)), 2⟩)))
    (listedAdd : localAt (N + 22) = some (.base (.scalar ⟨.addi 2 2 (BitVec.ofNat 64 F), 2⟩)))
    (listedRet : localAt (N + 24) = some (.base (.scalar ⟨.ret, 2⟩)))
    (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base s t (leaveAcc base N sp) 13 [] ∧
      t.pc = s.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧ t.reg 2 = sp ∧
      (∀ k, k < 11 → t.reg (savedReg k) = s.mem.read64 (slot sp k)) ∧
      (∀ x, x ≠ 2 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = s.reg x) ∧ t.mem = s.mem := by
  have loop : ∀ k, k ≤ 11 → ∃ t, Seg base m0 s 0 t 0 ((List.range' 0 k).flatMap fun j =>
      [.fetch (base + BitVec.ofNat 64 (N + 2 * j)) 2, .read (slot sp j) .double]) k [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 2 * k) ∧ t.mem = s.mem ∧
      (∀ j, j < k → t.reg (savedReg j) = s.mem.read64 (slot sp j)) ∧
      (∀ x, (∀ j, j < k → x ≠ savedReg j) → t.reg x = s.reg x) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨s, Seg.refl 0 auth, pc, rfl, fun _ h => absurd h (by omega), fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨t, g, pt, mt, rt, ot⟩ := ih (by omega)
      have sp2 : t.reg 2 = s.reg 2 := ot 2 (fun j hj => (savedReg_ne_two j (by omega)).symm)
      have addr : t.reg 2 + BitVec.ofNat 64 (F - 96 + 8 * k) = slot sp k := by
        rw [sp2, spNow, slot_frame _ (by omega) hF hF']
      obtain ⟨u, gu, pu, ru, mu⟩ := Ssz.RISCV64.Ops.ld 0 placed g.auth pt (by omega) (by omega)
        (listed k (by omega)) (by rw [addr]; exact slot_aligned _ (by omega) big spA)
        (by rw [addr]; unfold slot
            exact Ssz.RISCV64.Mem.canRead_below m0 _ 96 _ 8 (by omega) (by omega) big canR)
      rw [addr] at gu ru
      refine ⟨u, (g.trans gu).cast ?_ rfl rfl, ?_, mu.trans mt, ?_, ?_⟩
      · simp only [List.range'_concat, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, Nat.one_mul]
      · rw [pu, show N + 2 * k + 2 = N + 2 * (k + 1) by omega]
      · intro j hj
        rw [ru, mt]
        by_cases e : j = k
        · subst e; rw [if_neg (savedReg_ne_zero j (by omega)), if_pos rfl]
        · have ne : savedReg j ≠ savedReg k := by
            have : ∀ a < 11, ∀ b < 11, a ≠ b → savedReg a ≠ savedReg b := by decide
            exact this j (by omega) k (by omega) e
          simp only [ne, if_false, savedReg_ne_zero j (by omega)]
          exact rt j (by omega)
      · intro x hx
        rw [ru, ot x (fun j hj => hx j (by omega))]
        by_cases z : x = 0
        · subst z; simp [CPU.reg]
        · rw [if_neg z, if_neg (hx k (by omega))]
  obtain ⟨t, g, pt, mt, rt, ot⟩ := loop 11 (le_refl _)
  have sp2 : t.reg 2 = sp + -(BitVec.ofNat 64 F) := by
    rw [ot 2 (fun j hj => (savedReg_ne_two j (by omega)).symm), spNow]
  obtain ⟨u, gu, pu, ru, mu⟩ := Ssz.RISCV64.Ops.addi 0 placed g.auth (pt.trans (by congr 2)) (by omega)
    (by omega) listedAdd
  obtain ⟨v, gv, pv, rv, mv⟩ := Ssz.RISCV64.Ops.ret placed gu.auth (pu.trans (by congr 2)) (by omega)
    (by omega) listedRet
  have key : ∀ a b : Addr, a + -b + b = a := fun a b => by bv_omega
  have u2 : u.reg 2 = sp := by
    rw [ru, if_neg (show (2 : Reg) ≠ 0 by decide), if_pos rfl, sp2, key]
  have ux : ∀ x, x ≠ 2 → u.reg x = t.reg x := by
    intro x hx; rw [ru, if_neg hx]; split
    · next z => subst z; simp [CPU.reg]
    · rfl
  refine ⟨v, (g.trans gu |>.done gv).cast ?_ rfl rfl, ?_, by rw [rv, u2], ?_, ?_, by rw [mv, mu, mt]⟩
  · simp only [leaveAcc, List.append_assoc]; rfl
  · rw [pv, ux 1 (by decide), show (1 : Reg) = savedReg 0 from rfl, rt 0 (by omega)]
  · intro k hk
    rw [rv, ux _ (savedReg_ne_two k hk), rt k hk]
  · intro x hx hs
    rw [rv, ux x hx, ot x hs]

end Ssz.RISCV64.FrameMacros
