import SszProofs.RISCV64.ssz_value_level.Mid

/-! Label 90 (`li a0, SSZ_OK` and `ret`), the whole run from the entry, and the
`level` fields read back from the stores. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_value_level.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)

local notation "ofN" => BitVec.ofNat 64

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

/-- The machine facts at return. -/
structure Out (e : Env) (W : List (Addr × Addr)) (out : CPU) : Prop where
  pc : out.pc = e.cpu.reg 1
  sp : out.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, out.reg r = e.cpu.reg r
  a0 : out.reg 10 = 0
  mem : out.mem = writes e.cpu.mem W

/-- A whole run whose accesses and count depend only on `base`, `a` and `P`. -/
def Whole (base : Addr) (a : Args) (P : Pub) (W : Bytes → List (Addr × Addr)) (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ ∀ e m, Good base e m a P → (∀ x ∈ A, Q e m a x) ∧
    ∃ out, Done base e.cpu out A n [] ∧ Out e (W m) out

theorem entry_st {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    St Tr base e.cpu 0x10a0 [] (regsOf (fixL a)) e.cpu where
  pc := by rw [g.adm.pc, ← g.base]; rfl
  mem := rfl
  auth := Ssz.RISCV64.Bytes.Auth.refl _
  frame _ _ := rfl
  known := by
    have arg := g.adm.argRegs
    have h0 : e.cpu.reg 10 = ofN a.ctx := arg 0 (by simp [args])
    have h1 : e.cpu.reg 11 = ofN a.node := arg 1 (by simp [args])
    have h2 : e.cpu.reg 12 = ofN a.slot := arg 2 (by simp [args])
    have h3 : e.cpu.reg 13 = ofN a.level := arg 3 (by simp [args])
    have key := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := fixL a) (by
      simp only [fixL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
      · rw [← h0]; rfl
      · rw [← h1]; rfl
      · rw [← h2]; rfl
      · rw [← h3]; rfl)
    intro x v hx
    exact Option.some.inj (key x v hx)

theorem close {base : Addr} {a : Args} {P : Pub} {W : Bytes → List (Addr × Addr)} {c : Nat}
    (h : RunB base a P 0x10a0 (fun _ => []) (fun _ => regsOf (fixL a)) 0x11e6 W (fun _ => regsOf (fixL a)) c) :
    Whole base a P W (c + 2) := by
  obtain ⟨A, n, hn, hr⟩ := h
  refine ⟨A ++ ([.fetch (base + ofN 0x11e6) 2] ++ [.fetch (base + ofN 0x11e8) 2]), n + (1 + 1), by omega,
    fun e m g => ⟨?_, ?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact (hr e m g).2 x h1
    · simp at h1; rcases h1 with rfl | rfl <;> exact Footprint.ok_fetch _ _
  have pl := g.adm.placed
  rw [g.base] at pl
  obtain ⟨t, sg, st⟩ := (hr e m g).1 pl e.cpu (entry_st g)
  obtain ⟨u, sg2, st2⟩ := liR (Tr := Tr) (c0 := e.cpu) (W := W m) (R := regsOf (fixL a)) at_146 (by img)
    (by decide) rfl (by decide) pl t st
  obtain ⟨v, dn, vpc, vreg, vmem⟩ := retDone pl st2 (by img) (by decide) at_148
  refine ⟨v, ((sg.trans sg2).done dn).cast (by simp) (by omega) rfl, ?_⟩
  have fr : ∀ x, Tr x = false → v.reg x = e.cpu.reg x := fun x hx => by rw [vreg, st2.frame x hx]
  refine ⟨?_, fr 2 rfl, ?_, ?_, by rw [vmem, st2.mem]⟩
  · rw [vpc, ← vreg 1, fr 1 rfl]; exact aligned_return _ g.adm.raEven
  · intro r hr'
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fr _ rfl
  · rw [vreg]; exact st2.known 10 0 rfl

/-! ## Reading back the stores -/

/-- The last value stored at `x`, if any. -/
def lastW (x : Addr) (W : List (Addr × Addr)) : Option Addr :=
  W.foldl (fun o w => if w.1 = x then some w.2 else o) none

theorem foldl_or (x : Addr) : ∀ (E : List (Addr × Addr)) (o : Option Addr),
    E.foldl (fun o w => if w.1 = x then some w.2 else o) o =
      (E.foldl (fun o w => if w.1 = x then some w.2 else o) none).or o
  | [], o => by simp
  | w :: E, o => by
    simp only [List.foldl_cons]
    rw [foldl_or x E, foldl_or x E (if w.1 = x then some w.2 else none)]
    split <;> simp

theorem lastW_cons (x : Addr) (w : Addr × Addr) (W : List (Addr × Addr)) :
    lastW x (w :: W) = (lastW x W).or (if w.1 = x then some w.2 else none) := by
  unfold lastW; simp only [List.foldl_cons]; rw [foldl_or x W]

theorem lastW_nil (x : Addr) : lastW x [] = none := rfl

theorem lastW_append (x : Addr) (W E : List (Addr × Addr)) : lastW x (W ++ E) = (lastW x E).or (lastW x W) := by
  unfold lastW; rw [List.foldl_append, foldl_or x E]

theorem read_foldl (L : Nat) (hL : L + 96 ≤ 2 ^ 64) (j : Nat) (hj : j ≤ 88) (hj8 : j % 8 = 0) :
    ∀ (W : List (Addr × Addr)) (M : Memory) (o : Option Addr), InLevel L W →
      (∀ v, o = some v → M.read64 (ofN L + ofN j) = v) → ∀ v,
      W.foldl (fun o w => if w.1 = ofN L + ofN j then some w.2 else o) o = some v →
      (writes M W).read64 (ofN L + ofN j) = v
  | [], M, o, _, ho, v, h => ho v h
  | w :: W, M, o, hW, ho, v, h => by
    rw [Ssz.RISCV64.Mem.writes_cons]
    simp only [List.foldl_cons] at h
    refine read_foldl L hL j hj hj8 W _ _ (fun x hx => hW x (List.mem_cons_of_mem _ hx)) ?_ v h
    intro u hu
    split at hu
    · next he => simp at hu; subst hu; rw [← he]; exact Ssz.RISCV64.Bytes.read64_write64 _ _ _
    · next he =>
      rw [Ssz.RISCV64.Bytes.read64_eq M _ _ ?_]
      · exact ho u hu
      intro i hi
      apply Ssz.RISCV64.Bytes.read8_write64_outside
      obtain ⟨k, hk, hk8, hw⟩ := hW w (by simp)
      rw [hw] at he ⊢
      have hkj : k ≠ j := by intro h; exact he (by rw [h])
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_sub,
        toNat_of (by omega), toNat_of (by omega)]
      omega

theorem read_lastW (M : Memory) {L : Nat} (hL : L + 96 ≤ 2 ^ 64) :
    ∀ (W : List (Addr × Addr)), InLevel L W → ∀ j, j ≤ 88 → j % 8 = 0 → ∀ v,
      lastW (ofN L + ofN j) W = some v → (writes M W).read64 (ofN L + ofN j) = v :=
  fun W hW j hj hj8 v h => read_foldl L hL j hj hj8 W M none hW (fun _ h => by cases h) v h

/-- A `level` whose every field was stored holds the stored values. -/
theorem holds_of {M : Memory} {L : Nat} (hL : L + 96 ≤ 2 ^ 64) {W : List (Addr × Addr)} (hW : InLevel L W)
    (lv : Level)
    (h0 : lastW (ofN L + ofN 0) W = some (ofN lv.mode)) (h1 : lastW (ofN L + ofN 8) W = some (ofN lv.count))
    (h2 : lastW (ofN L + ofN 16) W = some (ofN lv.a)) (h3 : lastW (ofN L + ofN 24) W = some (ofN lv.b))
    (h4 : lastW (ofN L + ofN 32) W = some (ofN lv.c)) (h5 : lastW (ofN L + ofN 40) W = some (ofN lv.depth))
    (h6 : lastW (ofN L + ofN 48) W = some (ofN lv.mixin)) (h7 : lastW (ofN L + ofN 56) W = some (ofN lv.length))
    (h8 : lastW (ofN L + ofN 64) W = some (ofN lv.walkI)) (h9 : lastW (ofN L + ofN 72) W = some (ofN lv.walkV))
    (lt : lv.mode < 2 ^ 64 ∧ lv.count < 2 ^ 64 ∧ lv.a < 2 ^ 64 ∧ lv.b < 2 ^ 64 ∧ lv.c < 2 ^ 64 ∧
      lv.depth < 2 ^ 64 ∧ lv.mixin < 2 ^ 64 ∧ lv.length < 2 ^ 64 ∧ lv.walkI < 2 ^ 64 ∧ lv.walkV < 2 ^ 64) :
    HoldsLevel (fun p => (writes M W).read8 p) L lv := by
  have rd : ∀ j, j ≤ 88 → j % 8 = 0 → ∀ x, x < 2 ^ 64 → lastW (ofN L + ofN j) W = some (ofN x) →
      HoldsU64 (fun p => (writes M W).read8 p) (L + j) x := by
    intro j hj hj8 x hx h
    refine ⟨hx, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M W) (fun _ => rfl), ← ofN_add,
      read_lastW M hL W hW j hj hj8 _ h, toNat_of hx]
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := lt
  refine ⟨?_, rd 8 (by decide) (by decide) _ l1 h1, rd 16 (by decide) (by decide) _ l2 h2,
    rd 24 (by decide) (by decide) _ l3 h3, rd 32 (by decide) (by decide) _ l4 h4,
    rd 40 (by decide) (by decide) _ l5 h5, rd 48 (by decide) (by decide) _ l6 h6,
    rd 56 (by decide) (by decide) _ l7 h7, rd 64 (by decide) (by decide) _ l8 h8,
    rd 72 (by decide) (by decide) _ l9 h9⟩
  have := rd 0 (by decide) (by decide) _ l0 h0
  simpa using this

end Ssz.RISCV64.ssz_value_level
