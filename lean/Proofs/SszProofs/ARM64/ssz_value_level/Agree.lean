import SszProofs.ARM64.ssz_value_level.Top
import SszReference.Reference.ValueLevelWalk
import Mathlib.Tactic.IntervalCases

/-!
The `Level` fields that each end block of `ssz_value_level` writes agree, as
64-bit values, with the blocks of the branch-level reference
`Ssz.Reference.valueLevelWalk`:

- `Agree G L`: field `k` of the machine is `BitVec.ofNat 64` of field `k` of `L`;
- `Agree4 G L`: the same for the fields 4 to 9 (`c`, `depth`, `mixin`,
  `length`, `walk_i`, `walk_v`), which the prologue writes;
- `a50`, `a40`, `a32`, `a35`, `a30` (label 30 against `vlElements`), `a20`
  (label 20 against `vlPart`), `aPro` (the prologue against `vlPrologue`).

Each sum, product and shift is read as the reference's number under a
stated no-wrap hypothesis.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.Layout Ssz.Reference
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_c clz_eq log2_lt)

set_option maxRecDepth 100000

/-- Field `k` of a `Level` in memory order. -/
def lvN (L : Level) : Nat → Nat
  | 0 => L.mode
  | 1 => L.count
  | 2 => L.a
  | 3 => L.b
  | 4 => L.c
  | 5 => L.depth
  | 6 => L.mixin
  | 7 => L.length
  | 8 => L.walkI
  | _ => L.walkV

def Agree (G : Nat → BitVec 64) (L : Level) : Prop := ∀ k, k < 10 → G k = BitVec.ofNat 64 (lvN L k)

def Agree4 (G : Nat → BitVec 64) (L : Level) : Prop := ∀ k, 4 ≤ k → k < 10 → G k = BitVec.ofNat 64 (lvN L k)

theorem shr_eq (x d k : Nat) (hx : x + d < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 d) >>> k = BitVec.ofNat 64 ((x + d) / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

/-! ## The end blocks -/

theorem a50 {G : Nat → BitVec 64} {L : Level} {A N : BitVec 64} {addr len : Nat} (h : Agree4 G L)
    (hA : A = BitVec.ofNat 64 addr) (hN : N = BitVec.ofNat 64 len) (hl : len + 31 < 2 ^ 64) :
    Agree (G50 G A N) (vlPacked L addr len) := by
  intro k hk
  have e31 : (31#64 : BitVec 64) = BitVec.ofNat 64 31 := rfl
  interval_cases k <;> simp only [G50, upd, Function.update_apply, vlPacked, lvN, hA, hN, Nat.reduceEqDiff, ↓reduceIte]
  all_goals first | rfl | (rw [e31, shr_eq _ _ _ hl]; rfl) | exact h _ (by decide) (by decide)

/-- Label 40: a container is `vlContainer`: the fields, or for a progressive container (`chunks` all
ones, so depth 64) the layout positions, whose last one is the position in the `flags` word `fl`. -/
theorem a40 {G : Nat → BitVec 64} {L : Level} {A N len Ch fl : BitVec 64} (D : Descriptor) (i addr : Nat)
    (h : Agree4 G L) (hA : A = BitVec.ofNat 64 addr) (hN : N = BitVec.ofNat 64 (D.nodeAddr i))
    (hc : len = BitVec.ofNat 64 ((D.node? i).getD default).length)
    (hS : Ch = spineCh ↔ L.depth = depthSpine)
    (hfl : Ch = spineCh → (fl >>> 8) + (1#12).zeroExtend 64 =
      BitVec.ofNat 64 (D.lastPosition ((D.node? i).getD default) + 1)) :
    Agree (G40 G A N len Ch fl) (vlContainer D L i addr) := by
  unfold G40 vlContainer
  dsimp only
  by_cases hs : Ch = spineCh
  · rw [if_pos hs, if_pos (hS.mp hs)]
    intro k hk
    interval_cases k <;> simp only [upd, Function.update_apply, vlPositions, lvN, hA, hN, Nat.reduceEqDiff,
      ↓reduceIte]
    all_goals first | rfl | exact h _ (by decide) (by decide) | exact hfl hs
  · rw [if_neg hs, if_neg (fun hd => hs (hS.mpr hd))]
    intro k hk
    interval_cases k <;> simp only [upd, Function.update_apply, vlFields, lvN, hA, hN, hc, Nat.reduceEqDiff,
      ↓reduceIte]
    all_goals first | rfl | exact h _ (by decide) (by decide)

theorem a32 {G : Nat → BitVec 64} {L : Level} {A Cn E ms : BitVec 64} {start cnt ea msz : Nat} (h : Agree4 G L)
    (hA : A = BitVec.ofNat 64 start) (hC : Cn = BitVec.ofNat 64 cnt) (hE : E = BitVec.ofNat 64 ea)
    (hm : ms = BitVec.ofNat 64 msz) :
    Agree (G32 G A Cn E ms) { L with mode := modeFixed, count := cnt, a := ea, b := start, c := msz } := by
  intro k hk
  interval_cases k <;> simp only [G32, upd, Function.update_apply, lvN, hA, hC, hE, hm, Nat.reduceEqDiff, ↓reduceIte]
  all_goals first | rfl | exact h _ (by decide) (by decide)

theorem a35 {G : Nat → BitVec 64} {L : Level} {A Cn E : BitVec 64} {start cnt ea : Nat} (h : Agree4 G L)
    (hA : A = BitVec.ofNat 64 start) (hC : Cn = BitVec.ofNat 64 cnt) (hE : E = BitVec.ofNat 64 ea) :
    Agree (G35 G A Cn E) { L with mode := modeVariable, count := cnt, a := ea, b := start, walkV := start } := by
  intro k hk
  interval_cases k <;> simp only [G35, upd, Function.update_apply, lvN, hA, hC, hE, Nat.reduceEqDiff, ↓reduceIte]
  all_goals first | rfl | exact h _ (by decide) (by decide)

theorem agree4_gl {G : Nat → BitVec 64} {L : Level} {cnt : BitVec 64} {c : Nat} (h : Agree4 G L)
    (hc : cnt = BitVec.ofNat 64 c) : Agree4 (Gl G cnt) { L with length := c, mixin := 1 } := by
  intro k hk hk'
  interval_cases k <;> simp only [Gl, upd, Function.update_apply, lvN, hc, Nat.reduceEqDiff, ↓reduceIte]
  all_goals first | rfl | exact h _ (by decide) (by decide)

/-! ## Label 30 against `vlElements` -/

theorem ofNat_eq_zero {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x = 0#64) ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    simpa using this
  · intro h; subst h; rfl

theorem ofNat_eq_lit {x c : Nat} (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 x = BitVec.ofNat 64 c) ↔ x = c := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at this
  · intro h; subst h; rfl

/-- The machine's element node address and fields are those of node `e`. -/
structure ElemOk (D : Descriptor) (e : Nat) (E esz ekd ems : BitVec 64) : Prop where
  addr : E = BitVec.ofNat 64 (D.nodeAddr e)
  sz : esz = BitVec.ofNat 64 ((D.node? e).getD default).sszSize
  kd : ekd = BitVec.ofNat 64 ((D.node? e).getD default).kind
  ms : ems = BitVec.ofNat 64 ((D.node? e).getD default).memSize
  szl : ((D.node? e).getD default).sszSize < 2 ^ 64
  kdl : ((D.node? e).getD default).kind < 2 ^ 64

theorem a30 {G : Nat → BitVec 64} {L : Level} {A Cn E esz ekd ems : BitVec 64} (D : Descriptor) (e start cnt : Nat)
    (h : Agree4 G L) (hA : A = BitVec.ofNat 64 start) (hC : Cn = BitVec.ofNat 64 cnt)
    (el : ElemOk D e E esz ekd ems)
    (hp : (vlElements D L e start cnt).mode = modePacked → (vlElements D L e start cnt).b + 31 < 2 ^ 64) :
    Agree (G30 G A Cn E esz ekd ems) (vlElements D L e start cnt) := by
  obtain ⟨hE, hs, hk, hm, hsl, hkl⟩ := el
  unfold G30 vlElements
  unfold vlElements at hp
  generalize (D.node? e).getD default = en at hs hk hm hsl hkl hp
  dsimp only at hp ⊢
  by_cases h0 : en.sszSize = 0
  · rw [if_pos (by rw [hs, h0]), if_pos h0]
    exact a35 h hA hC hE
  rw [if_neg (by rw [hs, ofNat_eq_zero hsl]; exact h0), if_neg h0]
  have kk : ekd.toNat = en.kind := by rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkl]
  by_cases hb : en.kind ≤ kindBoolean
  · rw [if_pos (by rw [kk]; exact hb), if_pos hb]
    rw [if_neg h0, if_pos hb] at hp
    have hl : cnt * en.sszSize + 31 < 2 ^ 64 := hp rfl
    refine a50 h hA ?_ (by omega)
    rw [hC, hs, ← BitVec.ofNat_mul]
  · rw [if_neg (by rw [kk]; exact hb), if_neg hb]
    exact a32 h hA hC hE hm

/-! ## Label 20 against `vlPart` -/

theorem a20 {G : Nat → BitVec 64} {L : Level} {N len st cnt kind E esz ekd ems Ch fl : BitVec 64} (D : Descriptor)
    (i part count : Nat) (h : Agree4 G L)
    (hN : N = BitVec.ofNat 64 (D.nodeAddr i)) (hl : len = BitVec.ofNat 64 ((D.node? i).getD default).length)
    (hst : st = BitVec.ofNat 64 part) (hc : cnt = BitVec.ofNat 64 count)
    (hkd : kind = BitVec.ofNat 64 ((D.node? i).getD default).kind) (hkl : ((D.node? i).getD default).kind < 2 ^ 64)
    (hel : ((D.node? i).getD default).kind ≠ kindContainer → ((D.node? i).getD default).kind ≠ kindByteList →
      ((D.node? i).getD default).kind ≠ kindBitList → ElemOk D ((D.node? i).getD default).element E esz ekd ems)
    (hbl : ((D.node? i).getD default).kind = kindBitList → count + 7 < 2 ^ 64)
    (hpk : (vlPart D L i part count).mode = modePacked → (vlPart D L i part count).b + 31 < 2 ^ 64)
    (hS : Ch = spineCh ↔ L.depth = depthSpine)
    (hfl : ((D.node? i).getD default).kind = kindContainer → Ch = spineCh → (fl >>> 8) + (1#12).zeroExtend 64 =
      BitVec.ofNat 64 (D.lastPosition ((D.node? i).getD default) + 1)) :
    Agree (G20 G N len st cnt kind E esz ekd ems Ch fl) (vlPart D L i part count) := by
  unfold G20
  unfold vlPart at hpk ⊢
  generalize hg : (D.node? i).getD default = n at hl hkd hkl hel hbl hpk
  dsimp only at hpk ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos (by rw [hkd, k9]; rfl), if_pos k9]
    exact a40 D i part h hst hN (by rw [hl, hg]) hS (hfl (by rw [hg]; exact k9))
  rw [if_neg (by rw [hkd, ofNat_eq_lit hkl (by decide)]; exact k9), if_neg k9]
  rw [if_neg k9] at hpk
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos (by rw [hkd, k4]; rfl), if_pos k4]
    rw [if_pos k4] at hpk
    exact a50 (agree4_gl h hc) hst hc (hpk rfl)
  rw [if_neg (by rw [hkd, ofNat_eq_lit hkl (by decide)]; exact k4), if_neg k4]
  rw [if_neg k4] at hpk
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos (by rw [hkd, k6]; rfl), if_pos k6]
    rw [if_pos k6] at hpk
    have h7 := hbl k6
    refine a50 (agree4_gl h hc) hst ?_ (hpk rfl)
    rw [hc, show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, shr_eq _ _ _ h7]; rfl
  rw [if_neg (by rw [hkd, ofNat_eq_lit hkl (by decide)]; exact k6), if_neg k6]
  rw [if_neg k6] at hpk
  by_cases k8 : n.kind = kindList
  · rw [if_pos (by rw [hkd, k8]; rfl), if_pos k8]
    rw [if_pos k8] at hpk
    exact a30 D _ part count (agree4_gl h hc) hst hc (hel k9 k4 k6) hpk
  rw [if_neg (by rw [hkd, ofNat_eq_lit hkl (by decide)]; exact k8), if_neg k8]
  rw [if_neg k8] at hpk
  exact a30 D _ part count h hst hc (hel k9 k4 k6) hpk

/-! ## The prologue against `vlPrologue` -/

theorem countLeadingZeros_zero : countLeadingZeros (0#64) = 64 := by decide

theorem dep_eq (ch : Nat) (hc : ch < 2 ^ 64) : vDep (BitVec.ofNat 64 ch) = BitVec.ofNat 64 (levelDepth ch) := by
  unfold vDep levelDepth bitLength
  have e1 : ((0x1#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 := rfl
  have e64 : ((0x40#16 : BitVec 16).zeroExtend 64) = BitVec.ofNat 64 64 := rfl
  rw [e1, e64, flags_c]
  have arg : (if decide ((BitVec.ofNat 64 1).toNat ≤ (BitVec.ofNat 64 ch).toNat) = false then 0#64
      else BitVec.ofNat 64 ch - BitVec.ofNat 64 1) = BitVec.ofNat 64 (ch - 1) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    by_cases h0 : ch = 0
    · subst h0; rfl
    · rw [if_neg (by simp; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      simp; omega
  rw [arg]
  by_cases hz : ch - 1 = 0
  · rw [if_pos hz, hz]; rfl
  · rw [if_neg hz]
    have hne : BitVec.ofNat 64 (ch - 1) ≠ 0#64 := fun h => hz ((ofNat_eq_zero (by omega)).mp h)
    rw [clz_eq _ hne]
    have tn : (BitVec.ofNat 64 (ch - 1)).toNat = ch - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [tn]
    have hl := log2_lt (BitVec.ofNat 64 (ch - 1))
    rw [tn] at hl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega

theorem aPro (G : Nat → BitVec 64) (ch : Nat) (hc : ch < 2 ^ 64) :
    Agree4 (Gpro G (vDep (BitVec.ofNat 64 ch))) (vlPrologue (levelDepth ch)) := by
  intro k hk hk'
  rw [dep_eq ch hc]
  interval_cases k <;> simp only [Gpro, upd, Function.update_apply, vlPrologue, lvN, Nat.reduceEqDiff, ↓reduceIte]
  all_goals rfl

end Ssz.ARM64.ssz_value_level
