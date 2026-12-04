import SszProofs.X86_64.ssz_value_level.Entry
import SszReference.Reference.ValueLevelWalk
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.ValueLevelWalk

/-! The `Level` fields that the stores of `ssz_value_level` leave, read back as
the walk's `Level` (`HoldsLevel`). Memory reasoning only. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Ssz.Layout Ssz.Reference

/-- A store at `X + c₁` leaves the 8 bytes at `X + c₂` when the two do not overlap. -/
theorem rs_off (M : Mem) (X c₁ c₂ v : Val) (h₁ : 8 ≤ (c₂ - c₁).toNat) (h₂ : 8 ≤ (c₁ - c₂).toNat) :
    (M.writeSize .q (X + c₁) v).readSize .q (X + c₂) = M.readSize .q (X + c₂) := by
  apply load_congr
  intro k hk
  apply store_outside
  have e : X + c₂ + BitVec.ofNat 64 k - (X + c₁) = (c₂ - c₁) + BitVec.ofNat 64 k := by bv_omega
  rw [e, BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have := (c₂ - c₁).isLt
  have h3 : (c₂ - c₁).toNat + (c₁ - c₂).toNat = 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    have := c₁.isLt; have := c₂.isLt
    by_cases hc : c₁ = c₂
    · subst hc; simp at h₁
    · have : c₁.toNat ≠ c₂.toNat := fun x => hc (BitVec.eq_of_toNat_eq x)
      omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem rs_same (M : Mem) (a v : Val) : (M.writeSize .q a v).readSize .q a = v := load_store M a v

/-- An 8-byte field read back as a `HoldsU64`. -/
theorem holds_read (M : Mem) (lv : Nat) (d : Val) (v : Nat) (hfit : lv + d.toNat + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64)
    (h : M.readSize .q (BitVec.ofNat 64 lv + d) = BitVec.ofNat 64 v) : HoldsU64 M.read (lv + d.toNat) v := by
  refine ⟨hv, ?_⟩
  have r := u64_read_local M.read M (lv + d.toNat) (fun _ _ => rfl)
  rw [← ofNat_add_val, h] at r
  have := congrArg BitVec.toNat r
  rw [toNat_ofNat_lt hv, toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)] at this
  exact this.symm

/-- The six fields the prologue and the length stores set: `c`, `depth`, `mixin`, `length`, `walk_i`, `walk_v`. -/
structure Pre (M : Mem) (lv : Nat) (L : Level) : Prop where
  c : M.readSize .q (BitVec.ofNat 64 lv + 0x20) = BitVec.ofNat 64 L.c
  depth : M.readSize .q (BitVec.ofNat 64 lv + 0x28) = BitVec.ofNat 64 L.depth
  mixin : M.readSize .q (BitVec.ofNat 64 lv + 0x30) = BitVec.ofNat 64 L.mixin
  length : M.readSize .q (BitVec.ofNat 64 lv + 0x38) = BitVec.ofNat 64 L.length
  walkI : M.readSize .q (BitVec.ofNat 64 lv + 0x40) = BitVec.ofNat 64 L.walkI
  walkV : M.readSize .q (BitVec.ofNat 64 lv + 0x48) = BitVec.ofNat 64 L.walkV
  lt : L.c < 2 ^ 64 ∧ L.depth < 2 ^ 64 ∧ L.mixin < 2 ^ 64 ∧ L.length < 2 ^ 64 ∧ L.walkI < 2 ^ 64 ∧ L.walkV < 2 ^ 64

theorem Pre.congr {M : Mem} {lv : Nat} {L L' : Level} (h : Pre M lv L) (hc : L'.c = L.c) (hd : L'.depth = L.depth)
    (hm : L'.mixin = L.mixin) (hl : L'.length = L.length) (hi : L'.walkI = L.walkI) (hv : L'.walkV = L.walkV) :
    Pre M lv L' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hlt⟩ := h
  exact ⟨hc ▸ h1, hd ▸ h2, hm ▸ h3, hl ▸ h4, hi ▸ h5, hv ▸ h6, hc ▸ hd ▸ hm ▸ hl ▸ hi ▸ hv ▸ hlt⟩

/-- Label 1's stores give the prologue level. -/
theorem pre_prologue (M : Mem) (lv d : Nat) (hd : d < 2 ^ 64) :
    Pre ((((((M.writeSize .q (BitVec.ofNat 64 lv + 0x28) (BitVec.ofNat 64 d)).writeSize .q
      (BitVec.ofNat 64 lv + 0x30) 0).writeSize .q (BitVec.ofNat 64 lv + 0x38) 0).writeSize .q
      (BitVec.ofNat 64 lv + 0x20) 0).writeSize .q (BitVec.ofNat 64 lv + 0x40) 0).writeSize .q
      (BitVec.ofNat 64 lv + 0x48) 0) lv (vlPrologue d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [rs_off, rs_same, vlPrologue] <;> first | rfl | (simp; omega)

theorem vlPrologue_depth (d : Nat) : (vlPrologue d).depth = d := rfl

/-- The `length` and `mixin` stores of a list kind. -/
theorem pre_length (M : Mem) (lv : Nat) (L : Level) (h : Pre M lv L) (c : Nat) (hc : c < 2 ^ 64) :
    Pre ((M.writeSize .q (BitVec.ofNat 64 lv + 0x38) (BitVec.ofNat 64 c)).writeSize .q (BitVec.ofNat 64 lv + 0x30) 1)
      lv { L with length := c, mixin := 1 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l1, l2, l3, l4, l5, l6⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨l1, l2, show (1 : Nat) < 2 ^ 64 by decide, hc, l5, l6⟩⟩ <;>
    simp (config := {decide := true}) only [rs_off, rs_same, h1, h2, h3, h4, h5, h6] <;> rfl

/-- The ten fields read back. -/
theorem holds_level (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64)
    (pre : Pre M lv L)
    (mode : M.readSize .q (BitVec.ofNat 64 lv + 0) = BitVec.ofNat 64 L.mode) (hm : L.mode < 2 ^ 64)
    (count : M.readSize .q (BitVec.ofNat 64 lv + 8) = BitVec.ofNat 64 L.count) (hn : L.count < 2 ^ 64)
    (fa : M.readSize .q (BitVec.ofNat 64 lv + 0x10) = BitVec.ofNat 64 L.a) (ha : L.a < 2 ^ 64)
    (fb : M.readSize .q (BitVec.ofNat 64 lv + 0x18) = BitVec.ofNat 64 L.b) (hb : L.b < 2 ^ 64) :
    HoldsLevel M.read lv L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l1, l2, l3, l4, l5, l6⟩⟩ := pre
  have r := fun d v (hd : d.toNat + 8 ≤ 96) hv h => holds_read M lv d v (by omega) hv h
  exact ⟨by simpa using r 0 _ (by decide) hm mode, r 8 _ (by decide) hn count, r 0x10 _ (by decide) ha fa,
    r 0x18 _ (by decide) hb fb, r 0x20 _ (by decide) l1 h1, r 0x28 _ (by decide) l2 h2, r 0x30 _ (by decide) l3 h3,
    r 0x38 _ (by decide) l4 h4, r 0x40 _ (by decide) l5 h5, r 0x48 _ (by decide) l6 h6⟩

/-- A store at one of the first four fields keeps `Pre`. -/
theorem pre_store {M : Mem} {lv : Nat} {L : Level} (h : Pre M lv L) (d : Val)
    (hd : d = 0 ∨ d = 8 ∨ d = 0x10 ∨ d = 0x18) (v : Val) :
    Pre (M.writeSize .q (BitVec.ofNat 64 lv + d) v) lv L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hl⟩ := h
  rcases hd with rfl | rfl | rfl | rfl <;>
    exact ⟨by rw [rs_off _ _ _ _ _ (by decide) (by decide), h1], by rw [rs_off _ _ _ _ _ (by decide) (by decide), h2],
      by rw [rs_off _ _ _ _ _ (by decide) (by decide), h3], by rw [rs_off _ _ _ _ _ (by decide) (by decide), h4],
      by rw [rs_off _ _ _ _ _ (by decide) (by decide), h5], by rw [rs_off _ _ _ _ _ (by decide) (by decide), h6], hl⟩

theorem shr5 (b : Nat) (hb : b + 31 < 2 ^ 64) :
    (BitVec.ofNat 64 b + 0x1f) >>> 5 = BitVec.ofNat 64 ((b + 31) / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    show (0x1f : Val).toNat = 31 from rfl, Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]

/-- Label 50's stores give the packed level. -/
theorem level50 (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64) (pre : Pre M lv L) (a b : Nat)
    (ha : a < 2 ^ 64) (hb : b + 31 < 2 ^ 64) :
    HoldsLevel ((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 0).writeSize .q (BitVec.ofNat 64 lv + 0x10)
      (BitVec.ofNat 64 a)).writeSize .q (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q
      (BitVec.ofNat 64 lv + 8) ((BitVec.ofNat 64 b + 0x1f) >>> 5)).read lv (vlPacked L a b) := by
  have p := pre_store (pre_store (pre_store (pre_store pre 0 (by simp) 0) 0x10 (by simp) (BitVec.ofNat 64 a)) 0x18
    (by simp) (BitVec.ofNat 64 b)) 8 (by simp) ((BitVec.ofNat 64 b + 0x1f) >>> 5)
  have p' : Pre _ lv (vlPacked L a b) := p.congr rfl rfl rfl rfl rfl rfl
  apply holds_level _ lv _ hfit p'
  · simp (config := {decide := true}) only [rs_off, rs_same, vlPacked]; try rfl
  · simp [vlPacked, modePacked]
  · simp only [rs_same, vlPacked, shr5 b hb]
  · simp [vlPacked]; omega
  · simp (config := {decide := true}) only [rs_off, rs_same, vlPacked]
  · simpa [vlPacked] using ha
  · simp (config := {decide := true}) only [rs_off, rs_same, vlPacked]
  · simp [vlPacked]; omega

/-- Label 40's stores give the fields level. -/
theorem level40 (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64) (pre : Pre M lv L) (node n b : Nat)
    (hnode : node < 2 ^ 64) (hn : n < 2 ^ 64) (hb : b < 2 ^ 64) :
    HoldsLevel ((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 3).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 n)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 node)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).read lv (vlFields L node n b) := by
  have p := pre_store (pre_store (pre_store (pre_store pre 0 (by simp) 3) 8 (by simp) (BitVec.ofNat 64 n)) 0x10
    (by simp) (BitVec.ofNat 64 node)) 0x18 (by simp) (BitVec.ofNat 64 b)
  have p' : Pre _ lv (vlFields L node n b) := p.congr rfl rfl rfl rfl rfl rfl
  apply holds_level _ lv _ hfit p'
  · simp (config := {decide := true}) only [rs_off, rs_same, vlFields]; try rfl
  · simp [vlFields, modeFields]
  · simp (config := {decide := true}) only [rs_off, rs_same, vlFields]
  · simpa [vlFields] using hn
  · simp (config := {decide := true}) only [rs_off, rs_same, vlFields]
  · simpa [vlFields] using hnode
  · simp (config := {decide := true}) only [rs_off, rs_same, vlFields]
  · simpa [vlFields] using hb

/-- Label 41's stores give the positions level of a progressive container. -/
theorem level41 (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64) (pre : Pre M lv L) (node c b : Nat)
    (hnode : node < 2 ^ 64) (hc : c < 2 ^ 64) (hb : b < 2 ^ 64) :
    HoldsLevel (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 4).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 c)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 node)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x30) 2).read
      lv { L with mode := modePositions, count := c, a := node, b := b, mixin := 2 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l1, l2, l3, l4, l5, l6⟩⟩ := pre
  have p : Pre (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 4).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 c)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 node)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x30) 2)
      lv { L with mode := modePositions, count := c, a := node, b := b, mixin := 2 } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨l1, l2, show (2 : Nat) < 2 ^ 64 by decide, l4, l5, l6⟩⟩ <;>
      simp (config := {decide := true}) only [rs_off, rs_same, h1, h2, h4, h5, h6]
  apply holds_level _ lv _ hfit p
  · simp (config := {decide := true}) only [rs_off, rs_same]; try rfl
  · simp [modePositions]
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hc
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hnode
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hb

/-- Label 32's stores give the fixed elements level. -/
theorem level32 (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64) (pre : Pre M lv L) (cnt en b c : Nat)
    (hcnt : cnt < 2 ^ 64) (hen : en < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    HoldsLevel (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 1).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 cnt)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 en)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x20) (BitVec.ofNat 64 c)).read
      lv { L with mode := modeFixed, count := cnt, a := en, b := b, c := c } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l1, l2, l3, l4, l5, l6⟩⟩ := pre
  have p : Pre (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 1).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 cnt)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 en)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x20) (BitVec.ofNat 64 c))
      lv { L with mode := modeFixed, count := cnt, a := en, b := b, c := c } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨hc, l2, l3, l4, l5, l6⟩⟩ <;>
      simp (config := {decide := true}) only [rs_off, rs_same, h2, h3, h4, h5, h6]
  apply holds_level _ lv _ hfit p
  · simp (config := {decide := true}) only [rs_off, rs_same]; try rfl
  · simp [modeFixed]
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hcnt
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hen
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hb

/-- Label 35's stores give the variable elements level. -/
theorem level35 (M : Mem) (lv : Nat) (L : Level) (hfit : lv + 96 ≤ 2 ^ 64) (pre : Pre M lv L) (cnt en b : Nat)
    (hcnt : cnt < 2 ^ 64) (hen : en < 2 ^ 64) (hb : b < 2 ^ 64) :
    HoldsLevel (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 2).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 cnt)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 en)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x48) (BitVec.ofNat 64 b)).read
      lv { L with mode := modeVariable, count := cnt, a := en, b := b, walkV := b } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l1, l2, l3, l4, l5, l6⟩⟩ := pre
  have p : Pre (((((M.writeSize .q (BitVec.ofNat 64 lv + 0) 2).writeSize .q (BitVec.ofNat 64 lv + 8)
      (BitVec.ofNat 64 cnt)).writeSize .q (BitVec.ofNat 64 lv + 0x10) (BitVec.ofNat 64 en)).writeSize .q
      (BitVec.ofNat 64 lv + 0x18) (BitVec.ofNat 64 b)).writeSize .q (BitVec.ofNat 64 lv + 0x48) (BitVec.ofNat 64 b))
      lv { L with mode := modeVariable, count := cnt, a := en, b := b, walkV := b } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨l1, l2, l3, l4, l5, hb⟩⟩ <;>
      simp (config := {decide := true}) only [rs_off, rs_same, h1, h2, h3, h4, h5]
  apply holds_level _ lv _ hfit p
  · simp (config := {decide := true}) only [rs_off, rs_same]; try rfl
  · simp [modeVariable]
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hcnt
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hen
  · simp (config := {decide := true}) only [rs_off, rs_same]
  · exact hb

end Ssz.X86_64.ssz_value_level
