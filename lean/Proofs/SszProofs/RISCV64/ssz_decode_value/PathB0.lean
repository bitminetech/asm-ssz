import SszProofs.RISCV64.ssz_decode_value.PathA6

/-! Group B helpers: the two hypotheses the `PartRef` store needs, word and byte stores
that extend the walk stores, and the `PartRef` store itself. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Hypotheses (contract findings of group B) -/

/-- Finding B1 (alignment, as `AlignW`): in write mode the `PartRef` of a variable-size value
in place starts at a multiple of 8 (`WRITE_PARTREF` stores two 8-byte words at `slot.p`). -/
def AlignP : Prop :=
  ∀ m a, entry m a → writes m a = true → (slotRef m a).form = formPlace →
    (nodeRec (D m a) (nodeIndex m a)).sszSize = 0 → (slotRef m a).p % 8 = 0

/-- Finding B2: in write mode a variable-size value in place has its offset base at or below
`cursor.next`. `WRITE_PARTREF` stores `next − b` with a 64-bit `sub`; the reference stores
the natural-number difference, 0 when `b > next`. The entry does not state `b ≤ next`. -/
def BaseNext : Prop :=
  ∀ m a, entry m a → writes m a = true → (slotRef m a).form = formPlace →
    (nodeRec (D m a) (nodeIndex m a)).sszSize = 0 → (slotRef m a).b ≤ next m a

/-! ## Stores -/

theorem lastStore_snoc (ws : List (Nat × ByteArray)) (r : Nat) (B : ByteArray) (x : Nat) :
    lastStore (ws ++ [(r, B)]) x = if r ≤ x ∧ x < r + B.size then some B[x - r]! else lastStore ws x := by
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single]
  by_cases h : r ≤ x ∧ x < r + B.size
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem bapp (a b : ByteArray) (k : Nat) : (a ++ b)[k]! = if k < a.size then a[k]! else b[k - a.size]! := by
  split
  · rename_i h
    rw [getElem!_pos (a ++ b) k (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left h,
      getElem!_pos a k h]
  · rename_i h
    by_cases h2 : k < a.size + b.size
    · rw [getElem!_pos (a ++ b) k (by rw [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (by omega), getElem!_pos b (k - a.size) (by omega)]
    · rw [getElem!_neg (a ++ b) k (by rw [ByteArray.size_append]; omega), getElem!_neg b _ (by omega)]

theorem u64size (v : Nat) : (u64Bytes v).size = 8 := Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size v

section
variable {C : Call} (g : Good C)
include g

/-- A word store at `r + B.size` extends the last store `(r, B)` by `u64Bytes v`. -/
theorem Good.wordApp (hw : writes C.m C.a = true) {mem : Memory} {p n : Nat} {ws : List (Nat × ByteArray)}
    {r : Nat} {B : ByteArray} {v : Nat} (F : Frm C mem) (cu : Cur C ⟨p, n, ws ++ [(r, B)]⟩ mem)
    (hv : v < 2 ^ 64) (hr : r + B.size + 8 ≤ 2 ^ 64) (hX : ∀ i < 8, VR C (ofN (r + B.size + i))) :
    Frm C (mem.write64 (ofN (r + B.size)) (ofN v)) ∧
      Cur C ⟨p, n, ws ++ [(r, B ++ u64Bytes v)]⟩ (mem.write64 (ofN (r + B.size)) (ofN v)) := by
  generalize hq : r + B.size = q at hr hX ⊢
  have hW : ∀ i < 8, writable C.m C.a (ofN q + ofN i) := fun i hi => by
    rw [addN]; exact wOf hw (hX i hi)
  have hC : ∀ i < 8, ¬Within C.a.cursor 16 (ofN q + ofN i) := fun i hi => by
    rw [addN]; exact g.regionCursor hw (hX i hi)
  have curKeep : ∀ {k : Nat}, k + 8 ≤ 16 → (mem.write64 (ofN q) (ofN v)).read64 (cur C + ofN k) =
      mem.read64 (cur C + ofN k) := fun hk =>
    read64_away (X := fun z => ¬Within C.a.cursor 16 z) mem hC fun i hi hn' => hn' (g.curByte hk hi)
  have old : ∀ x, lastStore (ws ++ [(r, B)]) x =
      if r ≤ x ∧ x < q then some B[x - r]! else lastStore ws x := fun x => by
    rw [lastStore_snoc, hq]
  have new : ∀ x, lastStore (ws ++ [(r, B ++ u64Bytes v)]) x =
      if r ≤ x ∧ x < q + 8 then some (B ++ u64Bytes v)[x - r]! else lastStore ws x := fun x => by
    rw [lastStore_snoc, ByteArray.size_append, u64size, ← Nat.add_assoc, hq]
  have away : ∀ x, x < 2 ^ 64 → (q + 8 ≤ x ∨ x < q) →
      (mem.write64 (ofN q) (ofN v)).read8 (ofN x) = mem.read8 (ofN x) := fun x hx h =>
    Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (far8 hr hx h)
  refine ⟨F.wStore g hW _, ⟨?_, ?_, fun _ x b hx => ?_, fun _ x hx => ?_, ?_⟩⟩
  · have := curKeep (k := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; exact cu.pos
  · rw [curKeep (by decide)]; exact cu.next
  · change lastStore (ws ++ [(r, B ++ u64Bytes v)]) x = some b at hx
    rw [new] at hx
    apply UInt8.toBitVec_inj.mp
    show (mem.write64 (ofN q) (ofN v)).read8 (ofN x) = b.toBitVec
    by_cases h1 : r ≤ x ∧ x < q + 8
    · rw [if_pos h1] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      rw [bapp]
      by_cases h2 : q ≤ x
      · have ex : ofN x = ofN q + ofN (x - q) := by rw [addN, Nat.add_sub_cancel' h2]
        rw [if_neg (by omega), ex, Ssz.RISCV64.Bytes.read8_write64, sub_add_cancel', toNat_ofN_small (by omega),
          if_pos (by omega), extract_ofN _ _ hv, show x - r - B.size = x - q by omega, u64Bytes_get _ _ (by omega)]
      · rw [if_pos (by omega), away x (by omega) (Or.inr (by omega))]
        have := cu.holds hw x _ (by show lastStore (ws ++ [(r, B)]) x = _; rw [old, if_pos ⟨h1.1, by omega⟩])
        exact congrArg UInt8.toBitVec this
    · rw [if_neg h1] at hx
      have hx64 : x < 2 ^ 64 := by
        by_contra hc
        have := cu.fit hw x (by omega)
        change lastStore (ws ++ [(r, B)]) x = none at this
        rw [old, if_neg (by omega)] at this
        rw [this] at hx; exact absurd hx (by simp)
      rw [away x hx64 (by omega)]
      have := cu.holds hw x b (by show lastStore (ws ++ [(r, B)]) x = _; rw [old, if_neg (by omega)]; exact hx)
      exact congrArg UInt8.toBitVec this
  · show lastStore (ws ++ [(r, B ++ u64Bytes v)]) x = none
    rw [new, if_neg (by omega)]
    have := cu.fit hw x hx
    change lastStore (ws ++ [(r, B)]) x = none at this
    rwa [old, if_neg (by omega)] at this
  · intro hw' p hs hc hn
    change lastStore (ws ++ [(r, B ++ u64Bytes v)]) p.toNat = none at hn
    have ha : ¬(r ≤ p.toNat ∧ p.toNat < q + 8) := by
      intro h
      rw [new, if_pos h] at hn
      cases hn
    have pp : ofN p.toNat = p := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← pp, away _ p.isLt (by omega), pp]
    refine cu.keep hw' p hs hc ?_
    change lastStore (ws ++ [(r, B)]) p.toNat = none
    rw [old, if_neg (by omega)]
    rwa [new, if_neg ha] at hn

/-- A byte store at `q` adds the store `(q, [u])`. -/
theorem Good.byteApp (hw : writes C.m C.a = true) {mem : Memory} {p n : Nat} {ws : List (Nat × ByteArray)}
    {q : Nat} {u : UInt8} (F : Frm C mem) (cu : Cur C ⟨p, n, ws⟩ mem) (hq : q < 2 ^ 64) (hX : VR C (ofN q)) :
    Frm C (mem.write8 (ofN q) u.toBitVec) ∧ Cur C ⟨p, n, ws ++ [(q, ⟨#[u]⟩)]⟩ (mem.write8 (ofN q) u.toBitVec) := by
  have hW : writable C.m C.a (ofN q) := wOf hw hX
  have hC : ¬Within C.a.cursor 16 (ofN q) := g.regionCursor hw hX
  have new : ∀ x, lastStore (ws ++ [(q, ⟨#[u]⟩)]) x = if x = q then some u else lastStore ws x := fun x => by
    rw [lastStore_snoc]
    by_cases h : x = q
    · subst h; rw [if_pos ⟨le_refl _, by show x < x + 1; omega⟩, if_pos rfl, Nat.sub_self]; rfl
    · rw [if_neg (by show ¬(q ≤ x ∧ x < q + 1); omega), if_neg h]
  refine ⟨F.bStore g hW _, ⟨?_, ?_, fun _ x b hx => ?_, fun _ x hx => ?_, ?_⟩⟩
  · rw [curKeep8' g hC]; exact cu.pos
  · rw [curKeep8 g hC _ (k := 8) (by decide)]; exact cu.next
  · change lastStore (ws ++ [(q, ⟨#[u]⟩)]) x = some b at hx
    rw [new] at hx
    apply UInt8.toBitVec_inj.mp
    show (mem.write8 (ofN q) u.toBitVec).read8 (ofN x) = b.toBitVec
    rw [Crypto.ARM64.Imported.read8_write8]
    by_cases h : x = q
    · subst h; rw [if_pos rfl] at hx; simp only [Option.some.injEq] at hx; subst hx; rw [if_pos rfl]
    · rw [if_neg h] at hx
      have hx64 : x < 2 ^ 64 := by
        by_contra hc
        have := cu.fit hw x (by omega)
        rw [this] at hx; exact absurd hx (by simp)
      rw [if_neg (fun e => h (ofN_inj hx64 hq e))]
      exact congrArg UInt8.toBitVec (cu.holds hw x b hx)
  · show lastStore (ws ++ [(q, ⟨#[u]⟩)]) x = none
    rw [new, if_neg (by omega)]
    exact cu.fit hw x hx
  · intro hw' p hs hc hn
    change lastStore (ws ++ [(q, ⟨#[u]⟩)]) p.toNat = none at hn
    have ha : p.toNat ≠ q := by
      intro h
      rw [new, if_pos h] at hn
      cases hn
    have hne : p ≠ ofN q := fun h => ha (by rw [h, toNat_ofN_small hq])
    rw [Crypto.ARM64.Imported.read8_write8, if_neg hne]
    apply cu.keep hw' p hs hc
    rwa [new, if_neg ha] at hn

end

end Ssz.RISCV64.ssz_decode_value
