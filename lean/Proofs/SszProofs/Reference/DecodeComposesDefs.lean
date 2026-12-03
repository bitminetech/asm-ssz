import SszProofs.Reference.DecodeComposesBase

/-!
The induction statement of `DecodeComposes` (verdict and cursor part).

For the stream `bytesAt m pos0 (e - pos0)` and a walk with `fuel` levels of calls,
`WalkOk` says: for every node of a well-formed type, every slot form the contract
allows and every cursor inside the stream, the walk refuses exactly when v0.1.0
`deserialize(stream, scope)` refuses, with the same code; on acceptance `cursor.pos`
is past the bytes v0.1.0 read, and `cursor.next` and the images are as
`decodeValue` states them (`After`).
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-- The slot forms the contract allows for a node. -/
def FormOk (D : Descriptor) (i : Nat) (s : SlotRef) : Prop :=
  s.form = formPlace ∨ ((nodeRec D i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop))

/-- Walk fuel enough for node `i` (children have higher numbers). -/
def needW (D : Descriptor) (i : Nat) (s : SlotRef) : Nat :=
  2 * (D.nodesCount - i) + (if s.form = formPlace then 1 else 0)

/-- The in-place image of `v` at node `i`, at every image fuel from a bound. -/
def ImgF (D : Descriptor) (i : Nat) (v : Value) (img : Image) : Prop :=
  ∀ G, 2 * (D.nodesCount - i) + 2 ≤ G → fixedImage D G i v = some img

/-- The part of `v` at node `i` and its count. -/
def ImgP (D : Descriptor) (i : Nat) (v : Value) (pc : Image × Nat) : Prop :=
  ∀ G, 2 * (D.nodesCount - i) + (if (nodeRec D i).kind = kindContainer then 2 else 1) ≤ G →
    partImage D G i v = some pc

/-- The nested image of `v` at node `i`. -/
def ImgV (D : Descriptor) (i : Nat) (v : Value) (img : Image) : Prop :=
  ∀ G, 2 * (D.nodesCount - i) + (if (nodeRec D i).kind = kindContainer then 1 else 2) ≤ G →
    varImage D G i v = some img

/-- After an accepted value `v` at node `i`, slot `s`, from `cursor.next = nx`: the
new `cursor.next` and the images `decodeValue` uses. -/
def After (D : Descriptor) (i : Nat) (s : SlotRef) (nx : Nat) (v : Value) (nx' : Nat) : Prop :=
  if s.form = formPlace then
    if (nodeRec D i).sszSize ≠ 0 then nx' = nx ∧ ∃ img, ImgF D i v img ∧ img.size = (nodeRec D i).memSize
    else ∃ pc : Image × Nat, ImgP D i v pc ∧ nx' = nx + roundUp8 pc.1.size ∧
      ((nodeRec D i).kind = kindContainer → ImgV D i v pc.1 ∧ pc.2 = 1 ∧ pc.1.size % 8 = 0)
  else ∃ img, ImgV D i v img ∧ nx' = s.p + img.size ∧ img.size % 8 = 0

/-- The walk's result `w` from state `st` against the v0.1.0 result `r`. -/
def Res (D : Descriptor) (e pos0 i : Nat) (s : SlotRef) (st : DState) :
    Except Nat (Value × Nat) → Except Nat DState → Prop
  | .error c, w => w = .error c
  | .ok (v, rel'), w => ∃ st', w = .ok st' ∧ st'.pos = pos0 + rel' ∧ rel' ≤ e - pos0 ∧
      After D i s st.next v st'.next

/-- The stream of `decodeValue`. -/
abbrev dat (m : Memory) (pos0 e : Nat) : ByteArray := bytesAt m pos0 (e - pos0)

/-- The induction statement at walk fuel `F`. -/
def WalkOk (D : Descriptor) (m : Memory) (e pos0 F : Nat) : Prop :=
  ∀ (i : Nat) (s : SlotRef) (scope rel g : Nat) (st : DState) (d : Desc),
    i < D.nodesCount → needW D i s ≤ F → FormOk D i s → D.desc g i = some d → d.wellFormed = .ok () →
    st.pos = pos0 + rel → rel ≤ e - pos0 →
    Res D e pos0 i s st (V010.deser d (dat m pos0 e) rel scope) (decWalk D m e F i s scope st)

/-! ## Small facts -/

theorem place_ne_nested : formPlace ≠ formNested := by decide

theorem finish_notNested (s : SlotRef) (h : s.form ≠ formNested) (r : Except Nat DState) :
    decFinish s r = r := by
  unfold decFinish
  cases r with
  | error c => rfl
  | ok st => simp [h]

theorem finish_place (s : SlotRef) (h : s.form = formPlace) (r : Except Nat DState) : decFinish s r = r :=
  finish_notNested s (by rw [h]; exact place_ne_nested) r

/-- Positions: a read of `k` bytes at `rel` fits the stream exactly when the walk's
`ctx.end` check passes. -/
theorem fits_iff (pos0 e rel k : Nat) (hp : pos0 ≤ e) : rel + k ≤ e - pos0 ↔ ¬e < pos0 + rel + k := by
  omega

theorem walkOk_zero (D : Descriptor) (m : Memory) (e pos0 : Nat) : WalkOk D m e pos0 0 := by
  intro i s scope rel g st d hi hF
  unfold needW at hF
  omega

end Ssz.Proofs.Reference.DecodeComposes
