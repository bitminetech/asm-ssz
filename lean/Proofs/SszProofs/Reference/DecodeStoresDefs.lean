import SszProofs.Reference.DecodeComposesStep
import SszProofs.Reference.DecodeStoresBase

/-!
The induction statement of the stores part of `DecodeComposes` (Phase B).

For a walk call that the verdict part (`WalkOk`) covers and that v0.1.0 and the walk
both accept, the call appends stores `ws` to the list it was given, and `ws` realize
exactly the images of the value (`SRes`):

- in place, fixed size: the in-place image at `slot.p`;
- in place, variable size: the part at `cursor.next` and the `PartRef` at `slot.p`
  (`partT`);
- `SSZ_FORM_NESTED`: the nested image at `slot.p`, size header included;
- `SSZ_FORM_TOP`: the same without the size header (`keepHeader`).

Each image is also `Good` (mask as long as the bytes, padding 0).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

/-- The bytes of a part `pc` at `nx` and its `PartRef` at `s.p` (offset from `s.b`). -/
def partT (s : SlotRef) (nx : Nat) (pc : Image × Nat) (p : Nat) : Option UInt8 :=
  (imgT nx pc.1 p).or (imgT s.p (Image.data (partRefBytes (nx - s.b) pc.2)) p)

/-- The stores `ws` of an accepted call for node `i`, slot `s`, from `cursor.next = nx`
with value `v`. -/
def SRes (D : Descriptor) (i : Nat) (s : SlotRef) (nx : Nat) (v : Value) (ws : List (Nat × ByteArray)) : Prop :=
  if s.form = formPlace then
    if (nodeRec D i).sszSize ≠ 0 then ∀ img, ImgF D i v img → Good img ∧ Realizes ws (imgT s.p img)
    else ∀ pc, ImgP D i v pc → Good pc.1 ∧ Realizes ws (partT s nx pc)
  else ∀ img, ImgV D i v img → Good img ∧
    Realizes ws (imgT s.p (if s.form = formTop then keepHeader img else img))

/-- The stores statement at walk fuel `F`. -/
def SOk (D : Descriptor) (m : Memory) (e pos0 F : Nat) : Prop :=
  ∀ (i : Nat) (s : SlotRef) (scope rel g : Nat) (st : DState) (d : Desc),
    i < D.nodesCount → needW D i s ≤ F → FormOk D i s → D.desc g i = some d → d.wellFormed = .ok () →
    st.pos = pos0 + rel → rel ≤ e - pos0 →
    (s.form = formPlace → (nodeRec D i).sszSize = 0 → s.p + 16 ≤ st.next) →
    ∀ v rel' st', V010.deser d (dat m pos0 e) rel scope = .ok (v, rel') →
      decWalk D m e F i s scope st = .ok st' →
      ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws

theorem sOk_zero (D : Descriptor) (m : Memory) (e pos0 : Nat) : SOk D m e pos0 0 := by
  intro i s scope rel g st d hi hF
  unfold needW at hF
  omega

/-! ## Uniqueness of images -/

theorem imgF_uniq {D : Descriptor} {i : Nat} {v : Value} {a b : Image} (ha : ImgF D i v a) (hb : ImgF D i v b) :
    a = b := by
  have h1 := ha _ (Nat.le_refl _); rw [hb _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

theorem imgP_uniq {D : Descriptor} {i : Nat} {v : Value} {a b : Image × Nat} (ha : ImgP D i v a) (hb : ImgP D i v b) :
    a = b := by
  have h1 := ha _ (Nat.le_refl _); rw [hb _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

theorem imgV_uniq {D : Descriptor} {i : Nat} {v : Value} {a b : Image} (ha : ImgV D i v a) (hb : ImgV D i v b) :
    a = b := by
  have h1 := ha _ (Nat.le_refl _); rw [hb _ (Nat.le_refl _)] at h1; exact (Option.some.inj h1).symm

/-! ## Store lists of a state -/

theorem store_writes (st : DState) (w : Nat × ByteArray) : (st.store w).writes = st.writes ++ [w] := rfl

end Ssz.Proofs.Reference.DecodeStores
