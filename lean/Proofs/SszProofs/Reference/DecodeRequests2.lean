import SszProofs.Reference.DecodeRequests
import SszProofs.Reference.CallSiteDecodeWrite2
import SszProofs.Reference.DecodeStoresLayout

/-!
Reference lemmas the ISA proofs of `ssz_decode_value` asked for, round 4 (self calls).

- Refusal codes. `walk_err_ne0`: every refusal of the walk, at any fuel and with no
  hypothesis, is not 0 (the codes are `Status` constants; the no fuel code `noCode` is
  2^64). `callOk_err`: a `CallOk` call (enough fuel) refuses only with a code in
  `(0, 2^64)`. `child_err` (RISC-V `CallErrPos`, ARM64 `ErrNZ`): the same for a child call
  of the top step at `childFuel`.
- Images to stores. `decodeComposes_conv`: when memory holds every written byte of every
  image `decodeValue` lists, it holds every byte the walk's stores leave (the converse of
  the store part of `DecodeComposes`; the walk's stores realize the images exactly).
  `holds_of_result` (RISC-V `HoldsOfResult`): an accepted contract result in write mode
  holds every store of the accepted walk. `child_holds`: the same for a child call of the
  top step, from its reference images.
-/
set_option linter.unusedSectionVars false

namespace Ssz.Proofs.Reference.DecodeRequests2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry3
  Ssz.Proofs.Reference.DecodeRequests

/-! ## Refusal codes -/

/-- A refusal code the routine can return: not 0 and below 2^64. -/
def IsCode (c : Nat) : Prop := c ≠ 0 ∧ c < 2 ^ 64

/-- Every refusal of `r` meets `P`. -/
def Errs {α : Type} (P : Nat → Prop) (r : Except Nat α) : Prop := ∀ c, r = .error c → P c

section
variable {P : Nat → Prop}

theorem errs_ok {α : Type} (x : α) : Errs P (.ok x : Except Nat α) := fun _ h => by cases h

theorem errs_foldlM {α β : Type} (g : β → α → Except Nat β) (hg : ∀ s x, Errs P (g s x)) :
    ∀ (l : List α) (s : β), Errs P (l.foldlM g s)
  | [], s => fun _ h => by cases h
  | x :: l, s => by
    intro c h
    simp only [List.foldlM_cons] at h
    cases hgx : g s x with
    | error c' =>
      rw [hgx] at h
      exact hg s x c (hgx.trans h)
    | ok s' =>
      rw [hgx] at h
      exact errs_foldlM g hg l s' c h

theorem errs_ite {α : Type} {q : Prop} [Decidable q] {x y : Except Nat α} (hx : Errs P x) (hy : Errs P y) :
    Errs P (if q then x else y) := by
  split
  · exact hx
  · exact hy

theorem errs_finish (s : SlotRef) {r : Except Nat DState} (h : Errs P r) : Errs P (decFinish s r) := by
  intro c hc
  unfold decFinish at hc
  split at hc
  · cases hc; exact h c rfl
  · split at hc <;> cases hc

variable (hP : ∀ c, IsCode c → P c)
include hP

theorem code (c : Nat) (h0 : c ≠ 0) (h1 : c < 2 ^ 64) : P c := hP c ⟨h0, h1⟩

set_option hygiene false in
/-- Close the goals `split at h` leaves: an `.ok` against an `.error`, a status
constant, or a child refusal. -/
local macro "errs_close" : tactic => `(tactic| first
  | (cases h; done)
  | (cases h; exact code hP _ (by decide) (by decide)))

theorem errs_code {α : Type} (c : Nat) (h0 : c ≠ 0) (h1 : c < 2 ^ 64) : Errs P (.error c : Except Nat α) :=
  fun _ h => by cases h; exact code hP c h0 h1

variable (D : Descriptor) (m : Memory) (child : DecChild) (hc : ∀ j t sc st c, child j t sc st = .error c → P c)
include hP D m child hc

theorem leaf_errs (n : TypeNode) (p scope e : Nat) (st : DState) : Errs P (decLeaf m n p scope e st) := by
  intro c h
  unfold decLeaf at h
  repeat' split at h
  all_goals errs_close

theorem fixedEntries_errs (e count a stride b esz : Nat) (st : DState) :
    Errs P (decFixedEntries child e count a stride b esz st) := by
  unfold decFixedEntries
  exact errs_foldlM _ (fun s k c h => hc _ _ _ _ c h) _ _

theorem bitList_errs (n : TypeNode) (r b scope e : Nat) (st : DState) : Errs P (decBitList m n r b scope e st) := by
  intro c h
  unfold decBitList at h
  simp only at h
  repeat' split at h
  all_goals errs_close

theorem checkOffsets_errs (t scope count : Nat) : Errs P (checkOffsets m t scope count) := by
  unfold checkOffsets
  refine errs_foldlM _ (fun _ k c h => ?_) _ _
  repeat' split at h
  all_goals errs_close

theorem nestedEntries_errs (e t scope count : Nat) (st : DState) :
    Errs P (decNestedEntries m child e t scope count st) := by
  unfold decNestedEntries
  exact errs_foldlM _ (fun s k c h => hc _ _ _ _ c h) _ _

theorem varEntries_errs (n : TypeNode) (r b scope e : Nat) (st : DState) :
    Errs P (decVarEntries m child n r b scope e st) := by
  intro c h
  unfold decVarEntries at h
  simp only at h
  split at h
  · rename_i c' hx
    cases h
    revert hx
    repeat' split
    all_goals (intro hx; first | (cases hx; done) | (cases hx; exact code hP _ (by decide) (by decide)))
  · split at h
    · rename_i c' hx
      cases h
      exact checkOffsets_errs hP D m child hc _ _ _ c hx
    · exact nestedEntries_errs hP D m child hc _ _ _ _ _ c h

theorem elems_errs (n : TypeNode) (r b scope e : Nat) (st : DState) :
    Errs P (decElems D m child n r b scope e st) := by
  unfold decElems
  dsimp only
  refine errs_ite (errs_ite (errs_ok _) (errs_ite (errs_code hP _ (by decide) (by decide))
    (errs_ite (errs_code hP _ (by decide) (by decide)) ?_))) (errs_ite (errs_ok _) ?_)
  · exact fixedEntries_errs hP D m child hc _ _ _ _ _ _ _
  · exact varEntries_errs hP D m child hc _ _ _ _ _ _

theorem part_errs (i : Nat) (n : TypeNode) (r b scope e : Nat) (st : DState) :
    Errs P (decPart D m child i n r b scope e st) := by
  unfold decPart
  dsimp only
  refine errs_ite ?_ (errs_ite (errs_ite (errs_code hP _ (by decide) (by decide))
    (errs_ite (errs_code hP _ (by decide) (by decide)) (errs_ok _))) (errs_ite ?_ ?_))
  · intro c h
    split at h
    · rename_i c' hx
      cases h
      exact hc _ _ _ _ _ hx
    · cases h
  · exact bitList_errs hP D m child hc _ _ _ _ _ _
  · exact elems_errs hP D m child hc _ _ _ _ _ _

theorem fixedPass_errs (v e : Nat) (fs : List TypeField) (st : DState) :
    Errs P (decFixedPass D child v e fs st) := by
  unfold decFixedPass
  refine errs_foldlM _ (fun _ f c h => ?_) _ _
  split at h
  · split at h
    · errs_close
    · errs_close
  · exact hc _ _ _ _ _ h

theorem checkSpans_errs : ∀ (sp : List (TypeField × Nat × Nat)), Errs P (checkSpans sp)
  | [] => fun _ h => by cases h
  | (_, start, stop) :: rest => by
    intro c h
    unfold checkSpans at h
    split at h
    · cases h
      split
      · exact code hP _ (by decide) (by decide)
      · exact code hP _ (by decide) (by decide)
    · exact checkSpans_errs rest c h

theorem bodies_errs (v : Nat) (sp : List (TypeField × Nat × Nat)) (st : DState) :
    Errs P (decBodies child v sp st) := by
  unfold decBodies
  exact errs_foldlM _ (fun s x c h => hc _ _ _ _ c h) _ _

theorem fields_errs (n : TypeNode) (v scope e : Nat) (st : DState) :
    Errs P (decFields D m child n v scope e st) := by
  intro c h
  unfold decFields at h
  simp only at h
  split at h
  · rename_i c' hx
    cases h
    exact fixedPass_errs hP D m child hc _ _ _ _ c hx
  · split at h
    · split at h
      · errs_close
      · errs_close
    · split at h
      · errs_close
      · split at h
        · rename_i c' hx
          cases h
          exact checkSpans_errs hP D m child hc _ c hx
        · exact bodies_errs hP D m child hc _ _ _ c h

theorem step_errs (e i : Nat) (s : SlotRef) (scope : Nat) (st : DState) :
    Errs P (decStep D m child e i s scope st) := by
  unfold decStep
  dsimp only
  refine errs_finish s (errs_ite (errs_ite ?_ ?_) (errs_ite ?_ (errs_ite ?_ (errs_ite
    (errs_ite (errs_code hP _ (by decide) (by decide)) ?_) ?_))))
  · exact fields_errs hP D m child hc _ _ _ _ _
  · exact part_errs hP D m child hc _ _ _ _ _ _ _
  · exact part_errs hP D m child hc _ _ _ _ _ _ _
  · exact fields_errs hP D m child hc _ _ _ _ _
  · exact fixedEntries_errs hP D m child hc _ _ _ _ _ _ _
  · exact leaf_errs hP D m child hc _ _ _ _ _

end

/-- **ARM64 `ErrNZ`.** Every refusal of the walk is not 0, at any fuel, with no hypothesis
(the codes are `Status` constants, and the no fuel code `noCode` is 2^64). -/
theorem walk_err_ne0 (D : Descriptor) (m : Memory) (e : Nat) :
    ∀ (F i : Nat) (s : SlotRef) (sc : Nat) (st : DState) (c : Nat), decWalk D m e F i s sc st = .error c → c ≠ 0
  | 0, _, _, _, _, c, h => by
    cases h; unfold noCode; decide
  | F + 1, i, s, sc, st, c, h => by
    rw [decWalk_succ] at h
    exact step_errs (P := fun c => c ≠ 0) (fun c hc => hc.1) D m (decWalk D m e F)
      (fun j t sc st c h => walk_err_ne0 D m e F j t sc st c h) e i s sc st c h

/-- The walk at fuel `F` with every refusal outside `IsCode` turned into `SCOPE`. -/
def cleanWalk (D : Descriptor) (m : Memory) (e F : Nat) : DecChild := fun j t sc st =>
  match decWalk D m e F j t sc st with
  | .ok r => .ok r
  | .error c => if c ≠ 0 ∧ c < 2 ^ 64 then .error c else .error Status.SCOPE

theorem cleanWalk_errs (D : Descriptor) (m : Memory) (e F : Nat) :
    ∀ j t sc st c, cleanWalk D m e F j t sc st = .error c → IsCode c := by
  intro j t sc st c h
  unfold cleanWalk at h
  split at h
  · cases h
  · split at h
    · rename_i hh; cases h; exact hh
    · cases h; exact ⟨by decide, by decide⟩

/-- A `CallOk` call (enough fuel) refuses only with a code in `(0, 2^64)`: it never runs
out of fuel. -/
theorem callOk_err {D : Descriptor} {m : Memory} {e pos0 : Nat} (hN : MerkleSeq.AllValid D)
    (hE : D.NoEmptyVector) :
    ∀ (F i : Nat) (s : SlotRef) (sc : Nat) (st : DState) (c : Nat), CallOk D e pos0 F i s sc st →
      decWalk D m e F i s sc st = .error c → IsCode c
  | 0, i, s, _, _, _, h, _ => by
    obtain ⟨⟨⟨hi, _⟩, _⟩, hF⟩ := h
    unfold needW at hF; omega
  | F + 1, i, s, sc, st, c, h, hw => by
    rw [decWalk_succ] at hw
    have hag : Agree D m e pos0 F (cleanWalk D m e F) := by
      intro j t sc' st' hco
      unfold cleanWalk
      cases hj : decWalk D m e F j t sc' st' with
      | ok r => rfl
      | error c' =>
        have := callOk_err hN hE F j t sc' st' c' hco hj
        exact if_pos this
    rw [← step_congr hN hE F i s sc st h (cleanWalk D m e F) hag] at hw
    exact step_errs (P := IsCode) (fun _ h => h) D m (cleanWalk D m e F) (cleanWalk_errs D m e F) e i s sc st c hw

/-- **RISC-V `CallErrPos`, ARM64 `ErrNZ` at a call.** A child call of the top step refuses
only with a code in `(0, 2^64)` (the walk under the entry never runs out of fuel). -/
theorem child_err (m : Memory) (a : Contract.DecodeValue.Args) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState)
    (c : Nat) (he : Contract.DecodeValue.entry m a) (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .error c) :
    c ≠ 0 ∧ c < 2 ^ 64 := by
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  exact callOk_err hN hE _ j t sc st' c hco hw


/-! ## Images to stores -/

/-- A held image fixes the byte at every address it writes. -/
theorem holds_of_img {m' : Memory} {a : Nat} {img : Image} (hw : HoldsWritten m' a img)
    (hs : img.written.size ≤ img.bytes.size) : ∀ p x, imgT a img p = some x → byteAt m' p = x := by
  intro p x h
  unfold imgT at h
  split at h
  · rename_i hap
    unfold cell at h
    split at h
    · rename_i hW
      cases h
      have hk : p - a < img.written.size := by
        unfold W at hW
        by_contra hc
        rw [Array.getElem?_eq_none (by omega)] at hW
        cases hW
      have := hw (p - a) (by unfold Image.size; omega) hW
      rwa [show a + (p - a) = p by omega] at this
    · cases h
  · cases h

theorem holds_of_realizes {m' : Memory} {ws : List (Nat × ByteArray)} {T : Nat → Option UInt8}
    (hR : Realizes ws T) (hT : ∀ p x, T p = some x → byteAt m' p = x) : HoldsStores m' ws :=
  fun p x h => hT p x (by rw [← hR p]; exact h)

theorem or_some {a b : Option UInt8} {x : UInt8} (h : a.or b = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact Or.inr h
  | some y => exact Or.inl h

theorem data_written (b : ByteArray) : (Image.data b).written.size ≤ (Image.data b).bytes.size := by
  simp [Image.data]

theorem setFalse_size : ∀ (l : List Nat) (xs : Array Bool),
    (l.foldl (fun w k => w.set! k false) xs).size = xs.size
  | [], _ => rfl
  | k :: l, xs => by
    simp only [List.foldl_cons]
    rw [setFalse_size l]
    simp

theorem keepHeader_written (img : Image) (h : img.written.size = img.bytes.size) :
    (keepHeader img).written.size ≤ (keepHeader img).bytes.size := by
  unfold keepHeader
  simp only
  rw [setFalse_size]; omega

/-- **Images to stores** (the converse of the store part of `DecodeComposes`). With the
hypotheses of `DecodeComposes`: when `decodeValue` and the walk accept, and memory holds
every written byte of every image `decodeValue` lists, memory holds every byte the walk's
stores leave. -/
theorem decodeComposes_conv (m : Memory) (d i : Nat) (s : SlotRef) (scope pos next e : Nat)
    (hdv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) (hpe : pos ≤ e)
    (hform : s.form = formPlace ∨
      ((nodeRec (descriptorAt m d) i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop)))
    (hwf : ∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hpart : s.form = formPlace → (nodeRec (descriptorAt m d) i).sszSize = 0 → s.p + 16 ≤ next)
    (r : Decoded) (hr : decodeValue (descriptorAt m d) m i s scope pos next e = .ok r)
    (st : DState) (hst : decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .ok st)
    (m' : Memory) (hm : ∀ w ∈ r.writes, HoldsWritten m' w.1 w.2) : HoldsStores m' st.writes := by
  generalize hD : descriptorAt m d = D at hi hform hwf hpart hr hst
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hdv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hdv
  obtain ⟨dd, hdd, hwd⟩ := hwf
  have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  have hneed : needW D i s ≤ valueFuel D := by
    unfold needW; split <;> exact valueFuel_ge D i _ (by omega)
  obtain ⟨d', used, hd', hdes, _⟩ := decodeValue_value D m i s scope pos next e r hr
  rw [hdd] at hd'
  cases hd'
  have hres := walkOk_all hpe hN hE (m := m) (valueFuel D) i s scope 0 D.fuel ⟨pos, next, []⟩ dd hi hneed hform
    hdd hwd (by simp) (by omega)
  simp only [dat] at hres
  rw [hdes, hst] at hres
  obtain ⟨_, h1, _, _, haft⟩ := hres
  cases h1
  obtain ⟨ws, hws, hsr⟩ := sOk_all hpe hN hE (m := m) (valueFuel D) i s scope 0 D.fuel ⟨pos, next, []⟩ dd hi
    hneed hform hdd hwd (by simp) (by omega) hpart r.value used st (by simpa [dat] using hdes) hst
  simp only [List.nil_append] at hws
  rw [hws]
  unfold decodeValue at hr
  rw [show D.descOf i = some dd from hdd, hn] at hr
  simp only [hdes] at hr
  unfold After at haft
  unfold SRes at hsr
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hr haft hsr
    by_cases hs : (nodeRec D i).sszSize ≠ 0
    · rw [if_pos hs] at hr haft hsr
      obtain ⟨_, img, himg, _⟩ := haft
      rw [himg _ (valueFuel_ge D i 2 (by omega))] at hr
      simp only [Except.ok.injEq] at hr
      obtain ⟨hg, hR⟩ := hsr img himg
      exact holds_of_realizes hR (holds_of_img (hm (s.p, img) (by rw [← hr]; simp)) (by rw [hg.1]))
    · rw [if_neg hs] at hr haft hsr
      obtain ⟨⟨part, count⟩, hpc, _, hcont⟩ := haft
      obtain ⟨hg, hR⟩ := hsr _ hpc
      have hpair : ∀ w : Nat × Image, w ∈ r.writes ↔ w = (next, part) ∨
          w = (s.p, Image.data (partRefBytes (next - s.b) count)) := by
        by_cases hk : (nodeRec D i).kind = kindContainer
        · rw [if_pos hk] at hr
          obtain ⟨himg, hc1, _⟩ := hcont hk
          simp only at hc1
          subst hc1
          rw [himg _ (by rw [if_pos hk]; exact valueFuel_ge D i 1 (by omega))] at hr
          simp only [Except.ok.injEq] at hr
          rw [← hr]; simp
        · rw [if_neg hk] at hr
          rw [hpc _ (by rw [if_neg hk]; exact valueFuel_ge D i 1 (by omega))] at hr
          simp only [Except.ok.injEq] at hr
          rw [← hr]; simp
      refine holds_of_realizes hR (fun p x hpx => ?_)
      rw [partT_eq] at hpx
      unfold partAt at hpx
      rcases or_some hpx with h | h
      · exact holds_of_img (hm _ ((hpair _).mpr (Or.inl rfl))) (by rw [hg.1]) p x h
      · exact holds_of_img (hm _ ((hpair _).mpr (Or.inr rfl))) (data_written _) p x h
  · rw [if_neg hpl] at hr haft hsr
    obtain ⟨img, himg, _, _⟩ := haft
    rw [himg _ (by split <;> exact valueFuel_ge D i _ (by omega))] at hr
    simp only [Except.ok.injEq] at hr
    obtain ⟨hg, hR⟩ := hsr img himg
    refine holds_of_realizes hR (holds_of_img (hm (s.p, if s.form = formTop then keepHeader img else img)
      (by rw [← hr]; simp)) ?_)
    split
    · exact keepHeader_written img hg.1
    · rw [hg.1]

/-- **RISC-V `HoldsOfResult`.** In write mode, an accepted contract result (status 0)
holds every byte the stores of the accepted walk leave. -/
theorem holds_of_result (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (m'' : Memory) (hres : Contract.DecodeValue.result m a 0 m'')
    (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
      ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    HoldsStores m'' st.writes := by
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he
  have hi := nodeIndex_lt _ _ hnode
  have hnr : (((descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a)).getD default) =
      nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a) := by
    have h : (descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a) =
        some (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)) := by
      unfold Descriptor.node?; exact if_pos hi
    rw [h]; rfl
  have hform' : (Contract.DecodeValue.slotRef m a).form = formPlace ∨
      ((nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 ∧
        ((Contract.DecodeValue.slotRef m a).form = formNested ∨ (Contract.DecodeValue.slotRef m a).form = formTop)) := by
    simp only [Contract.DecodeValue.D] at hform; rw [hnr] at hform; exact hform
  have hpart' : (Contract.DecodeValue.slotRef m a).form = formPlace →
      (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 →
      (Contract.DecodeValue.slotRef m a).p + 16 ≤ Contract.DecodeValue.next m a := by
    intro h1 h2; apply hpart h1; simp only [Contract.DecodeValue.D] at h2 ⊢; rw [hnr]; exact h2
  obtain ⟨herr, _⟩ := decodeComposes m a.desc _ _ _ _ _ _ hdv hi hpe hform' hwf hpart'
  unfold Contract.DecodeValue.result Contract.DecodeValue.reference at hres
  simp only [Contract.DecodeValue.D] at hres hst
  cases hr : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) with
  | error c =>
    have : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a) (valueFuel (descriptorAt m a.desc))
        (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .error c := (herr c).mp hr
    rw [this] at hst; cases hst
  | ok r =>
    rw [hr] at hres
    obtain ⟨_, _, _, h4⟩ := hres
    exact decodeComposes_conv m a.desc _ _ _ _ _ _ hdv hi hpe hform' hwf hpart' r hr st hst m'' (h4 hw1)

/-- **Child images to stores.** A child call `(j, t, sc)` of the top step from `st'` that
the walk accepts with `st''`: its stores are `st'.writes ++ ws`, and memory that holds
every written byte of every image of the call's reference holds every byte `ws` leaves. -/
theorem child_holds (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hok : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .ok st'')
    (r : Decoded)
    (hr : decodeValue (Contract.DecodeValue.D m a) m j t sc st'.pos st'.next (Contract.DecodeValue.endAddr m a) = .ok r)
    (m2 : Memory) (hm : ∀ w ∈ r.writes, HoldsWritten m2 w.1 w.2) :
    ∃ ws, st''.writes = st'.writes ++ ws ∧ HoldsStores m2 ws := by
  obtain ⟨hx, _⟩ := id he
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  obtain ⟨⟨hjl, hform, hwf, hpe, hpart⟩, hp0, _⟩ := hco.1
  rw [child_walk_prefix he h] at hok
  cases hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (valueFuel (Contract.DecodeValue.D m a)) j t sc ⟨st'.pos, st'.next, []⟩ with
  | error c => rw [hw] at hok; cases hok
  | ok r0 =>
    rw [hw] at hok
    simp only [shiftR_ok, Except.ok.injEq] at hok
    subst hok
    exact ⟨r0.writes, rfl, decodeComposes_conv m a.desc j t sc st'.pos st'.next _ hx.1 hjl hpe hform hwf hpart
      r hr r0 hw m2 hm⟩


/-! ## The stores before a child call lie apart from the child's region -/

section Fresh
open Ssz.Proofs.Reference.CallSite.DecodeRel

-- `whnf` on these runs into the readers; nothing below needs them unfolded.
attribute [local irreducible] fieldRecs

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- A byte `x` stored before the call `(j, t)` from `st'` lies apart from the call's
region for every `N` (`fresh_region`): in place, outside the in-place storage and, for a
variable-size value, below `cursor.next`; nested, below `slot.p`. -/
def Fresh (D : Descriptor) (j : Nat) (t : SlotRef) (st' : DState) (x : Nat) : Prop :=
  if t.form = formPlace then (x < t.p ∨ t.p + inPlaceOf D j t ≤ x) ∧ ((nodeRec D j).sszSize = 0 → x < st'.next)
  else x < t.p

theorem fresh_region {j : Nat} {t : SlotRef} {st' : DState} {x : Nat} (h : Fresh D j t st' x) (N : Nat) :
    ¬RegionOf D j t st' N x := by
  unfold Fresh at h
  unfold RegionOf
  by_cases hpl : t.form = formPlace
  · rw [if_pos hpl] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rintro (⟨a1, a2⟩ | ⟨a0, a1, a2⟩)
    · omega
    · have := h2 a0; omega
  · rw [if_neg hpl] at h ⊢
    omega

theorem ls_app {ws1 ws2 : List (Nat × ByteArray)} {x : Nat} (h : lastStore (ws1 ++ ws2) x ≠ none) :
    lastStore ws2 x ≠ none ∨ lastStore ws1 x ≠ none := by
  rw [lastStore_append] at h
  cases h2 : lastStore ws2 x with
  | none => rw [h2] at h; exact Or.inr h
  | some y => exact Or.inl (by simp)

theorem ls_single {a : Nat} {b : ByteArray} {x : Nat} (h : lastStore [(a, b)] x ≠ none) : a ≤ x ∧ x < a + b.size := by
  rw [lastStore_single] at h
  split at h
  · assumption
  · exact absurd rfl h

/-- The bytes a `CallOk` call stores: those before, or in its region. -/
theorem call_stores (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {j : Nat} {t : SlotRef} {sc : Nat}
    {s0 s1 : DState} (h : CallOk D e pos0 F j t sc s0) (hw : decWalk D m e F j t sc s0 = .ok s1) (x : Nat)
    (hx : lastStore s1.writes x ≠ none) :
    lastStore s0.writes x ≠ none ∨
      if t.form = formPlace then (t.p ≤ x ∧ x < t.p + inPlaceOf D j t) ∨ (s0.next ≤ x ∧ x < s1.next)
      else t.p ≤ x ∧ x < s1.next := by
  obtain ⟨ws, hws, hreg⟩ := natural_region hN hE F j t sc s0 s1 h hw
  rw [hws] at hx
  rcases ls_app hx with h1 | h1
  · exact Or.inr (hreg x h1)
  · exact Or.inl h1

theorem foldlM_snoc {α β : Type} (f : β → α → Except Nat β) (xs : List α) (y : α) (S0 s' : β)
    (h : (xs ++ [y]).foldlM f S0 = .ok s') : ∃ s0, xs.foldlM f S0 = .ok s0 ∧ f s0 y = .ok s' := by
  rw [List.foldlM_append] at h
  cases h0 : xs.foldlM f S0 with
  | error c => rw [h0] at h; cases h
  | ok s0 =>
    rw [h0] at h
    refine ⟨s0, rfl, ?_⟩
    change [y].foldlM f s0 = .ok s' at h
    simp only [List.foldlM_cons, List.foldlM_nil] at h
    cases h1 : f s0 y with
    | error c => rw [h1] at h; cases h
    | ok s1 => rw [h1] at h; cases h; rfl

theorem foldlM_range_succ {β : Type} (f : β → Nat → Except Nat β) (k : Nat) (S0 s' : β)
    (h : (List.range (k + 1)).foldlM f S0 = .ok s') : ∃ s0, (List.range k).foldlM f S0 = .ok s0 ∧ f s0 k = .ok s' := by
  rw [List.range_succ] at h
  exact foldlM_snoc f _ _ S0 s' h

theorem foldlM_take_succ {α β : Type} (f : β → α → Except Nat β) (l : List α) (k : Nat) (hk : k < l.length)
    (S0 s' : β) (h : (l.take (k + 1)).foldlM f S0 = .ok s') :
    ∃ s0, (l.take k).foldlM f S0 = .ok s0 ∧ f s0 l[k] = .ok s' := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk] at h
  exact foldlM_snoc f _ _ S0 s' h

theorem foldlM_nil_ok {α β : Type} (f : β → α → Except Nat β) (S0 s' : β) (h : ([] : List α).foldlM f S0 = .ok s') :
    s' = S0 := by
  cases h; rfl

/-- Labels 20 and 52: entries in place, each a fixed-size call `memSize` apart: every
byte stored lies below the next entry. -/
theorem fixed_below (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (el a b : Nat)
    (hes : (nodeRec D el).sszSize ≠ 0) (K : Nat) (st : DState)
    (hcall : ∀ l < K, ∀ s0, decFixedEntries (decWalk D m e F) el l a (nodeRec D el).memSize b
        (nodeRec D el).sszSize st = .ok s0 →
      CallOk D e pos0 F el ⟨a + l * (nodeRec D el).memSize, b, formPlace⟩ (nodeRec D el).sszSize s0)
    (hinit : ∀ x, lastStore st.writes x ≠ none → x < a) :
    ∀ k ≤ K, ∀ s', decFixedEntries (decWalk D m e F) el k a (nodeRec D el).memSize b (nodeRec D el).sszSize st =
      .ok s' → ∀ x, lastStore s'.writes x ≠ none → x < a + k * (nodeRec D el).memSize
  | 0, _, s', h => by
    unfold decFixedEntries at h
    rw [List.range_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
    intro x hx; have := hinit x hx; omega
  | k + 1, hk, s', h => by
    rw [fixedEntries_succ] at h
    cases h0 : decFixedEntries (decWalk D m e F) el k a (nodeRec D el).memSize b (nodeRec D el).sszSize st with
    | error c => rw [h0] at h; cases h
    | ok s0 =>
      rw [h0] at h
      have h' : decWalk D m e F el ⟨a + k * (nodeRec D el).memSize, b, formPlace⟩ (nodeRec D el).sszSize s0 =
          .ok s' := h
      have hco := hcall k (by omega) s0 h0
      have ih := fixed_below hN hE el a b hes K st hcall hinit k (by omega) s0 h0
      have hfx := (fixed_acc hN hE _ _ _ _ _ _ hco hes h').1
      have e1 : a + (k + 1) * (nodeRec D el).memSize = a + k * (nodeRec D el).memSize + (nodeRec D el).memSize := by
        rw [Nat.succ_mul]; omega
      rw [e1]
      intro x hx
      rcases call_stores hN hE hco h' x hx with h1 | h1
      · have := ih x h1; omega
      · rw [if_pos rfl] at h1
        unfold inPlaceOf at h1
        rw [if_pos rfl, if_pos hes] at h1
        dsimp only at h1
        omega

/-- Label 67: nested entries, each at `cursor.next`: every byte stored lies below
`cursor.next`, which only grows. -/
theorem nested_below (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (el t0 scope count : Nat) (S0 : DState)
    (K : Nat)
    (hcall : ∀ l < K, ∀ s0, (List.range l).foldlM (nestedStep m (decWalk D m e F) el t0 scope count) S0 = .ok s0 →
      CallOk D e pos0 F el ⟨s0.next, s0.next, formNested⟩ (nestedStop m t0 scope count l - u32At m (t0 + 4 * l)) s0)
    (hinit : ∀ x, lastStore S0.writes x ≠ none → x < S0.next) :
    ∀ k ≤ K, ∀ s', (List.range k).foldlM (nestedStep m (decWalk D m e F) el t0 scope count) S0 = .ok s' →
      S0.next ≤ s'.next ∧ ∀ x, lastStore s'.writes x ≠ none → x < s'.next
  | 0, _, s', h => by
    rw [List.range_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
    exact ⟨Nat.le_refl _, hinit⟩
  | k + 1, hk, s', h => by
    obtain ⟨s0, h0, h1⟩ := foldlM_range_succ _ k S0 s' h
    have hco := hcall k (by omega) s0 h0
    obtain ⟨ih1, ih2⟩ := nested_below hN hE el t0 scope count S0 K hcall hinit k (by omega) s0 h0
    unfold nestedStep at h1
    have hnx := nonplace_next hN hE _ _ _ _ _ _ hco (show ¬formNested = formPlace by decide) h1
    dsimp only at hnx
    refine ⟨by omega, fun x hx => ?_⟩
    rcases call_stores hN hE hco h1 x hx with h2 | h2
    · have := ih2 x h2; omega
    · rw [if_neg (show ¬formNested = formPlace by decide)] at h2
      exact h2.2

/-- The `PartRef` of a part sits below the part's first byte. -/
theorem partRef_below (hN : MerkleSeq.AllValid D) {i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (hp : CallOk D e pos0 (F + 1) i s scope st) {r b : Nat} {st0 : DState} (hP : PartAt D i s st r b st0)
    (hk1 : (nodeRec D i).kind ≠ kindContainer) (hk2 : (nodeRec D i).kind ≠ kindByteList)
    (hk3 : (nodeRec D i).kind ≠ kindBitList) :
    st0.writes = st.writes ∧ r + 16 ≤ st0.next := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, _, hpart⟩, _⟩, _⟩ := hp
  rcases hP with ⟨hpl, _, rfl, rfl, rfl⟩ | ⟨hpl, hs, rfl, rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    have hn := node_of_lt (D := D) hi
    have hvf : (nodeRec D i).valueFixed = 24 := by
      apply var_vf24 hN i _ hn hs
      rcases var_kinds hN D.fuel i dd hdd hwd _ hn hs with h | h | h | h | h
      · exact absurd h hk2
      · exact absurd h hk3
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hk1
    dsimp only; omega
  · exact ⟨rfl, hpart hpl hs⟩

theorem partRefWrite_size (r part b count : Nat) : (partRefWrite r part b count).2.size = 16 := by
  rw [partRefWrite_eq]; exact partRefBytes_size _ _


theorem chain_le (fs : List TypeField)
    (hlay : ∀ l (h : l + 1 < fs.length), fs[l].memOffset + (nodeRec D fs[l].node).memSize ≤ fs[l + 1].memOffset) :
    ∀ l k (hl : l < k) (hk : k < fs.length),
      fs[l].memOffset + (nodeRec D fs[l].node).memSize ≤ fs[k].memOffset
  | l, 0, hl, _ => absurd hl (by omega)
  | l, k + 1, hl, hk => by
    have h1 := hlay k hk
    by_cases h : l = k
    · subst h; exact h1
    · have := chain_le fs hlay l k (by omega) (by omega); omega

theorem pairwise_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (h.1 b hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (h.1 a ha')
      · exact pairwise_mem h.2 ha' hb' hab

/-- The field records of a container node: one after the other, a field variable exactly
when its type has `ssz_size` 0 (then 16 bytes and the container variable-size), and in a
variable-size container inside its fixed part. -/
theorem fields_bundle (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {i : Nat} (hi : i < D.nodesCount)
    (hk : (nodeRec D i).kind = kindContainer) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (fs : List TypeField) (hR : fieldRecs D (nodeRec D i) = fs) :
    (∀ l (h : l + 1 < fs.length),
      fs[l].memOffset + (nodeRec D fs[l].node).memSize ≤ fs[l + 1].memOffset) ∧
    ∀ f ∈ fs, (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) ∧
      ((nodeRec D f.node).sszSize = 0 → (nodeRec D i).sszSize = 0) ∧
      ((nodeRec D i).sszSize = 0 → f.memOffset + (nodeRec D f.node).memSize ≤ (nodeRec D i).valueFixed) ∧
      ((nodeRec D f.node).sszSize = 0 → (nodeRec D f.node).memSize = 16) := by
  have hn := node_of_lt (D := D) hi
  obtain ⟨fs0, hfs, _, hrec, _, _⟩ := EncodeComposes.container_facts D hN i _ hn hk
  have hFS := EncodeComposes.fieldRecs_eq D _ fs0 hfs
  have e0 : fs = fs0 := hR.symm.trans hFS
  subst e0
  refine ⟨(fields_layout D hN i _ hn hk _ hfs).1, fun f hf => ?_⟩
  have ff := CallSite.DecodeAlign.field_facts hN hE i hi hk hwf f (by rw [hR]; exact hf)
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨c, hc, _, _, _⟩ := hrec q hq
  have hr := field_room hN hE i _ hn hk hwf _ hfs _ hf (MerkleReaders.node_lt hc)
  exact ⟨ff.1, fun h0 => (ff.2 h0).2, hr.2.1, hr.2.2⟩

/-- Label 41: the fixed pass over the first `k` fields stores only in the in-place
storage of the fixed fields among them, and keeps `cursor.next`. -/
theorem pass_below (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (v : Nat) (fs : List TypeField)
    (st0 : DState)
    (hfix : ∀ l (h : l < fs.length), fieldVariable fs[l] = false → (nodeRec D fs[l].node).sszSize ≠ 0)
    (hcall : ∀ l (h : l < fs.length), fieldVariable fs[l] = false → ∀ s0,
      decFixedPass D (decWalk D m e F) v e (fs.take l) st0 = .ok s0 →
      CallOk D e pos0 F fs[l].node ⟨v + fs[l].memOffset, v, formPlace⟩ (nodeRec D fs[l].node).sszSize s0) :
    ∀ k ≤ fs.length, ∀ s', decFixedPass D (decWalk D m e F) v e (fs.take k) st0 = .ok s' →
      s'.next = st0.next ∧ ∀ x, lastStore s'.writes x ≠ none → lastStore st0.writes x ≠ none ∨
        ∃ l, ∃ h : l < fs.length, l < k ∧ fieldVariable fs[l] = false ∧ v + fs[l].memOffset ≤ x ∧
          x < v + fs[l].memOffset + (nodeRec D fs[l].node).memSize
  | 0, _, s', h => by
    unfold decFixedPass at h
    rw [List.take_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
    exact ⟨rfl, fun x hx => Or.inl hx⟩
  | k + 1, hk, s', h => by
    unfold decFixedPass at h
    obtain ⟨s0, h0, h1⟩ := foldlM_take_succ _ fs k (by omega) st0 s' h
    obtain ⟨ih1, ih2⟩ := pass_below hN hE v fs st0 hfix hcall k (by omega) s0 h0
    try dsimp only at h1
    split at h1
    · split at h1
      · cases h1
      · cases h1
        refine ⟨ih1, fun x hx => ?_⟩
        rcases ih2 x hx with h2 | ⟨l, hl, hlk, h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨l, hl, by omega, h3⟩
    · rename_i hv
      have hvf : fieldVariable fs[k] = false := by simpa using hv
      have hco := hcall k (by omega) hvf s0 h0
      have hes := hfix k (by omega) hvf
      have hfx := (fixed_acc hN hE _ _ _ _ _ _ hco hes h1).1
      refine ⟨by rw [hfx, ih1], fun x hx => ?_⟩
      rcases call_stores hN hE hco h1 x hx with h2 | h2
      · rcases ih2 x h2 with h3 | ⟨l, hl, hlk, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨l, hl, by omega, h3⟩
      · rw [if_pos rfl] at h2
        unfold inPlaceOf at h2
        rw [if_pos rfl, if_pos hes] at h2
        dsimp only at h2
        rcases h2 with h2 | h2
        · exact Or.inr ⟨k, by omega, by omega, hvf, h2⟩
        · omega

theorem varSpans_length (m : Memory) (enc scope : Nat) :
    ∀ fl : List TypeField, (varSpans m enc scope fl).length = fl.length
  | [] => rfl
  | f :: rest => by
    simp only [varSpans, List.length_cons]
    rw [varSpans_length m enc scope rest]

theorem varSpans_fst (m : Memory) (enc scope : Nat) :
    ∀ (fl : List TypeField) (l : Nat) (h : l < (varSpans m enc scope fl).length),
      (varSpans m enc scope fl)[l].1 = fl[l]'(by rw [varSpans_length] at h; exact h)
  | [], l, h => absurd h (by simp [varSpans])
  | f :: rest, 0, h => by simp [varSpans]
  | f :: rest, l + 1, h => by
    simp only [varSpans, List.getElem_cons_succ]
    exact varSpans_fst m enc scope rest l _

attribute [local irreducible] varSpans

/-- Label 49: the bodies of the first `k` variable fields store only their `PartRef`s and
from `cursor.next` on, and `cursor.next` only grows. -/
theorem bodies_below (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (v : Nat)
    (sp : List (TypeField × Nat × Nat)) (st1 : DState)
    (hvar : ∀ l (h : l < sp.length), (nodeRec D sp[l].1.node).sszSize = 0)
    (hcall : ∀ l (h : l < sp.length) s0, decBodies (decWalk D m e F) v (sp.take l) st1 = .ok s0 →
      CallOk D e pos0 F sp[l].1.node ⟨v + sp[l].1.memOffset, v, formPlace⟩ (sp[l].2.2 - sp[l].2.1) s0) :
    ∀ k ≤ sp.length, ∀ s', decBodies (decWalk D m e F) v (sp.take k) st1 = .ok s' →
      st1.next ≤ s'.next ∧ ∀ x, lastStore s'.writes x ≠ none → lastStore st1.writes x ≠ none ∨
        (∃ l, ∃ h : l < sp.length, l < k ∧ v + sp[l].1.memOffset ≤ x ∧ x < v + sp[l].1.memOffset + 16) ∨
        (st1.next ≤ x ∧ x < s'.next)
  | 0, _, s', h => by
    unfold decBodies at h
    rw [List.take_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
    exact ⟨Nat.le_refl _, fun x hx => Or.inl hx⟩
  | k + 1, hk, s', h => by
    unfold decBodies at h
    obtain ⟨s0, h0, h1⟩ := foldlM_take_succ _ sp k (by omega) st1 s' h
    obtain ⟨ih1, ih2⟩ := bodies_below hN hE v sp st1 hvar hcall k (by omega) s0 h0
    have hco := hcall k (by omega) s0 h0
    rw [show sp[k] = (sp[k].1, sp[k].2.1, sp[k].2.2) from rfl] at h1
    dsimp only at h1
    have hnx := next_ge_of_walk D m hN hE e F _ _ _ s0 s' hco.1.1 rfl hco.2 h1
    refine ⟨by omega, fun x hx => ?_⟩
    rcases call_stores hN hE hco h1 x hx with h2 | h2
    · rcases ih2 x h2 with h3 | ⟨l, hl, hlk, h3⟩ | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl ⟨l, hl, by omega, h3⟩)
      · exact Or.inr (Or.inr ⟨h3.1, by omega⟩)
    · rw [if_pos rfl] at h2
      unfold inPlaceOf at h2
      rw [if_pos rfl, if_neg (by have := hvar k (by omega); simpa using this)] at h2
      dsimp only at h2
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inl ⟨k, by omega, by omega, h2⟩)
      · exact Or.inr (Or.inr ⟨by omega, h2.2⟩)

/-- **Earlier stores apart from a child call.** Every byte stored before a child call of a
step that starts with no stores (the top step of a call) is `Fresh` for the call: apart
from the call's region for every `N`. -/
theorem call_fresh (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {i : Nat} {s : SlotRef} {scope : Nat}
    {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) (hw0 : st.writes = [])
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    ∀ x, lastStore st'.writes x ≠ none → Fresh D j t st' x := by
  have hi : i < D.nodesCount := hp.1.1.1
  have hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok () := hp.1.1.2.2.1
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre =>
    have hn := node_of_lt (D := D) hi
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
    have hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0 := by
      rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
    have hb := fixed_below hN hE _ s.p s.b hes (nodeRec D i).length st
      (fun l hl s0 hs0 => call_ok hN hE hp (DecCall.vec hpl hs hk hv hsc l hl s0 hs0))
      (fun x hx => by rw [hw0] at hx; exact absurd rfl hx) k (by omega) _ hpre
    intro x hx
    unfold Fresh
    rw [if_pos rfl]
    exact ⟨Or.inl (hb x hx), fun h0 => absurd h0 hes⟩
  | contPart hpl hs hk =>
    intro x hx; rw [hw0] at hx; exact absurd rfl hx
  | fixedField v st0 hF k hkl hfv _ hpre =>
    have hk : (nodeRec D i).kind = kindContainer := hF.1
    obtain ⟨hlay, hff⟩ := fields_bundle hN hE hi hk hwf _ rfl
    have hst0 : st0.writes = [] := by
      rcases hF.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · exact hw0
      · exact hw0
    have hfix : ∀ l (h : l < (fieldRecs D (nodeRec D i)).length),
        fieldVariable (fieldRecs D (nodeRec D i))[l] = false →
        (nodeRec D (fieldRecs D (nodeRec D i))[l].node).sszSize ≠ 0 := by
      intro l hl hv h0
      have := (hff _ (List.getElem_mem hl)).1.mpr h0
      rw [hv] at this; cases this
    have hb := pass_below hN hE v _ st0 hfix
      (fun l hl hv s0 hs0 => call_ok hN hE hp (DecCall.fixedField v st0 hF l hl hv s0 hs0)) k (by omega) _ hpre
    intro x hx
    unfold Fresh
    rw [if_pos rfl]
    refine ⟨Or.inl ?_, fun h0 => absurd h0 (hfix k hkl hfv)⟩
    rcases hb.2 x hx with h1 | ⟨l, hl, hlk, _, _, h2⟩
    · rw [hst0] at h1; exact absurd rfl h1
    · have := chain_le _ hlay l k hlk hkl
      dsimp only; omega
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    have hk : (nodeRec D i).kind = kindContainer := hF.1
    obtain ⟨hlay, hff⟩ := fields_bundle hN hE hi hk hwf _ rfl
    have hmemfl : ∀ l (hl : l < (varSpans m st0.pos scope (f0 :: rest)).length),
        (varSpans m st0.pos scope (f0 :: rest))[l].1 ∈ fieldRecs D (nodeRec D i) ∧
          fieldVariable (varSpans m st0.pos scope (f0 :: rest))[l].1 = true := by
      intro l hl
      rw [varSpans_fst m _ _ _ l hl]
      have hm : (f0 :: rest)[l]'(by rw [varSpans_length] at hl; exact hl) ∈
          (fieldRecs D (nodeRec D i)).filter fieldVariable := by
        rw [hfl]; exact List.getElem_mem _
      exact List.mem_filter.mp hm
    obtain ⟨hkm, hkv⟩ := hmemfl k hkl
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hff _ hkm
    have hk0 := hv1.mp hkv
    have hi0 := hv2 hk0
    have hmem16 := hv4 hk0
    have hst0 : st0.writes = [] ∧ st0.next = v + (nodeRec D i).valueFixed := by
      obtain ⟨_, hvp, hc⟩ := hF
      rcases hc with ⟨_, rfl⟩ | ⟨_, hs, _⟩
      · exact ⟨hw0, by rw [hvp]⟩
      · exact absurd hi0 hs
    have hfix : ∀ l (h : l < (fieldRecs D (nodeRec D i)).length),
        fieldVariable (fieldRecs D (nodeRec D i))[l] = false →
        (nodeRec D (fieldRecs D (nodeRec D i))[l].node).sszSize ≠ 0 := by
      intro l hl hv h0
      have := (hff _ (List.getElem_mem hl)).1.mpr h0
      rw [hv] at this; cases this
    have hp1 := pass_below hN hE v _ st0 hfix
      (fun l hl hv s0 hs0 => call_ok hN hE hp (DecCall.fixedField v st0 hF l hl hv s0 hs0))
      (fieldRecs D (nodeRec D i)).length (Nat.le_refl _) st1 (by rw [List.take_length]; exact hpass)
    have hb := bodies_below hN hE v _ st1 (fun l hl => (hff _ (hmemfl l hl).1).1.mp (hmemfl l hl).2)
      (fun l hl s0 hs0 => call_ok hN hE hp
        (DecCall.varField v st0 st1 hF hpass f0 rest hfl hfirst hchk l hl s0 hs0)) k (by omega) _ hpre
    have hpw : (fieldRecs D (nodeRec D i)).Pairwise
        (fun f g => f.memOffset + (nodeRec D f.node).memSize ≤ g.memOffset) :=
      List.pairwise_iff_getElem.mpr (fun l q hl hq hlq => chain_le _ hlay l q hlq hq)
    have hpwf : (f0 :: rest).Pairwise (fun f g => f.memOffset + (nodeRec D f.node).memSize ≤ g.memOffset) := by
      rw [← hfl]; exact hpw.filter _
    have hvfk := hv3 hi0
    have hb1 := hb.1
    have hp11 := hp1.1
    intro x hx
    unfold Fresh
    rw [if_pos rfl]
    unfold inPlaceOf
    rw [if_pos rfl, if_neg (by simpa using hk0)]
    dsimp only
    rcases hb.2 x hx with h1 | ⟨l, hl, hlk, h2⟩ | h3
    · rcases hp1.2 x h1 with h0 | ⟨l, hl, _, hlv, h2, h3⟩
      · rw [hst0.1] at h0; exact absurd rfl h0
      · have hne : (fieldRecs D (nodeRec D i))[l] ≠ (varSpans m st0.pos scope (f0 :: rest))[k].1 := by
          intro he; rw [he, hkv] at hlv; cases hlv
        have hlm : (fieldRecs D (nodeRec D i))[l] ∈ fieldRecs D (nodeRec D i) := List.getElem_mem hl
        have hl3 := (hff _ hlm).2.2.1 hi0
        refine ⟨?_, fun _ => by omega⟩
        rcases pairwise_mem hpw hlm hkm hne with h4 | h4
        · left; omega
        · right; omega
    · have e1 := varSpans_fst m _ _ _ l hl
      have e2 := varSpans_fst m _ _ _ k hkl
      have hR := List.pairwise_iff_getElem.mp hpwf l k (by rw [varSpans_length] at hl; exact hl)
        (by rw [varSpans_length] at hkl; exact hkl) hlk
      rw [← e1, ← e2] at hR
      obtain ⟨hlm, hlv⟩ := hmemfl l hl
      obtain ⟨hl1, _, hl3, hl4⟩ := hff _ hlm
      have := hl4 (hl1.mp hlv)
      have := hl3 hi0
      exact ⟨Or.inl (by omega), fun _ => by omega⟩
    · exact ⟨Or.inr (by omega), fun _ => h3.2⟩
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    obtain ⟨hw', hr16⟩ := partRef_below hN hp hP hk1 hk2 hk3
    have hb := fixed_below hN hE _ st0.next b hes (scope / (nodeRec D (nodeRec D i).element).sszSize)
      (elemStart D i r b scope st0)
      (fun l hl s0 hs0 => call_ok hN hE hp (DecCall.elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen l hl s0 hs0))
      (fun x hx => by
        unfold elemStart at hx
        change lastStore (st0.writes ++ [partRefWrite r st0.next b _]) x ≠ none at hx
        rw [hw', hw0, List.nil_append] at hx
        have := ls_single hx
        rw [ByteArray.size_append, u64Bytes_size, u64Bytes_size] at this
        omega) k (by omega) _ hpre
    intro x hx
    unfold Fresh
    rw [if_pos rfl]
    exact ⟨Or.inl (hb x hx), fun h0 => absurd h0 hes⟩
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre =>
    obtain ⟨hw', hr16⟩ := partRef_below hN hp hP hk1 hk2 hk3
    have hb := nested_below hN hE _ st0.pos scope count (nestedStart r b st0 count) count
      (fun l hl s0 hs0 => call_ok hN hE hp
        (DecCall.elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk l hl s0 hs0))
      (fun x hx => by
        unfold nestedStart at hx
        change lastStore (st0.writes ++ [partRefWrite r st0.next b count]) x ≠ none at hx
        rw [hw', hw0, List.nil_append] at hx
        have := ls_single hx
        rw [ByteArray.size_append, u64Bytes_size, u64Bytes_size] at this
        show x < st0.next
        omega) k (by omega) _ hpre
    intro x hx
    unfold Fresh
    rw [if_neg (show ¬formNested = formPlace by decide)]
    exact hb.2 x hx


/-- **RISC-V `PassPos`** (walk level). Label 41 of a container step: after the first `k`
fields of the fixed pass the cursor position is the start plus the field widths (`fw`:
`ssz_size`, or 4 for a variable field), at most `ctx.end`. -/
theorem pass_pos (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {i : Nat} {s : SlotRef} {scope : Nat}
    {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) {v : Nat} {st0 : DState}
    (hF : FieldsAt D i s st v st0) :
    ∀ k ≤ (fieldRecs D (nodeRec D i)).length, ∀ s',
      decFixedPass D (decWalk D m e F) v e ((fieldRecs D (nodeRec D i)).take k) st0 = .ok s' →
      s'.pos = st0.pos + (((fieldRecs D (nodeRec D i)).take k).map (EncodeComposes.fw D)).sum ∧ s'.pos ≤ e
  | 0, _, s', h => by
    unfold decFixedPass at h
    rw [List.take_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
    have hst0 : st0.pos = st.pos := by
      rcases hF.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have := hp.1.1.2.2.2.1
    refine ⟨by simp, by rw [hst0]; exact this⟩
  | k + 1, hk, s', h => by
    have hpre := h
    unfold decFixedPass at h
    obtain ⟨s0, h0, h1⟩ := foldlM_take_succ _ _ k (by omega) st0 s' h
    obtain ⟨ih1, ih2⟩ := pass_pos hN hE hp hF k (by omega) s0 h0
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append, List.sum_append]
    simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hi : i < D.nodesCount := hp.1.1.1
    have hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok () := hp.1.1.2.2.1
    have hff := (fields_bundle hN hE hi hF.1 hwf _ rfl).2 _ (List.getElem_mem (by omega : k < _))
    try dsimp only at h1
    split at h1
    · rename_i hv
      split at h1
      · cases h1
      · rename_i hle
        cases h1
        have h0' := hff.1.mp hv
        have hfw : EncodeComposes.fw D (fieldRecs D (nodeRec D i))[k] = 4 := by
          unfold EncodeComposes.fw EncodeComposes.headOf; exact if_pos h0'
        dsimp only
        omega
    · rename_i hv
      have hvf : fieldVariable (fieldRecs D (nodeRec D i))[k] = false := by simpa using hv
      have hes : (nodeRec D (fieldRecs D (nodeRec D i))[k].node).sszSize ≠ 0 := by
        intro h0; have := hff.1.mpr h0; cases this.symm.trans hvf
      have hco := call_ok hN hE hp (DecCall.fixedField v st0 hF k (by omega) hvf s0 h0)
      have hfx := (fixed_acc hN hE _ _ _ _ _ _ hco hes h1).2
      have hap := (acc_pos hN hE _ _ _ _ _ _ hco h1).2
      have hfw : EncodeComposes.fw D (fieldRecs D (nodeRec D i))[k] =
          (nodeRec D (fieldRecs D (nodeRec D i))[k].node).sszSize := by
        unfold EncodeComposes.fw EncodeComposes.headOf; exact if_neg hes
      omega


/-- Entries in place keep `cursor.next`. -/
theorem fixed_next (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (el a b : Nat)
    (hes : (nodeRec D el).sszSize ≠ 0) (K : Nat) (st : DState)
    (hcall : ∀ l < K, ∀ s0, decFixedEntries (decWalk D m e F) el l a (nodeRec D el).memSize b
        (nodeRec D el).sszSize st = .ok s0 →
      CallOk D e pos0 F el ⟨a + l * (nodeRec D el).memSize, b, formPlace⟩ (nodeRec D el).sszSize s0) :
    ∀ k ≤ K, ∀ s', decFixedEntries (decWalk D m e F) el k a (nodeRec D el).memSize b (nodeRec D el).sszSize st =
      .ok s' → s'.next = st.next
  | 0, _, s', h => by
    unfold decFixedEntries at h
    rw [List.range_zero] at h
    rw [foldlM_nil_ok _ _ _ h]
  | k + 1, hk, s', h => by
    rw [fixedEntries_succ] at h
    cases h0 : decFixedEntries (decWalk D m e F) el k a (nodeRec D el).memSize b (nodeRec D el).sszSize st with
    | error c => rw [h0] at h; cases h
    | ok s0 =>
      rw [h0] at h
      have h' : decWalk D m e F el ⟨a + k * (nodeRec D el).memSize, b, formPlace⟩ (nodeRec D el).sszSize s0 =
          .ok s' := h
      have hco := hcall k (by omega) s0 h0
      rw [(fixed_acc hN hE _ _ _ _ _ _ hco hes h').1]
      exact fixed_next hN hE el a b hes K st hcall k (by omega) s0 h0

/-- Label 30 state of a vector or list part: `cursor.next` is the caller's, or for a
nested value `slot.p + 24`. -/
theorem part_next (hN : MerkleSeq.AllValid D) {i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (hp : CallOk D e pos0 (F + 1) i s scope st) {r b : Nat} {st0 : DState} (hP : PartAt D i s st r b st0)
    (hk1 : (nodeRec D i).kind ≠ kindContainer) (hk2 : (nodeRec D i).kind ≠ kindByteList)
    (hk3 : (nodeRec D i).kind ≠ kindBitList) :
    (nodeRec D i).sszSize = 0 ∧ st0.next = if s.form = formPlace then st.next else s.p + 24 := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, _, _⟩, _⟩, _⟩ := hp
  rcases hP with ⟨hpl, _, rfl, rfl, rfl⟩ | ⟨hpl, hs, rfl, rfl, rfl⟩
  · have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    have hn := node_of_lt (D := D) hi
    have hvf : (nodeRec D i).valueFixed = 24 := by
      apply var_vf24 hN i _ hn hs
      rcases var_kinds hN D.fuel i dd hdd hwd _ hn hs with h | h | h | h | h
      · exact absurd h hk2
      · exact absurd h hk3
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hk1
    refine ⟨hs, ?_⟩
    rw [if_neg hpl]; dsimp only; rw [hvf]
  · exact ⟨hs, by rw [if_pos hpl]⟩

end Fresh


/-! ## Entry level: the self call lemmas -/

section
-- `valueRegion` is an `if` on the slot's form read from memory: kept folded.
attribute [local irreducible] Contract.DecodeValue.valueRegion fieldRecs varSpans

/-- Every byte stored before a child call of the top step is `Fresh` for the call. -/
theorem top_fresh (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st') :
    ∀ x, lastStore st'.writes x ≠ none → Fresh (Contract.DecodeValue.D m a) j t st' x := by
  obtain ⟨hco0, hN, hE⟩ := callOk_of_entry m a he []
  have hco0' : CallOk (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a) + 1) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
      ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ := by
    rw [← CallSite.DecodeChild.valueFuel_eq]; exact hco0
  exact call_fresh hN hE hco0' rfl h

/-- **RISC-V `WriteCallF` (RC2).** Write mode, a child call of the top step whose earlier
stores lie in the value region (`WalkStoresIn`, kept by `walkStoresIn_store`/`_call`):
`write_call`'s entry, reads and writes for the room `childRoom`, and every byte stored
before the call is writable for the caller and not writable for the child. -/
theorem write_call_fresh {m m' : Memory} {a : Contract.DecodeValue.Args} {j sl : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (he : Contract.DecodeValue.entry m a) (hw1 : Contract.DecodeValue.writes m a = true)
    (h : CallSite.DecodeChild.TopCall m a j t sc st') (si : WalkStoresIn m a st')
    (hs : CallSite.DecodeChild.ChildSetup m m' a sl t sc st') :
    ∃ room, Contract.DecodeValue.entry m' (CallSite.DecodeChild.childArgs m a j sl room) ∧
      (∀ p, Contract.DecodeValue.readable m' (CallSite.DecodeChild.childArgs m a j sl room) p →
        Contract.DecodeValue.readable m a p ∨ Within sl 32 p) ∧
      (∀ p, Contract.DecodeValue.writable m' (CallSite.DecodeChild.childArgs m a j sl room) p →
        Contract.DecodeValue.writable m a p) ∧
      ∀ x, lastStore st'.writes x ≠ none →
        Contract.DecodeValue.writable m a (addr x) ∧
          ¬Contract.DecodeValue.writable m' (CallSite.DecodeChild.childArgs m a j sl room) (addr x) := by
  obtain ⟨v, N, hacc, hent, _, hrd, hwr⟩ := CallSite.DecodeChild.write_call he hw1 hs h
  refine ⟨_, hent, hrd, hwr, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hx
  obtain ⟨hx64, hvr⟩ := si hw1 x y hy
  refine ⟨Or.inr ⟨hw1, hvr⟩, ?_⟩
  obtain ⟨hcur, _⟩ := region_apart m a he hw1 _ hvr
  rintro (hc | ⟨_, hvc⟩)
  · exact hcur hc
  · obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
    obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
    obtain ⟨hctx, _⟩ := id he
    obtain ⟨_, ⟨r, hr, hrN⟩, _, h4, _⟩ := hacc
    have hle1 : t.form = formPlace → (nodeRec (Contract.DecodeValue.D m a) j).sszSize = 0 → st'.next ≤ N := by
      intro hpl h0
      have := next_ge_of_walk _ m hN hE _ _ _ _ _ _ _ hco.1.1 hpl hco.2 hr
      rcases hrN with h1 | h1
      · exact absurd h0 h1
      · omega
    have hle2 : t.form ≠ formPlace → t.p ≤ N := by
      intro hpl
      unfold inPlaceOf at h4; rw [if_neg hpl] at h4; omega
    have hrg := CallSite.DecodeChild.child_vr hctx hs rfl hco.1.1.1 hle1 hle2 (addr x) hvc
    rw [CallSite.DecodeChild.addr_toNat _ hx64] at hrg
    exact fresh_region (top_fresh m a he h x hx) N hrg

/-- **ARM64 `CallStores` (RC1 + RC2 at a call).** Write mode, a child call of the top step
whose earlier stores lie in the value region, accepted with `st''`: memory `m2` that holds
the call's reference images and equals `m1` on the value region outside the call's region
(for any `N`) holds every byte of `st''`'s stores when `m1` holds those of `st'`. -/
theorem call_stores_hold (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState}
    (h : CallSite.DecodeChild.TopCall m a j t sc st') (N : Nat)
    (hok : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .ok st'')
    (si : WalkStoresIn m a st') (m1 m2 : Memory) (h1 : HoldsStores m1 st'.writes)
    (himg : ∃ r, decodeValue (Contract.DecodeValue.D m a) m j t sc st'.pos st'.next
      (Contract.DecodeValue.endAddr m a) = .ok r ∧ ∀ w ∈ r.writes, HoldsWritten m2 w.1 w.2)
    (hkeep : ∀ p : Address, Contract.DecodeValue.valueRegion m a p →
      ¬RegionOf (Contract.DecodeValue.D m a) j t st' N p.toNat → m2 p = m1 p) :
    HoldsStores m2 st''.writes := by
  obtain ⟨r, hr, hm⟩ := himg
  obtain ⟨ws, hws, hH⟩ := child_holds m a he h hok r hr m2 hm
  intro p x hx
  rw [hws, lastStore_append] at hx
  cases hl : lastStore ws p with
  | some y =>
    rw [hl] at hx
    have hyx : y = x := Option.some.inj hx
    subst hyx
    exact hH p y hl
  | none =>
    rw [hl] at hx
    change lastStore st'.writes p = some x at hx
    obtain ⟨hp64, hvr⟩ := si hw1 p x hx
    have hf := fresh_region (top_fresh m a he h p (by rw [hx]; simp)) N
    have heq := hkeep (addr p) hvr (by rw [CallSite.DecodeChild.addr_toNat _ hp64]; exact hf)
    rw [← h1 p x hx]
    unfold byteAt
    rw [heq]


/-- Every byte the stores of `st` leave is in the value region (write mode); `WalkStoresIn`
without the bound 2^64 (RISC-V `SIn`). -/
def StoresRegion (m : Memory) (a : Contract.DecodeValue.Args) (st : DState) : Prop :=
  Contract.DecodeValue.writes m a = true → ∀ x y, lastStore st.writes x = some y →
    Contract.DecodeValue.valueRegion m a (addr x)

/-- **RISC-V `KidStoresIn`.** `StoresRegion` after a child call of the top step. -/
theorem storesRegion_call {m : Memory} {a : Contract.DecodeValue.Args} (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hok : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .ok st'')
    (si : StoresRegion m a st') : StoresRegion m a st'' := by
  intro hw x y hx
  obtain ⟨_, _, _, _, v, N, hN64, _, hmap, hstep⟩ := write_inside_entry m a he hw
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  have hacc := CallSite.DecodeRel.call_acc hN hE hstep h
  obtain ⟨_, hreg, st2, hw2, _, ws, hws, hin⟩ := room_clause hN hE _ j t sc st' hacc hN64
  have e2 : st2 = st'' := by
    rw [hok] at hw2; cases hw2; rfl
  subst e2
  rw [hws, lastStore_append] at hx
  cases hl : lastStore ws x with
  | some z =>
    obtain ⟨h1, h2⟩ := hreg x (hin x (by rw [hl]; simp))
    have hx64 : x < 2 ^ 64 := by omega
    refine CallSite.DecodeChild.parent_region m a (nodeIndex_lt_of_entry m a he) hmap (addr x) ?_ ?_
    · simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h1
    · simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h2
  | none =>
    rw [hl] at hx
    simp only [Option.none_or] at hx
    exact si hw x y hx


theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := MerklePacked.readLE_lt m 8 a

/-- **RISC-V `KidFit`.** Both modes: the slot `b`, the form, the scope and the walk state's
`pos` of a child call of the top step are below 2^64. The slot `p` and the walk state's
`next` are below 2^64 in write mode and, in measure mode, for a child of a variable-size
type. In measure mode the slot `p` and `cursor.next` of a child of a fixed-size type are
the walk's numbers modulo 2^64 (no address is formed from them). -/
theorem top_fit (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st') :
    (t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) ∧ st'.pos < 2 ^ 64 ∧
      ((Contract.DecodeValue.writes m a = true ∨ (nodeRec (Contract.DecodeValue.D m a) j).sszSize = 0) →
        t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64) := by
  obtain ⟨hco0, hN, hE⟩ := callOk_of_entry m a he []
  have hco0' : CallOk (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a) + 1) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
      ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ := by
    rw [← CallSite.DecodeChild.valueFuel_eq]; exact hco0
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  have hj : j < (Contract.DecodeValue.D m a).nodesCount := hco.1.1.1
  have hpos : st'.pos < 2 ^ 64 := by have := hco.1.1.2.2.2.1; have := hco.1.2.2.2.1; omega
  have hsc : sc < 2 ^ 64 := by
    rcases hco.1.2.2.2.2 with h1 | h1
    · omega
    · rw [h1]; exact ssz_lt _ _
  have tp : (Contract.DecodeValue.slotRef m a).p < 2 ^ 64 := u64At_lt _ _
  have tb : (Contract.DecodeValue.slotRef m a).b < 2 ^ 64 := u64At_lt _ _
  have tn : Contract.DecodeValue.next m a < 2 ^ 64 := u64At_lt _ _
  -- the child's own bounds: `MB` (measure mode) or `AccOk` (write mode)
  have G1 : Contract.DecodeValue.writes m a = true →
      (nodeRec (Contract.DecodeValue.D m a) j).sszSize ≠ 0 → t.p < 2 ^ 64 := by
    intro hw hs
    have hpl : t.form = formPlace := by
      rcases hco.1.1.2.1 with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hs
    obtain ⟨_, _, _, _, v, N, hN64, _, _, hstep⟩ := write_inside_entry m a he hw
    obtain ⟨_, _, _, hin, _⟩ := CallSite.DecodeRel.call_acc hN hE hstep h
    have h1 := MerkleWalkBounds.node_mem_pos _ hN j _ (node_of_lt hj) hs
    unfold inPlaceOf at hin
    rw [if_pos hpl, if_pos hs] at hin
    omega
  -- a child of a fixed-size type: only write mode is left
  have W1 : ∀ {q : Prop}, (nodeRec (Contract.DecodeValue.D m a) j).sszSize ≠ 0 →
      (Contract.DecodeValue.writes m a = true → q) →
      (Contract.DecodeValue.writes m a = true ∨ (nodeRec (Contract.DecodeValue.D m a) j).sszSize = 0) → q := by
    intro q hs hq hor
    rcases hor with hw | h0
    · exact hq hw
    · exact absurd h0 hs
  have G2 : (nodeRec (Contract.DecodeValue.D m a) j).sszSize = 0 →
      (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 →
      t.p < 2 ^ 64 ∧ (t.form = formPlace → st'.next < 2 ^ 64) := by
    intro hs hs0
    have hpart := hco.1.1.2.2.2.2
    cases hw : Contract.DecodeValue.writes m a with
    | false =>
      have hmb := (CallSite.DecodeChild.top_mok he hw h).2
      unfold MB at hmb
      rw [if_neg (by omega)] at hmb
      by_cases hpl : t.form = formPlace
      · rw [if_pos hpl] at hmb
        have := hpart hpl hs
        exact ⟨by omega, fun _ => by omega⟩
      · rw [if_neg hpl] at hmb
        exact ⟨by omega, fun h' => absurd h' hpl⟩
    | true =>
      obtain ⟨_, _, _, _, v, N, _, hNv, _, hstep⟩ := write_inside_entry m a he hw
      have hN' := hNv hs0
      obtain ⟨_, ⟨r', hr', hrN⟩, _, hin, _⟩ := CallSite.DecodeRel.call_acc hN hE hstep h
      by_cases hpl : t.form = formPlace
      · have := next_ge_of_walk _ m hN hE _ _ _ _ _ _ _ hco.1.1 hpl hco.2 hr'
        have := hpart hpl hs
        rcases hrN with h1 | h1
        · exact absurd hs h1
        · exact ⟨by omega, fun _ => by omega⟩
      · unfold inPlaceOf at hin
        rw [if_neg hpl] at hin
        exact ⟨by omega, fun h' => absurd h' hpl⟩
  have hform : ∀ f : Nat, f = formPlace ∨ f = formNested → f < 2 ^ 64 := by
    rintro f (rfl | rfl) <;> decide
  cases h with
  | vec hpl hs hk hv hsc' k hkl _ hpre =>
    have hn := node_of_lt (D := Contract.DecodeValue.D m a) hco0.1.1.1
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts _ hN _ _ hn hv
    have hes : (nodeRec (Contract.DecodeValue.D m a)
        (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)).element).sszSize ≠ 0 := by
      rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
    have hnx := fixed_next hN hE _ _ _ hes _ _
      (fun l hl s0 hs0 => CallSite.DecodeRel.call_ok hN hE hco0' (CallSite.DecodeRel.DecCall.vec hpl hs hk hv hsc' l hl s0 hs0))
      k (by omega) _ hpre
    refine ⟨⟨tb, hform _ (Or.inl rfl), hsc⟩, hpos, W1 hes (fun hw => ⟨G1 hw hes, ?_⟩)⟩
    rw [hnx]; exact tn
  | contPart hpl hs hk =>
    exact ⟨⟨tn, hform _ (Or.inr rfl), hsc⟩, hpos, fun _ => ⟨tn, tn⟩⟩
  | fixedField v st0 hF k hkl hfv _ hpre =>
    have hi := hco0.1.1.1
    have hwf := hco0.1.1.2.2.1
    obtain ⟨_, hff⟩ := fields_bundle hN hE hi hF.1 hwf _ rfl
    have hfix : ∀ l (h : l < (fieldRecs (Contract.DecodeValue.D m a) (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a))).length),
        fieldVariable (fieldRecs (Contract.DecodeValue.D m a) (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)))[l] = false →
        (nodeRec (Contract.DecodeValue.D m a)
          (fieldRecs (Contract.DecodeValue.D m a) (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)))[l].node).sszSize ≠ 0 := by
      intro l hl hv h0
      have := (hff _ (List.getElem_mem hl)).1.mpr h0
      cases this.symm.trans hv
    have hp1 := pass_below hN hE v _ st0 hfix
      (fun l hl hv s0 hs0 => CallSite.DecodeRel.call_ok hN hE hco0' (CallSite.DecodeRel.DecCall.fixedField v st0 hF l hl hv s0 hs0))
      k (by omega) _ hpre
    obtain ⟨_, hvp, hc⟩ := hF
    have hnx : Contract.DecodeValue.writes m a = true → st0.next < 2 ^ 64 := by
      intro hw
      rcases hc with ⟨hpl, rfl⟩ | ⟨_, _, rfl⟩
      · have := nest_fit m a he hpl (Or.inl hw); exact this
      · exact tn
    refine ⟨⟨by rw [hvp]; exact tp, hform _ (Or.inl rfl), hsc⟩, hpos,
      W1 (hfix k hkl hfv) (fun hw => ⟨G1 hw (hfix k hkl hfv), ?_⟩)⟩
    rw [hp1.1]; exact hnx hw
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    have hi := hco0.1.1.1
    have hwf := hco0.1.1.2.2.1
    obtain ⟨_, hff⟩ := fields_bundle hN hE hi hF.1 hwf _ rfl
    have hm : (f0 :: rest)[k]'(by rw [varSpans_length] at hkl; exact hkl) ∈
        (fieldRecs (Contract.DecodeValue.D m a) (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a))).filter
          fieldVariable := by
      rw [hfl]; exact List.getElem_mem _
    obtain ⟨hkm, hkv⟩ := List.mem_filter.mp hm
    obtain ⟨hv1, hv2, _, _⟩ := hff _ hkm
    have hk0 := hv1.mp hkv
    have hi0 := hv2 hk0
    have hj0 : (nodeRec (Contract.DecodeValue.D m a)
        (varSpans m st0.pos (Contract.DecodeValue.scope m a) (f0 :: rest))[k].1.node).sszSize = 0 := by
      rw [varSpans_fst m _ _ _ k hkl]; exact hk0
    have hg := G2 hj0 hi0
    exact ⟨⟨by rw [hF.2.1]; exact tp, hform _ (Or.inl rfl), hsc⟩, hpos, fun _ => ⟨hg.1, hg.2 rfl⟩⟩
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    obtain ⟨hs0, hn0⟩ := part_next hN hco0' hP hk1 hk2 hk3
    have hnx := fixed_next hN hE _ _ _ hes _ _
      (fun l hl s0 hs0 => CallSite.DecodeRel.call_ok hN hE hco0'
      (CallSite.DecodeRel.DecCall.elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen l hl s0 hs0)) k (by omega) _ hpre
    have hb : b < 2 ^ 64 := by
      rcases hP with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
      · exact tp
      · exact tb
    refine ⟨⟨hb, hform _ (Or.inl rfl), hsc⟩, hpos, W1 hes (fun hw => ⟨G1 hw hes, ?_⟩)⟩
    rw [hnx]
    obtain ⟨hvf, r1, hr1, h64, _⟩ := write_inside_entry m a he hw
    have hcf : CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a) =
        4 * (Contract.DecodeValue.D m a).nodesCount + 7 := by
      have := CallSite.DecodeChild.valueFuel_eq (Contract.DecodeValue.D m a); omega
    rw [← hcf, decWalk_succ, CallSite.DecodeRel.step_part hP,
      CallSite.DecodeRel.part_elems _ hk1 hk2 hk3] at hr1
    unfold decElems at hr1
    dsimp only at hr1
    rw [if_pos hes, if_neg hsc0, if_neg (by simp [hdiv]), if_neg (Nat.not_lt.mpr hlen)] at hr1
    obtain ⟨r0, hr0, _, hrn⟩ := finish_inv _ _ _ hr1
    have h2 := fixed_next hN hE _ _ _ hes _ _
      (fun l hl s0 hs0 => CallSite.DecodeRel.call_ok hN hE hco0'
    (CallSite.DecodeRel.DecCall.elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen l hl s0 hs0)) _ (Nat.le_refl _) r0 hr0
    have h3 : r0.next = (CallSite.DecodeRel.elemStart _ _ r b _ st0).next := h2
    rw [← h3, ← hrn]; exact h64
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre =>
    have hs0 := (part_next hN hco0' hP hk1 hk2 hk3).1
    have := G2 hes hs0
    exact ⟨⟨this.1, hform _ (Or.inr rfl), hsc⟩, hpos, fun _ => ⟨this.1, this.1⟩⟩

end

end Ssz.Proofs.Reference.DecodeRequests2
