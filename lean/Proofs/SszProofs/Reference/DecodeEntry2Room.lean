import SszProofs.Reference.DecodeEntry2Acc2
import SszProofs.Reference.DecodeBounds2Size

/-!
The room of every call inside an accepted call (task 3a), and the write pass.

- `acc_step`, `aWalk_eq`: an accepted call makes no call outside `AccOk`, at any depth.
- `natural_region`: the stores of an accepted call lie in its slot's in-place storage
  and in `[cursor.next, cursor.next after)` (in place), or in `[slot.p, cursor.next after)`
  (nested, top).
- `room_clause`: an `AccOk` call meets the room clause of the `ssz_decode_value` entry
  with `room = N − cursor.next` (in place) or `N − slot.p` (nested): the region fits, lies
  in `[v, N)`, and holds every store of the call.
- `top_acc`: the `DE_TOP` call of an accepted pass at `v` meets `AccOk` with
  `N = v + size`; `write_pass_room`: in `ssz_deserialize` that is `[value, value + size)`,
  below 2^64.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 v N : Nat}

/-- One step: an accepted `AccOk` call makes no child call outside `AccOk`. -/
theorem acc_step (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) (h : AccOk D m e pos0 v N (F + 1) i s scope st) (c : DecChild) (hc : AgreeA D m e pos0 v N F c) :
    decStep D m c e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  obtain ⟨⟨⟨hW, hp0, hb1, hb2, hsc⟩, hF⟩, ⟨r, hr, hrN⟩, hvp, hin, hvn⟩ := h
  obtain ⟨hi, hform, hwf, hpe, hpart⟩ := hW
  have hb : e - pos0 < 2 ^ 32 ∧ e ≤ 2 ^ 63 := ⟨hb1, hb2⟩
  have hn := node_of_lt hi
  unfold needW at hF
  rw [decWalk_succ] at hr
  obtain ⟨st'', hinner, _, hnx⟩ := finish_inv _ _ _ hr
  have hst'' : (nodeRec D i).sszSize = 0 → st''.next ≤ N := fun h0 => by
    rcases hrN with h' | h'
    · exact absurd h0 h'
    · omega
  unfold decStep
  dsimp only at hinner ⊢
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hF
    simp only [hpl, ne_eq, not_true_eq_false, if_false] at hinner ⊢
    by_cases hs : (nodeRec D i).sszSize = 0
    · simp only [if_pos hs] at hinner ⊢
      rw [part_acc hN hE hb i hi hwf hs F (by omega) (fun _ => by omega) c hc s.p s.b scope
        (by rcases hsc with h | h <;> omega) st st'' ⟨hp0, hpe, hvn hpl hs⟩ hinner (hst'' hs)]
    simp only [if_neg hs] at hinner ⊢
    have hin' : s.p + (nodeRec D i).memSize ≤ N := by
      unfold inPlaceOf at hin; rw [if_pos hpl, if_pos hs] at hin; exact hin
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk] at hinner ⊢
      rw [fields_acc hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc st st'' ⟨hp0, hpe⟩ hvp
        ⟨fun _ => hin', fun h => absurd h hs⟩ hinner (fun h => absurd h hs)]
    simp only [if_neg hk] at hinner ⊢
    by_cases hv : (nodeRec D i).kind = kindVector
    · simp only [if_pos hv] at hinner ⊢
      by_cases h1 : scope ≠ (nodeRec D i).sszSize
      · simp only [if_pos h1]
      simp only [if_neg h1] at hinner ⊢
      obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
      have hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0 := by
        rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
      have hvm := vector_mem hN i _ hn hv hs
      rw [fixedEntries_acc hN hE hb i _ hn (Or.inl hv) hwf hes F (by omega) c hc _ s.p s.b st st''
        ⟨hp0, hpe⟩ hinner hvp (by rw [← hvm]; exact hin')]
    simp only [if_neg hv]
  · simp only [hpl, ne_eq, not_false_eq_true, if_true] at hinner ⊢
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    rw [if_neg hpl] at hF
    have hsc' : scope < 2 ^ 32 := by rcases hsc with h | h <;> omega
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk] at hinner ⊢
      rw [fields_acc hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc
        ({ st with next := s.p + (nodeRec D i).valueFixed }) st'' ⟨hp0, hpe⟩ hvp
        ⟨fun h => absurd hs h, fun _ => Nat.le_refl _⟩ hinner (fun _ => hst'' hs)]
    · simp only [if_neg hk] at hinner ⊢
      rw [part_acc hN hE hb i hi hwf hs F (by omega) (fun h => absurd h hk) c hc (s.p + 8) s.p scope hsc'
        ({ st with next := s.p + (nodeRec D i).valueFixed }) st'' ⟨hp0, hpe, by dsimp only; omega⟩ hinner (hst'' hs)]

/-- The walk in which every call outside `AccOk` is answered by the oracle `o`. -/
noncomputable def aWalk (D : Descriptor) (m : Memory) (e pos0 v N : Nat) (o : DecChild) : Nat → DecChild
  | 0, _, _, _, _ => .error noCode
  | F + 1, i, s, scope, st =>
    open Classical in
    decStep D m (fun j s' sc st' => if AccOk D m e pos0 v N F j s' sc st' then aWalk D m e pos0 v N o F j s' sc st'
      else o j s' sc st') e i s scope st

/-- Inside an accepted `AccOk` call, no call at any depth fails `AccOk`. -/
theorem aWalk_eq (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (o : DecChild) :
    ∀ F i s scope st, AccOk D m e pos0 v N F i s scope st →
      aWalk D m e pos0 v N o F i s scope st = decWalk D m e F i s scope st
  | 0, _, _, _, _, _ => rfl
  | F + 1, i, s, scope, st, h => by
    show decStep D m _ e i s scope st = decStep D m (decWalk D m e F) e i s scope st
    apply acc_step hN hE F i s scope st h
    intro j s' sc st' hj
    simp only [if_pos hj]
    exact aWalk_eq hN hE o F j s' sc st' hj

/-! ## Where the stores land -/

theorem imgT_some (img : Image) (hI : img.written.size = img.bytes.size) (a p : Nat) (h : imgT a img p ≠ none) :
    a ≤ p ∧ p < a + img.size := by
  by_cases h1 : a ≤ p
  · refine ⟨h1, Classical.byContradiction fun h2 => h (imgT_ge img hI a p (by omega))⟩
  · exact absurd (imgT_lt img a p (by omega)) h

/-- The stores of an accepted call lie in its natural region. -/
theorem natural_region (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef)
    (scope : Nat) (st st' : DState) (h : CallOk D e pos0 F i s scope st)
    (hw : decWalk D m e F i s scope st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ ∀ p, lastStore ws p ≠ none →
      if s.form = formPlace then (s.p ≤ p ∧ p < s.p + inPlaceOf D i s) ∨ (st.next ≤ p ∧ p < st'.next)
      else s.p ≤ p ∧ p < st'.next := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, hpart⟩, hp0, _, _, _⟩, hF⟩ := h
  have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
    hform hdd hwd (by omega) (by omega)
  have S := sOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
    hform hdd hwd (by omega) (by omega) hpart
  rw [hw] at hres
  cases hv : V010.deser dd (dat m pos0 e) (st.pos - pos0) scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, _, _, haft⟩ := hres
    cases h1
    obtain ⟨ws, hws, hsr⟩ := S val rel' st' hv hw
    refine ⟨ws, hws, fun p hp => ?_⟩
    unfold After at haft
    unfold SRes at hsr
    by_cases hpl : s.form = formPlace
    · rw [if_pos hpl] at haft hsr ⊢
      by_cases hs : (nodeRec D i).sszSize ≠ 0
      · rw [if_pos hs] at haft hsr
        obtain ⟨_, img, himg, hsize⟩ := haft
        obtain ⟨hg, hR⟩ := hsr img himg
        rw [hR p] at hp
        have := imgT_some img hg.1 s.p p hp
        left
        unfold inPlaceOf; rw [if_pos hpl, if_pos hs]; omega
      · rw [if_neg hs] at haft hsr
        obtain ⟨pc, hpc, hnx, _⟩ := haft
        obtain ⟨hg, hR⟩ := hsr pc hpc
        rw [hR p] at hp
        unfold partT at hp
        cases h1 : imgT st.next pc.1 p with
        | some x =>
          have := imgT_some pc.1 hg.1 st.next p (by rw [h1]; simp)
          right; unfold roundUp8 at hnx; omega
        | none =>
          rw [h1] at hp
          simp only [Option.none_or] at hp
          have := imgT_some _ (good_data _).1 s.p p hp
          simp only [Image.size, Image.data, partRefBytes_size] at this
          left
          unfold inPlaceOf; rw [if_pos hpl, if_neg hs]; omega
    · rw [if_neg hpl] at haft hsr ⊢
      obtain ⟨img, himg, hnx, _⟩ := haft
      obtain ⟨hg, hR⟩ := hsr img himg
      rw [hR p] at hp
      split at hp
      · have hp' : imgT s.p img p ≠ none := by
          unfold imgT at hp ⊢
          split at hp
          · rw [cell_keepHeader] at hp; split at hp
            · exact absurd rfl hp
            · rw [if_pos (by assumption)]; exact hp
          · exact absurd rfl hp
        have := imgT_some img hg.1 s.p p hp'
        omega
      · have := imgT_some img hg.1 s.p p hp
        omega

/-- The region of a call inside `[v, N)`: its in-place storage, and for a variable-size
type the room `[cursor.next, N)` in place or `[slot.p, N)` nested or top. -/
def RegionOf (D : Descriptor) (i : Nat) (s : SlotRef) (st : DState) (N p : Nat) : Prop :=
  if s.form = formPlace then (s.p ≤ p ∧ p < s.p + inPlaceOf D i s) ∨
      ((nodeRec D i).sszSize = 0 ∧ st.next ≤ p ∧ p < N)
  else s.p ≤ p ∧ p < N

/-- Task 3a: an `AccOk` call (every call inside an accepted call, `aWalk_eq`) meets the
room clause of the `ssz_decode_value` entry, with `room = N − cursor.next` (variable size
in place), `N − slot.p` (nested, top) or none (fixed size): the region fits below 2^64
when `N ≤ 2^64`, lies in `[v, N)`, the call is accepted with `cursor.next` after at most
`N`, and every store of the call lies in the region. -/
theorem room_clause (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) (h : AccOk D m e pos0 v N F i s scope st) (h64 : N ≤ 2 ^ 64) :
    (if s.form = formPlace then Fits s.p (inPlaceOf D i s) ∧
        ((nodeRec D i).sszSize = 0 → st.next ≤ N ∧ Fits st.next (N - st.next))
      else s.p ≤ N ∧ Fits s.p (N - s.p)) ∧
      (∀ p, RegionOf D i s st N p → v ≤ p ∧ p < N) ∧
      ∃ st', decWalk D m e F i s scope st = .ok st' ∧ ((nodeRec D i).sszSize ≠ 0 ∨ st'.next ≤ N) ∧
        ∃ ws, st'.writes = st.writes ++ ws ∧ ∀ p, lastStore ws p ≠ none → RegionOf D i s st N p := by
  obtain ⟨hco, ⟨r, hr, hrN⟩, hvp, hin, hvn⟩ := h
  have hreg := natural_region hN hE F i s scope st r hco hr
  by_cases hpl : s.form = formPlace
  · have hnx := next_ge_of_walk D m hN hE e F i s scope st r hco.1.1 hpl hco.2 hr
    refine ⟨?_, fun p hp => ?_, r, hr, hrN, ?_⟩
    · rw [if_pos hpl]
      refine ⟨by unfold Fits; omega, fun h0 => ?_⟩
      rcases hrN with h' | h'
      · exact absurd h0 h'
      · unfold Fits; omega
    · unfold RegionOf at hp; rw [if_pos hpl] at hp
      rcases hp with h1 | ⟨h0, h1⟩
      · omega
      · have := hvn hpl h0; omega
    · obtain ⟨ws, hws, hin2⟩ := hreg
      refine ⟨ws, hws, fun p hp => ?_⟩
      have := hin2 p hp
      rw [if_pos hpl] at this
      unfold RegionOf; rw [if_pos hpl]
      rcases this with h1 | h1
      · exact Or.inl h1
      · by_cases hs : (nodeRec D i).sszSize = 0
        · rcases hrN with h' | h'
          · exact absurd hs h'
          · exact Or.inr ⟨hs, h1.1, by omega⟩
        · have := (fixed_acc hN hE F i s scope st r hco hs hr).1; omega
  · have hnx := nonplace_next hN hE F i s scope st r hco hpl hr
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hco.1.1.2.1 with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    have hrN' : r.next ≤ N := by rcases hrN with h' | h'; exact absurd hs h'; exact h'
    refine ⟨by rw [if_neg hpl]; unfold Fits; omega, fun p hp => ?_, r, hr, hrN, ?_⟩
    · unfold RegionOf at hp; rw [if_neg hpl] at hp; omega
    · obtain ⟨ws, hws, hin2⟩ := hreg
      refine ⟨ws, hws, fun p hp => ?_⟩
      have := hin2 p hp
      rw [if_neg hpl] at this
      unfold RegionOf; rw [if_neg hpl]
      omega

/-! ## `DE_TOP` and the write pass -/

/-- The `DE_TOP` call of an accepted pass at `v` meets `AccOk` with `N = v + size`. -/
theorem top_acc (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 32)
    (hend : start + count ≤ 2 ^ 63) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m d) m v start count = .ok (st, size)) :
    AccOk (descriptorAt m d) m (start + count) start v (v + size) (valueFuel (descriptorAt m d))
      (descriptorAt m d).root
      (if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then ⟨v, v, formPlace⟩
        else ⟨v, v, formTop⟩) count
      ⟨start, if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then
        v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize else 0, []⟩ := by
  have hco := top_callOk m d v start count hv hc hend
  have hN : MerkleSeq.AllValid (descriptorAt m d) := allValid_of m d hv
  have hE : (descriptorAt m d).NoEmptyVector := noEmpty_of m d hv
  generalize hD : descriptorAt m d = D at h hco hN hE ⊢
  dsimp only at hco
  unfold deTopWalk at h
  dsimp only at h
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · have hs' : ¬((nodeRec D D.root).sszSize ≠ 0) := by simpa using hs
    rw [if_neg hs'] at h
    simp only [if_neg hs'] at hco ⊢
    cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formTop⟩ count ⟨start, 0, []⟩ with
    | error c => rw [hw] at h; cases h
    | ok st0 =>
      rw [hw] at h
      have hsz : size = st0.next - v := by
        dsimp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
        · split at h
          · cases h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      have h2 := nonplace_next hN hE _ _ _ _ _ _ hco (show ¬formTop = formPlace by decide) hw
      dsimp only at h2
      refine ⟨hco, ⟨st0, hw, Or.inr (by omega)⟩, Nat.le_refl _, ?_,
        fun h _ => absurd h (show ¬formTop = formPlace by decide)⟩
      unfold inPlaceOf; rw [if_neg (show ¬formTop = formPlace by decide)]; dsimp only; omega
  · have hs' : (nodeRec D D.root).sszSize ≠ 0 := hs
    rw [if_pos hs'] at h
    simp only [if_pos hs'] at hco ⊢
    split at h
    · cases h
    · cases hw : decWalk D m (start + count) (valueFuel D) D.root ⟨v, v, formPlace⟩ count
          ⟨start, v + (nodeRec D D.root).memSize, []⟩ with
      | error c => rw [hw] at h; cases h
      | ok st0 =>
        rw [hw] at h
        dsimp only at h
        have hsz : size = (nodeRec D D.root).memSize := by
          split at h
          · cases h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
        have h2 := fixed_acc hN hE _ _ _ _ _ _ hco hs' hw
        refine ⟨hco, ⟨st0, hw, Or.inl hs'⟩, Nat.le_refl _, ?_, fun _ h => absurd h hs'⟩
        unfold inPlaceOf; rw [if_pos rfl, if_pos hs']; dsimp only; omega

theorem top_size_fixed (m : Memory) (d v start count : Nat)
    (hs : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0) (st : DState) (size : Nat)
    (h : deTopWalk (descriptorAt m d) m v start count = .ok (st, size)) :
    size = (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize := by
  unfold deTopWalk at h
  dsimp only at h
  rw [if_pos hs] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

/-- `ssz_deserialize`: when the measure pass accepts with size `size` and the value is big
enough (the call goes on to the write pass), the write pass's `DE_TOP` call at `value`
gives the same size and `value + size < 2^64`. With `top_acc` its `DE_TOP` call meets
`AccOk` with `N = value + size`, so by `aWalk_eq` and `room_clause` every call of the write
pass has its room in `[value, value + size)`. -/
theorem write_pass_room (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a)
    (st0 : DState) (size : Nat)
    (h0 : deTopWalk (descriptorAt m a.type) m 0 (a.serialized + byteListOffset m a.serialized)
      (byteListCount m a.serialized) = .ok (st0, size))
    (hroom : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 ∧
      u64At m a.value < size)) :
    a.value + size < 2 ^ 64 ∧
      ∃ st, deTopWalk (descriptorAt m a.type) m a.value (a.serialized + byteListOffset m a.serialized)
        (byteListCount m a.serialized) = .ok (st, size) := by
  obtain ⟨hdv, hbl, _, _, _, hext, _, _, _, _, _, _, hc, hend, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hroot : Contract.Deserialize.root m a = nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root := by
    simp [Contract.Deserialize.root, rootNode, Descriptor.node?, hr, nodeRec]
  unfold Contract.Deserialize.valueExtent at hext
  rw [hroot] at hext
  have hfit := fits_bytes m a.serialized hbl
  obtain ⟨herr, hok⟩ := topComposes m a.type 0 _ _ hdv hfit
  obtain ⟨_, hok'⟩ := topComposes m a.type a.value _ _ hdv hfit
  have hfix := fun hs => top_size_fixed m a.type 0 _ _ hs st0 size h0
  generalize hD : descriptorAt m a.type = D at herr hok hok' h0 hroom hfix hext ⊢
  generalize hB : bytesAt m (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) = B
    at herr hok hok'
  cases hd : Reference.decode D B with
  | error c => rw [(herr c).mp hd] at h0; cases h0
  | ok r =>
    obtain ⟨val, size'⟩ := r
    obtain ⟨st1, img1, hst1, _⟩ := hok val size' hd
    rw [hst1] at h0
    simp only [Except.ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨_, rfl⟩ := h0
    obtain ⟨st, img, hst, _⟩ := hok' val size' hd
    refine ⟨?_, st, hst⟩
    by_cases hs : (nodeRec D D.root).sszSize = 0
    · rw [if_pos hs] at hext
      have : size' ≤ u64At m a.value := by
        by_cases h' : u64At m a.value < size'
        · exact absurd ⟨hs, h'⟩ hroom
        · omega
      omega
    · rw [if_neg hs] at hext
      rw [hfix (by simpa using hs)]
      omega

end Ssz.Proofs.Reference.DecodeEntry2
