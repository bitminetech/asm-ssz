import SszProofs.Reference.DecodeStoresTop
import SszProofs.Reference.DecodeComposesLinks

/-!
The composition statements of the decode walk, proved in full:

- `decodeComposes : DecodeComposes`: the walk agrees with `Reference.decodeValue` on the
  verdict, the refusal code and the cursor, and memory after the walk's stores holds
  every written byte of every image `decodeValue` lists;
- `topComposes : TopComposes`: `DE_TOP` agrees with `Reference.decode` on the verdict,
  the code and the size, and after a write pass the stores give every byte of the top
  image from `v` (from `v + 8` for a variable-size root), padding 0;
- the contract links of `ssz_decode_value` (any `ctx.write`) and `ssz_deserialize`
  with no hypothesis beyond the contract entry.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.TopComposes

theorem holds_img {m' : Memory} {ws : List (Nat × ByteArray)} {a : Nat} {img : Image}
    (hm : HoldsStores m' ws) (hR : Realizes ws (imgT a img)) : HoldsWritten m' a img := by
  intro k _ hw
  apply hm
  rw [hR (a + k)]
  unfold imgT cell W
  rw [if_pos (by omega), show a + k - a = k by omega, if_pos hw]

/-- The part and its `PartRef` from the stores of a variable-size value in place. -/
theorem holds_part {m' : Memory} {ws : List (Nat × ByteArray)} {s : SlotRef} {nx : Nat} {pc : Image × Nat}
    (hm : HoldsStores m' ws) (hR : Realizes ws (partT s nx pc)) (h16 : s.p + 16 ≤ nx) :
    HoldsWritten m' nx pc.1 ∧ HoldsWritten m' s.p (Image.data (partRefBytes (nx - s.b) pc.2)) := by
  constructor
  · intro k _ hw
    apply hm
    rw [hR (nx + k), partT_eq]
    unfold partAt imgT cell W
    rw [if_pos (by omega), show nx + k - nx = k by omega, if_pos hw]; rfl
  · intro k hk hw
    apply hm
    rw [hR (s.p + k), partT_eq]
    unfold partAt
    rw [DecodeComposes.data_size, DecodeComposes.partRefBytes_size] at hk
    rw [imgT_lt _ _ _ (by omega)]
    unfold imgT cell W
    rw [if_pos (by omega), show s.p + k - s.p = k by omega, if_pos hw]; rfl

/-- `DecodeComposes` as restated in `DecodeWalkLink` (with the slot form and a well-formed
type): verdict, code, cursor, and the stores give every written byte of every image. -/
theorem decodeComposes : DecodeComposes := by
  intro m d i s scope pos next e hdv hi hpe hform hwf hpart
  obtain ⟨herr, hok⟩ := decode_composes m d i s scope pos next e hdv hi hpe hform hwf
  refine ⟨herr, fun r hr => ?_⟩
  obtain ⟨st, hst, hp, hnx⟩ := hok r hr
  refine ⟨st, hst, hp, hnx, fun m' hm w hw => ?_⟩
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
  simp only [dat, Nat.add_zero] at hres
  rw [hdes, hst] at hres
  obtain ⟨_, h1, _, _, haft⟩ := hres
  cases h1
  obtain ⟨ws, hws, hsr⟩ := sOk_all hpe hN hE (m := m) (valueFuel D) i s scope 0 D.fuel ⟨pos, next, []⟩ dd hi
    hneed hform hdd hwd (by simp) (by omega) hpart r.value used st (by simpa [dat] using hdes) hst
  simp only [List.nil_append] at hws
  rw [hws] at hm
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
      rw [← hr] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact holds_img hm (hsr img himg).2
    · rw [if_neg hs] at hr haft hsr
      have hs0 : (nodeRec D i).sszSize = 0 := by simpa using hs
      obtain ⟨⟨part, count⟩, hpc, _, hcont⟩ := haft
      have h16 := hpart hpl hs0
      by_cases hk : (nodeRec D i).kind = kindContainer
      · rw [if_pos hk] at hr
        obtain ⟨himg, hc1, _⟩ := hcont hk
        simp only at hc1
        subst hc1
        rw [himg _ (by rw [if_pos hk]; exact valueFuel_ge D i 1 (by omega))] at hr
        simp only [Except.ok.injEq] at hr
        rw [← hr] at hw
        obtain ⟨h1, h2⟩ := holds_part hm (hsr _ hpc).2 h16
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h1
        · exact h2
      · rw [if_neg hk] at hr
        rw [hpc _ (by rw [if_neg hk]; exact valueFuel_ge D i 1 (by omega))] at hr
        simp only [Except.ok.injEq] at hr
        rw [← hr] at hw
        obtain ⟨h1, h2⟩ := holds_part hm (hsr _ hpc).2 h16
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h1
        · exact h2
  · rw [if_neg hpl] at hr haft hsr
    obtain ⟨img, himg, _, _⟩ := haft
    rw [himg _ (by split <;> exact valueFuel_ge D i _ (by omega))] at hr
    simp only [Except.ok.injEq] at hr
    rw [← hr] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact holds_img hm (hsr img himg).2

/-- `TopComposes` as stated in `DecodeWalkLink`. -/
theorem topComposes : TopComposes := by
  intro m d v start count hv _
  obtain ⟨herr, _⟩ := top_composes m d v start count hv
  exact ⟨herr, fun val size h => top_stores m d v start count hv val size h⟩

/-- `ssz_decode_value` through the walk, `ctx.write` 0 or 1: from the walk's verdict,
cursor and stores to the contract result, for every entry (the statement of
`DecodeWalk.result_of_walk_decodeValue` with its `DecodeComposes` hypothesis discharged). -/
theorem decodeValue_link : type_of% (result_of_walk_decodeValue decodeComposes) :=
  result_of_walk_decodeValue decodeComposes

/-- `ssz_deserialize` through the walk: from the walk's verdict and the memory after the
zero fill and the write pass to the contract result, for every entry (the statement of
`DecodeWalk.result_of_walk_deserialize` with its `TopComposes` hypothesis discharged). -/
theorem deserialize_link : type_of% (result_of_walk_deserialize topComposes) :=
  result_of_walk_deserialize topComposes

/-- `ssz_deserialize_size` through the walk, from `TopComposes`. -/
theorem deserializeSize_link' : type_of% (result_iff_walk_deserializeSize topComposes) :=
  result_iff_walk_deserializeSize topComposes

end Ssz.Proofs.Reference.DecodeStores
