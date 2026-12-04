import SszProofs.Reference.FrameDescriptor
import SszProofs.Reference.ChildMain

/-!
Frame lemmas, support: list combinators that agree on the elements of a list, and the
builder facts that place every byte a reader reads inside the value's bytes.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.ChildBuild

/-! ## Lists -/

theorem mapM_frame {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y, f x = some y → g x = some y) →
      ∀ (ys : List β), l.mapM f = some ys → l.mapM g = some ys
  | [], _, ys, hl => hl
  | x :: l, h, ys, hl => by
    rw [List.mapM_cons] at hl ⊢
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl ⊢
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hl
    exact ⟨y, h x (by simp) y hy, rest,
      mapM_frame f g l (fun z hz w hw => h z (by simp [hz]) w hw) rest hrest, rfl⟩

theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, ys, hl, x, hx => by
    rw [List.mapM_cons] at hl
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hl
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mapM_some_mem f l rest hrest x hx

theorem filterMapM_congr {α β : Type} (f g : α → Option (Option β)) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMapM f = l.filterMapM g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMapM_cons, List.filterMapM_cons, h x (by simp),
      filterMapM_congr f g l (fun z hz => h z (by simp [hz]))]

/-! ## Builder facts -/

/-- A variable-size node: its fixed part is at least 8 bytes, and 24 bytes (a size
header and a `PartRef`) for every kind but a container. -/
theorem var_vf (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0) : 8 ≤ n.valueFixed ∧ (n.kind ≠ kindContainer → n.valueFixed = 24) := by
  obtain ⟨n', x, hn', hx, hss, _, _, hvf, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  rw [hs] at hss
  rw [hvf]
  by_cases k9 : n.kind = kindContainer
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr k9))
    have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [k9]; decide
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos k9] at hx'
    refine ⟨?_, fun h => absurd k9 h⟩
    cases hfs : D.fieldsOf n with
    | none => simp [hfs, bind] at hx'
    | some fs =>
    simp only [hfs, bind, Option.bind_some] at hx'
    split at hx'; · cases hx'
    rename_i hne
    cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
    | none => simp [hinf] at hx'
    | some infos =>
    simp only [hinf, Option.bind_some, pure] at hx'
    obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
    have hal : ∀ f ∈ infos, 1 ≤ f.align := by
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact align_pos D _ _ _ (higet j (by omega) hj)
    have hfl : 1 ≤ infos.length := by
      cases fs with
      | nil => simp at hne
      | cons _ _ => simp at hil; omega
    obtain ⟨nr, e1, e2, e3, e4, e5, e6⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
    rw [← containerFields_eq] at e1 e3 e4 e5 e6
    generalize hvb : infos.any (fun f => f.ssz = 0) = vb at hx' e1 e3 e4 e5 e6
    generalize Builder.containerFields vb infos = cf at hx' e1 e3 e4 e5 e6
    obtain ⟨recs, at_, sz, lg⟩ := cf
    simp only at hx' e3 e4
    cases vb with
    | true =>
      simp only [if_true] at hx' e3
      cases hx'
      simp only [Builder.finish, Option.getD_some]
      have := roundUp_ge at_ 8 (by omega)
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false] at hx'
      cases hx'
      simp only [Builder.finish] at hss
      omega
  · refine ⟨?_, fun _ => ?_⟩ <;>
    · have key : x.valueFixed = 24 := by
        rw [if_neg k9] at hx'
        by_cases b1 : n.kind = kindBoolean
        · rw [if_pos b1] at hx'; cases hx'; simp only [Builder.finish] at hss; omega
        rw [if_neg b1] at hx'
        by_cases b2 : n.kind = kindUint
        · rw [if_pos b2] at hx'
          split at hx'
          · cases hx'; simp only [Builder.finish] at hss ⊢; rw [if_neg (by omega)]; rfl
          · cases hx'
        rw [if_neg b2] at hx'
        by_cases b3 : n.kind = kindByteVector
        · rw [if_pos b3] at hx'; cases hx'; simp only [Builder.finish] at hss ⊢; rw [if_neg (by omega)]; rfl
        rw [if_neg b3] at hx'
        by_cases b4 : n.kind = kindByteList
        · rw [if_pos b4] at hx'; cases hx'; rfl
        rw [if_neg b4] at hx'
        by_cases b5 : n.kind = kindBitVector
        · rw [if_pos b5] at hx'; cases hx'; simp only [Builder.finish] at hss ⊢; rw [if_neg (by omega)]; rfl
        rw [if_neg b5] at hx'
        by_cases b6 : n.kind = kindBitList
        · rw [if_pos b6] at hx'; cases hx'; rfl
        rw [if_neg b6] at hx'
        by_cases b7 : n.kind = kindVector ∨ n.kind = kindList
        · rw [if_pos b7] at hx'
          simp only [bind, Option.bind_eq_some_iff] at hx'
          obtain ⟨en, _, e, _, hx'⟩ := hx'
          by_cases b8 : n.kind = kindVector ∧ e.ssz ≠ 0
          · rw [if_pos b8] at hx'; cases hx'; simp only [Builder.finish] at hss ⊢; rw [if_neg (by omega)]; rfl
          · rw [if_neg b8] at hx'; cases hx'; rfl
        · rw [if_neg b7] at hx'; cases hx'
      omega

/-- A fixed-size bit vector holds ceil(length / 8) bytes in place. -/
theorem bitVector_mem (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitVector) : n.memSize = (n.length + 7) / 8 := by
  obtain ⟨n', x, hn', hx, _, hm, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hx'
  cases hx'
  simp only [Builder.finish, Builder.ceilDiv] at *
  omega

end Ssz.Proofs.Reference.Frame
