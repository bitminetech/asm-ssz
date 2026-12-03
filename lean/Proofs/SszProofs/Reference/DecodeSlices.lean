import SszProofs.Reference.DecodeSeq

/-!
EthLib cuts the slices of a sequence out of the scope's slice; v0.1.0 reads them
in turn from the stream. Both give the same byte strings.
-/
namespace Ssz.Proofs.Reference.DecodeSlices

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeSeq

theorem slicesOf_replicate (data : ByteArray) (w : Nat) :
    ∀ n pos, slicesOf data pos (List.replicate n w) = (List.range n).map fun i => slice data (pos + i * w) w
  | 0, pos => by simp [slicesOf]
  | n + 1, pos => by
    rw [List.replicate_succ, slicesOf, slicesOf_replicate data w n (pos + w), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.succ_mul]
    congr 1
    omega

/-- EthLib's slices of a vector of fixed-size elements. -/
theorem fixed_slices (data : ByteArray) (pos w n : Nat) (hfit : pos + w * n ≤ data.size) :
    (List.range n).map (fun i => (slice data pos (w * n)).extract (i * w) ((i + 1) * w)) =
      slicesOf data pos (List.replicate n w) := by
  rw [slicesOf_replicate]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [Nat.succ_mul]
  apply slice_slice
  have : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm w n]
  exact this

/-- EthLib's slices of a sequence behind offsets, from accepted spans. -/
theorem offset_slices (data : ByteArray) (pos scope : Nat) (hfit : pos + scope ≤ data.size) :
    ∀ (offsets ss : List Nat) (o : Nat), V010.spans.go scope offsets = .ok ss → offsets.head? = some o →
      List.zipWith (fun start span => (slice data pos scope).extract start (start + span)) offsets ss =
        slicesOf data (pos + o) ss
  | [], ss, o, _, ho => by simp at ho
  | [s], ss, o, h, ho => by
    simp at ho; subst ho
    simp only [V010.spans.go] at h
    split at h
    · simp at h
    · rename_i hs
      simp only [Except.ok.injEq] at h; subst h
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, slicesOf]
      rw [slice_slice data pos scope s (scope - s) (by omega)]
  | s :: t :: rest, ss, o, h, ho => by
    simp at ho; subst ho
    simp only [V010.spans.go] at h
    split at h
    · simp at h
    · rename_i hts
      cases hr : V010.spans.go scope (t :: rest) with
      | error e => rw [hr] at h; simp [Except.map] at h
      | ok ss' =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        have hsum := (spans_go_ok scope (t :: rest) ss' hr).2 t rfl
        simp only [List.zipWith_cons_cons, slicesOf]
        rw [offset_slices data pos scope hfit (t :: rest) ss' t hr rfl]
        rw [slice_slice data pos scope s (t - s) (by omega)]
        congr 2
        omega

end Ssz.Proofs.Reference.DecodeSlices

namespace Ssz.Proofs.Reference.DecodeSlices

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeSeq

theorem vector_toOption (e : Desc) (n : Nat) (sl : ByteArray) :
    (deserialize (.vector e n) sl).toOption =
      (vectorSlices e n sl).toOption.bind fun slices => (slices.mapM (deserialize e)).toOption.map .seq := by
  rw [deserialize]
  simp only [bind, Except.bind]
  cases vectorSlices e n sl with
  | error _ => rfl
  | ok slices =>
    simp only [Except.toOption, Option.bind_some]
    rw [deserializeEach_eq]
    cases slices.mapM (deserialize e) <;> rfl

theorem list_toOption (e : Desc) (l : Nat) (sl : ByteArray) :
    (deserialize (.list e l) sl).toOption =
      (listSlices e (some l) sl).toOption.bind fun slices => (slices.mapM (deserialize e)).toOption.map .seq := by
  rw [deserialize]
  simp only [bind, Except.bind]
  cases listSlices e (some l) sl with
  | error _ => rfl
  | ok slices =>
    simp only [Except.toOption, Option.bind_some]
    rw [deserializeEach_eq]
    cases slices.mapM (deserialize e) <;> rfl

theorem vectorSlices_fixed (e : Desc) (n w : Nat) (sl : ByteArray) (hw : e.fixedSize = some w)
    (small : sl.size < 2 ^ 32) :
    (vectorSlices e n sl).toOption =
      if sl.size = w * n then some ((List.range n).map fun i => sl.extract (i * w) ((i + 1) * w)) else none := by
  unfold vectorSlices
  have big : ¬sl.size ≥ 2 ^ (8 * bytesPerOffset) := by show ¬sl.size ≥ 2 ^ 32; omega
  simp only [big, if_false, hw, bind, Except.bind, pure, Except.pure]
  by_cases hs : sl.size = w * n
  · simp [hs, Except.toOption]
  · simp [hs, Except.toOption, throw, throwThe, MonadExceptOf.throw]

end Ssz.Proofs.Reference.DecodeSlices
