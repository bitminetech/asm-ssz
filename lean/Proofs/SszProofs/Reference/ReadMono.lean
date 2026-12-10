import SszProofs.Reference.MerkleVar

/-!
The value readers keep their result with more fuel and more room: a read that
succeeds with fuel `r` and capacity `cap` gives the same value with fuel `r + 1`
and any capacity `cap' ≥ cap`.
-/
namespace Ssz.Proofs.Reference.ReadMono

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerklePart

theorem mapM_mono {α β : Type} (f g : α → Option β) (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → l.mapM g = some ys
  | [], ys, hl => hl
  | x :: l, ys, hl => by
    rw [List.mapM_cons] at hl ⊢
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hl ⊢
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hl
    exact ⟨y, h x y hy, rest, mapM_mono f g h l rest hrest, rfl⟩

/-- One step of fuel, and more room, keep every reader's value. -/
def Mono (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  (∀ i p v, readFixed D m r i p = some v → readFixed D m (r + 1) i p = some v) ∧
  (∀ i a cap cap' cnt v, cap ≤ cap' → readPart D m r i a cap cnt = some v →
    readPart D m (r + 1) i a cap' cnt = some v) ∧
  (∀ i v cap cap' x, cap ≤ cap' → readNested D m r i v cap = some x → readNested D m (r + 1) i v cap' = some x) ∧
  (∀ e a cap cap' cnt vs, cap ≤ cap' → readNestedSeq D m r e a cap cnt = some vs →
    readNestedSeq D m (r + 1) e a cap' cnt = some vs) ∧
  (∀ i v s x, readVar D m r i v s = some x → readVar D m (r + 1) i v s = some x)

theorem mono_all (D : Descriptor) (m : Memory) : ∀ r, Mono D m r := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i p v h; simp [readFixed] at h
    · intro i a cap cap' cnt v _ h; simp [readPart] at h
    · intro i v cap cap' x _ h; simp [readNested] at h
    · intro e a cap cap' cnt vs _ h; simp [readNestedSeq] at h
    · intro i v s x h; simp [readVar] at h
  | succ r ih =>
    obtain ⟨hF, hP, hN, hS, hV⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i p v h
      cases hn : D.node? i with
      | none => rw [readFixed, hn] at h; cases h
      | some n =>
      rw [readFixed_succ D m r i p n hn] at h
      rw [readFixed_succ D m (r + 1) i p n hn]
      split at h; · cases h
      rw [if_neg (by assumption)]
      split at h; · rw [if_pos (by assumption)]; exact h
      rw [if_neg (by assumption)]
      split at h; · rw [if_pos (by assumption)]; exact h
      rw [if_neg (by assumption)]
      split at h; · rw [if_pos (by assumption)]; exact h
      rw [if_neg (by assumption)]
      split at h; · rw [if_pos (by assumption)]; exact h
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨e, he, vs, hvs, rfl⟩ := h
        exact ⟨e, he, vs, mapM_mono _ _ (fun k y hk => hF _ _ _ hk) _ _ hvs, rfl⟩
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨fs, hfs, vs, hvs, rfl⟩ := h
        exact ⟨fs, hfs, vs, mapM_mono _ _ (fun f y hk => hF _ _ _ hk) _ _ hvs, rfl⟩
      · cases h
    · intro i a cap cap' cnt v hc h
      cases hn : D.node? i with
      | none => rw [readPart, hn] at h; cases h
      | some n =>
      rw [readPart_succ D m r i a cap cnt n hn] at h
      rw [readPart_succ D m (r + 1) i a cap' cnt n hn]
      split at h; · cases h
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        split at h
        · rename_i hh; rw [if_pos ⟨hh.1, by omega⟩]; exact h
        · cases h
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        split at h
        · rename_i hh; rw [if_pos ⟨hh.1, by omega, hh.2.2⟩]; exact h
        · cases h
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨e, he, h⟩ := h
        refine ⟨e, he, ?_⟩
        split at h; · cases h
        rw [if_neg (by assumption)]
        split at h; · cases h
        rw [if_neg (by assumption)]
        split at h
        · rw [if_pos (by assumption)]
          split at h
          · rw [if_pos (by omega)]
            simp only [Option.map_eq_some_iff] at h ⊢
            obtain ⟨vs, hvs, rfl⟩ := h
            exact ⟨vs, mapM_mono _ _ (fun k y hk => hF _ _ _ hk) _ _ hvs, rfl⟩
          · cases h
        · rw [if_neg (by assumption)]
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨vs, hvs, rfl⟩ := h
          exact ⟨vs, hS _ _ _ _ _ _ hc hvs, rfl⟩
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        split at h
        · rw [if_pos (by assumption)]
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨x, hx, rfl⟩ := h
          exact ⟨x, hN _ _ _ _ _ hc hx, rfl⟩
        · cases h
      · cases h
    · intro i v cap cap' x hc h
      cases hn : D.node? i with
      | none => rw [readNested, hn] at h; cases h
      | some n =>
      rw [readNested, hn] at h ⊢
      simp only [Option.bind_some, bind, pure] at h ⊢
      split at h
      · rename_i hh
        rw [if_pos ⟨hh.1, hh.2.1, by omega⟩]
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨y, hy, h⟩ := h
        exact ⟨y, hV _ _ _ _ hy, h⟩
      · cases h
    · intro e a cap cap' cnt vs hc h
      induction cnt generalizing a cap cap' vs with
      | zero =>
        rw [readNestedSeq_zero] at h ⊢
        exact h
      | succ cnt ihC =>
        rw [readNestedSeq_succ] at h ⊢
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
        obtain ⟨⟨v, s⟩, hv, rest, hrest, rfl⟩ := h
        exact ⟨(v, s), hN _ _ _ _ _ hc hv, rest, ihC (a + s) (cap - s) (cap' - s) rest (by omega) hrest, rfl⟩
    · intro i v s x h
      cases hn : D.node? i with
      | none => rw [readVar, hn] at h; cases h
      | some n =>
      rw [readVar, hn] at h ⊢
      simp only [Option.bind_some, bind, pure] at h ⊢
      split at h; · cases h
      rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨fs, hfs, parts, hparts, caps, hcaps, vs, hvs, hval⟩ := h
        refine ⟨fs, hfs, parts, hparts, caps, hcaps, vs, ?_, hval⟩
        refine mapM_mono _ _ (fun kf y hy => ?_) _ _ hvs
        simp only [Option.bind_eq_some_iff] at hy ⊢
        obtain ⟨c, hc, hy⟩ := hy
        refine ⟨c, hc, ?_⟩
        split at hy
        · rw [if_pos (by assumption)]; exact hF _ _ _ hy
        · rw [if_neg (by assumption)]
          simp only [Option.bind_eq_some_iff] at hy ⊢
          obtain ⟨z, hz, hy⟩ := hy
          exact ⟨z, hz, hP _ _ _ _ _ _ (Nat.le_refl _) hy⟩
      · rw [if_neg (by assumption)]
        split at h
        · rw [if_pos (by assumption)]; exact hP _ _ _ _ _ _ (Nat.le_refl _) h
        · cases h

/-- More fuel and more room keep the value of a part. -/
theorem part_mono (D : Descriptor) (m : Memory) (r k i a cap cap' cnt : Nat) (v : Value)
    (hc : cap ≤ cap') (h : readPart D m r i a cap cnt = some v) :
    readPart D m (r + 1 + k) i a cap' cnt = some v := by
  induction k with
  | zero => exact (mono_all D m r).2.1 i a cap cap' cnt v hc h
  | succ k ih => exact (mono_all D m (r + 1 + k)).2.1 i a cap' cap' cnt v (Nat.le_refl _) ih

/-- More fuel keeps the value in place. -/
theorem fixed_mono (D : Descriptor) (m : Memory) (r k i p : Nat) (v : Value)
    (h : readFixed D m r i p = some v) : readFixed D m (r + 1 + k) i p = some v := by
  induction k with
  | zero => exact (mono_all D m r).1 i p v h
  | succ k ih => exact (mono_all D m (r + 1 + k)).1 i p v ih

/-- More fuel keeps the value with a size header. -/
theorem var_mono (D : Descriptor) (m : Memory) (r k i v s : Nat) (x : Value)
    (h : readVar D m r i v s = some x) : readVar D m (r + 1 + k) i v s = some x := by
  induction k with
  | zero => exact (mono_all D m r).2.2.2.2 i v s x h
  | succ k ih => exact (mono_all D m (r + 1 + k)).2.2.2.2 i v s x ih

end Ssz.Proofs.Reference.ReadMono
