import SszProofs.Reference.EncodeComposesSer
import SszProofs.Reference.Decode

/-!
The local v0.1.0 encoder agrees with the unchanged EthLib `serialize`
(ARCHITECTURE.md section 3): for a type in the asm-ssz scope, when EthLib gives an
encoding shorter than 2^32 bytes, `Reference.serialize` gives the same bytes.

EthLib refuses every byte vector, byte list, vector, list and container of 2^32 bytes
or more (`offsetOverflow`). v0.1.0 refuses only an offset of 2^32 or more (`RANGE`), so
the two differ on longer encodings, and this theorem says nothing about them.
-/
namespace Ssz.Proofs.Reference

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.EncodeComposes
  Ssz.Proofs.Reference.Decode

theorem part_le_total : ∀ (sl : Slots), ∀ x ∈ sl, x.2.size ≤ headWidth sl + bodyWidth sl
  | [], x, hx => by simp at hx
  | (b, p) :: sl, x, hx => by
    rw [hw_cons, bw_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases b <;> simp <;> omega
    · have := part_le_total sl x hx; omega

theorem offsetsOk_total : ∀ (l : Slots) (s : Nat), s + bodyWidth l < 2 ^ 32 → offsetsOk s l = true
  | [], _, _ => rfl
  | (true, p) :: l, s, h => by
    rw [bw_cons] at h
    simp only [offsetsOk]
    exact offsetsOk_total l s (by simpa using h)
  | (false, p) :: l, s, h => by
    rw [bw_cons] at h
    simp only [Bool.false_eq_true, if_false] at h
    simp only [offsetsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, offsetsOk_total l (s + p.size) (by omega)⟩

theorem layout_size (sl : Slots) :
    (headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty).size = headWidth sl + bodyWidth sl := by
  rw [ByteArray.size_append, headZ_size, bodies_size]

/-- When EthLib encodes a value of a type in scope in fewer than 2^32 bytes, the v0.1.0
encoder gives the same bytes. -/
theorem serialize_agrees {d : Desc} (hd : InScope d) : ∀ (v : Value) (bytes : ByteArray),
    EthLib.Serialization.Ssz.serialize d v = .ok bytes → bytes.size < 2 ^ 32 →
      Ssz.Reference.serialize d v = .ok bytes := by
  induction hd with
  | bool =>
    intro v bytes h _
    exact vser_basic _ _ _ rfl h
  | uint w =>
    intro v bytes h _
    exact vser_basic _ _ _ rfl h
  | byteVector n =>
    intro v bytes h _
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i data
    rw [EthLib.Serialization.Ssz.serialize] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h
        exact vser_byteVector _ _ (by simpa using hne)
  | byteList l =>
    intro v bytes h _
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i data
    rw [EthLib.Serialization.Ssz.serialize] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · rename_i hle
      split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h
        exact vser_byteList _ _ (by simpa using hle)
  | bitVector n =>
    intro v bytes h _
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i data
    rw [EthLib.Serialization.Ssz.serialize] at h
    split at h
    · rename_i heq
      simp only [Except.ok.injEq] at h; subst h
      exact vser_bitVector _ _ (by simpa using heq)
    · cases h
  | bitList l =>
    intro v bytes h _
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i data
    rw [EthLib.Serialization.Ssz.serialize] at h
    split at h
    · rename_i hle
      simp only [Except.ok.injEq] at h; subst h
      exact vser_bitList _ _ hle
    · cases h
  | vector e n _ _ ih =>
    intro v bytes h hs
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i vs
    rw [EthLib.Serialization.Ssz.serialize] at h
    split at h
    · rename_i hlen
      obtain ⟨parts, hpe, hpa⟩ := ser_seq_parts e vs bytes h
      obtain ⟨hpl, hpget⟩ := serializeEach_inv _ _ _ hpe
      have hb := assembleSequence_eq _ _ _ hpa
      have hsz : bytes.size = headWidth (parts.map fun p => (e.isFixed, p)) +
          bodyWidth (parts.map fun p => (e.isFixed, p)) := by rw [hb]; exact layout_size _
      have hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length),
          V010Encode.serialize e vs[k] = .ok parts[k] := fun k h₁ h₂ =>
        ih _ _ (hpget k h₁ h₂) (by
          have := part_le_total (parts.map fun p => (e.isFixed, p)) (e.isFixed, parts[k])
            (List.mem_map.mpr ⟨parts[k], List.getElem_mem _, rfl⟩)
          rw [← hsz] at this; exact Nat.lt_of_le_of_lt this hs)
      show V010Encode.serialize _ _ = _
      rw [vser_vector e n vs parts (List.replicate vs.length true) (by simpa using hlen) hpl (by simp)
        (fun k h₁ h₂ h₃ => by rw [List.getElem_replicate, verdict_true]; exact hk k h₁ h₂),
        all_replicate_true, Bool.and_true, offsetsOk_total _ _ (by rw [← hsz]; exact hs), verdict_true, hb]
    · cases h
  | list e l _ ih =>
    intro v bytes h hs
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i vs
    rw [EthLib.Serialization.Ssz.serialize] at h
    split at h
    · rename_i hlen
      obtain ⟨parts, hpe, hpa⟩ := ser_seq_parts e vs bytes h
      obtain ⟨hpl, hpget⟩ := serializeEach_inv _ _ _ hpe
      have hb := assembleSequence_eq _ _ _ hpa
      have hsz : bytes.size = headWidth (parts.map fun p => (e.isFixed, p)) +
          bodyWidth (parts.map fun p => (e.isFixed, p)) := by rw [hb]; exact layout_size _
      have hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length),
          V010Encode.serialize e vs[k] = .ok parts[k] := fun k h₁ h₂ =>
        ih _ _ (hpget k h₁ h₂) (by
          have := part_le_total (parts.map fun p => (e.isFixed, p)) (e.isFixed, parts[k])
            (List.mem_map.mpr ⟨parts[k], List.getElem_mem _, rfl⟩)
          rw [← hsz] at this; exact Nat.lt_of_le_of_lt this hs)
      show V010Encode.serialize _ _ = _
      rw [vser_list e l vs parts (List.replicate vs.length true) hlen hpl (by simp)
        (fun k h₁ h₂ h₃ => by rw [List.getElem_replicate, verdict_true]; exact hk k h₁ h₂),
        all_replicate_true, Bool.and_true, offsetsOk_total _ _ (by rw [← hsz]; exact hs), verdict_true, hb]
    · cases h
  | container names fs _ ih =>
    intro v bytes h hs
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i vs
    obtain ⟨parts, hpf, hpa⟩ := ser_container _ _ _ _ h
    obtain ⟨hpl, hdl, hpget⟩ := serializeFields_inv _ _ _ hpf
    have hb := assembleStruct_eq _ _ _ hpa
    have hsz : bytes.size = headWidth (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) +
        bodyWidth (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) := by rw [hb]; exact layout_size _
    have hk : ∀ k (h₀ : k < fs.length) (h₁ : k < vs.length) (h₂ : k < parts.length),
        V010Encode.serialize fs[k] vs[k] = .ok parts[k] := fun k h₀ h₁ h₂ =>
      ih fs[k] (List.getElem_mem _) _ _ (hpget k h₁ h₂ h₀) (by
        have := part_le_total (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) (fs[k].isFixed, parts[k])
          (by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp; omega, by simp⟩)
        rw [← hsz] at this; exact Nat.lt_of_le_of_lt this hs)
    show V010Encode.serialize _ _ = _
    rw [vser_container names fs vs parts (List.replicate vs.length true) hdl hpl (by simp)
      (fun k h₀ h₁ h₂ h₃ => by rw [List.getElem_replicate, verdict_true]; exact hk k h₀ h₁ h₂),
      all_replicate_true, Bool.and_true, offsetsOk_total _ _ (by rw [← hsz]; exact hs), verdict_true, hb]
  | progressiveBitList =>
    intro v bytes h _
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i data
    rw [EthLib.Serialization.Ssz.serialize] at h
    simp only [boundCheck, bind, Except.bind, pure, Except.pure] at h
    simp only [Except.ok.injEq] at h; subst h
    exact vser_progressiveBitList _ _
  | progressiveList e _ ih =>
    intro v bytes h hs
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i vs
    · obtain ⟨parts, hpe, hpa⟩ := ser_progList e vs bytes h
      obtain ⟨hpl, hpget⟩ := serializeEach_inv _ _ _ hpe
      have hb := assembleSequence_eq _ _ _ hpa
      have hsz : bytes.size = headWidth (parts.map fun p => (e.isFixed, p)) +
          bodyWidth (parts.map fun p => (e.isFixed, p)) := by rw [hb]; exact layout_size _
      have hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length),
          V010Encode.serialize e vs[k] = .ok parts[k] := fun k h₁ h₂ =>
        ih _ _ (hpget k h₁ h₂) (by
          have := part_le_total (parts.map fun p => (e.isFixed, p)) (e.isFixed, parts[k])
            (List.mem_map.mpr ⟨parts[k], List.getElem_mem _, rfl⟩)
          rw [← hsz] at this; exact Nat.lt_of_le_of_lt this hs)
      show V010Encode.serialize _ _ = _
      rw [vser_progressiveList e _ vs parts (List.replicate vs.length true) hpl (by simp)
        (fun k h₁ h₂ h₃ => by rw [List.getElem_replicate, verdict_true]; exact hk k h₁ h₂),
        all_replicate_true, Bool.and_true, offsetsOk_total _ _ (by rw [← hsz]; exact hs), verdict_true, hb]
  | progressiveContainer act names fs _ ih =>
    intro v bytes h hs
    cases v <;> try (simp [EthLib.Serialization.Ssz.serialize] at h; done)
    rename_i vs
    obtain ⟨parts, hpf, hpa⟩ := ser_progContainer _ _ _ _ _ h
    obtain ⟨hpl, hdl, hpget⟩ := serializeFields_inv _ _ _ hpf
    have hb := assembleStruct_eq _ _ _ hpa
    have hsz : bytes.size = headWidth (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) +
        bodyWidth (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) := by rw [hb]; exact layout_size _
    have hk : ∀ k (h₀ : k < fs.length) (h₁ : k < vs.length) (h₂ : k < parts.length),
        V010Encode.serialize fs[k] vs[k] = .ok parts[k] := fun k h₀ h₁ h₂ =>
      ih fs[k] (List.getElem_mem _) _ _ (hpget k h₁ h₂ h₀) (by
        have := part_le_total (List.zipWith Prod.mk (fs.map Desc.isFixed) parts) (fs[k].isFixed, parts[k])
          (by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp; omega, by simp⟩)
        rw [← hsz] at this; exact Nat.lt_of_le_of_lt this hs)
    show V010Encode.serialize _ _ = _
    rw [vser_progressiveContainer act names fs vs parts (List.replicate vs.length true) hdl hpl (by simp)
      (fun k h₀ h₁ h₂ h₃ => by rw [List.getElem_replicate, verdict_true]; exact hk k h₀ h₁ h₂),
      all_replicate_true, Bool.and_true, offsetsOk_total _ _ (by rw [← hsz]; exact hs), verdict_true, hb]

/-- The same for `ssz_serialize_size`: 24 plus EthLib's encoding length. -/
theorem serializeSize_agrees {d : Desc} (hd : InScope d) (v : Value) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize d v = .ok bytes) (hs : bytes.size < 2 ^ 32) :
    serializeSize d v = .ok (24 + bytes.size) := by
  unfold serializeSize
  rw [serialize_agrees hd v bytes h hs]; rfl

end Ssz.Proofs.Reference
