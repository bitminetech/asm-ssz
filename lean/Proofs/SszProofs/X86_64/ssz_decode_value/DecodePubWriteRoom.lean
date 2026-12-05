import SszProofs.X86_64.ssz_decode_value.DecodePubCall

/-! Recursive writer calls may use the common part of their ghost room. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def roomArg (a : Args) (room : Nat) : Args := {a with room := room}

private theorem ref_room (m : Bytes) (a : Args) (room : Nat) : reference m (roomArg a room) = reference m a := by
  unfold reference
  rfl

private theorem ref_next_ignored (d : Descriptor) (m : Bytes) (i : Nat) (s : SlotRef)
    (notPlaced : s.form ≠ formPlace) (sc p l r e : Nat) :
    decodeValue d m i s sc p l e = decodeValue d m i s sc p r e := by
  unfold decodeValue
  split
  · split
    · rfl
    · rw [if_neg notPlaced, if_neg notPlaced]
  · rfl

theorem reference_same {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (A : InputsAgree m₁ m₂ a) :
    reference m₂ a = reference m₁ a := by
  have desc := descSame_of_agree he.1.1 A.descriptor
  unfold reference
  rw [A.nodeIndex he, A.slot, A.scope, A.cursorPos, A.endAddr]
  by_cases place : (slotRef m₁ a).form = formPlace
  · rw [A.cursorNext place]
    exact decodeValue_frame desc (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a) (pos m₁ a) (next m₁ a) (endAddr m₁ a) A.payload
  · rw [ref_next_ignored _ _ _ _ place _ _ (next m₂ a) (next m₁ a) _]
    exact decodeValue_frame desc (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a) (pos m₁ a) (next m₁ a) (endAddr m₁ a) A.payload

private theorem region_smaller {m : Bytes} {a : Args} {room : Nat} (le : room ≤ a.room) {p : Address}
    (hp : valueRegion m (roomArg a room) p) : valueRegion m a p := by
  unfold valueRegion at hp ⊢
  change (if (slotRef m a).form = formPlace then
    Within (slotRef m a).p (inPlace m a) p ∨ Within (next m a) room p else Within (slotRef m a).p room p) at hp
  by_cases placed : (slotRef m a).form = formPlace
  · rw [if_pos placed] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1, by have := hp.2; omega⟩
  · rw [if_neg placed] at hp ⊢
    exact ⟨hp.1, by have := hp.2; omega⟩

private theorem entry_shrink {m : Bytes} {a : Args} (he : entry m a) {room : Nat} (le : room ≤ a.room)
    (dest : ∀ r, reference m a = .ok r → ∀ w ∈ r.writes, ∀ k, k < w.2.size → valueRegion m (roomArg a room) (addr (w.1 + k)))
    (outBound : ∀ r, reference m a = .ok r → r.next ≤
      (if (slotRef m a).form = formPlace then next m a else (slotRef m a).p) + room) : entry m (roomArg a room) := by
  obtain ⟨ctx, node, sAlign, sFit, cAlign, cFit, posEnd, encFit, form, shared, cs, ce, part, region, well, eFit,
    accepted, measured, levels, aligned, base, descFit⟩ := he
  have wr : ∀ w, writes m (roomArg a room) = w ↔ writes m a = w := fun _ => Iff.rfl
  have smallRegion : WriteRegion m (roomArg a room) := by
    rw [writeRegion_iff]
    intro mode
    obtain ⟨fit, apart, _⟩ := (writeRegion_iff m a).mp region ((wr true).mp mode)
    refine ⟨?_, (fun p hp => apart p (region_smaller le hp)), ?_⟩
    · change (if (slotRef m a).form = formPlace then Fits (slotRef m a).p (inPlace m a) ∧ Fits (next m a) room
        else Fits (slotRef m a).p room)
      by_cases placed : (slotRef m a).form = formPlace
      · rw [if_pos placed] at fit ⊢
        exact ⟨fit.1, by have old := fit.2; unfold Fits at old ⊢; omega⟩
      · rw [if_neg placed] at fit ⊢
        unfold Fits at fit ⊢
        omega
    · intro r result w hw k hk
      rw [ref_room] at result
      exact dest r result w hw k hk
  have smallAccept : WriteOk m (roomArg a room) := by
    rw [writeOk_iff]
    intro mode
    obtain ⟨r, res, fit, _⟩ := (writeOk_iff m a).mp accepted ((wr true).mp mode)
    refine ⟨r, (ref_room m a room).trans res, fit, ?_⟩
    have bound := outBound r res
    change (if (slotRef m a).form = formPlace then r.next ≤ next m a + room else r.next ≤ (slotRef m a).p + room)
    by_cases placed : (slotRef m a).form = formPlace
    · simpa only [if_pos placed] using bound
    · simpa only [if_neg placed] using bound
  exact ⟨ctx, node, sAlign, sFit, cAlign, cFit, posEnd, encFit, form, shared, cs, ce, part,
    smallRegion, well, eFit, smallAccept, (measureOk_iff _ _).mpr ((measureOk_iff m a).mp measured),
    levels, (writeAligned_iff _ _).mpr ((writeAligned_iff m a).mp aligned), base, descFit⟩

theorem entry_min_left {m₁ m₂ : Bytes} {a : Args} {r₁ r₂ : Nat}
    (h₁ : entry m₁ (roomArg a r₁)) (h₂ : entry m₂ (roomArg a r₂))
    (w₁ : writes m₁ a = true) (w₂ : writes m₂ a = true) (A : InputsAgree m₁ m₂ a) :
    entry m₁ (roomArg a (min r₁ r₂)) := by
  have B : InputsAgree m₁ m₂ (roomArg a r₁) :=
    ⟨A.descriptor, A.context, A.slotBytes, A.cursorPos, A.cursorNext, A.payload⟩
  have ref : reference m₂ a = reference m₁ a := by
    simpa only [ref_room] using reference_same h₁ B
  have slot := A.slot
  have place := A.cursorNext
  have nr : nodeOf m₂ a = nodeOf m₁ a := B.nodeOf h₁
  have inPlaceEq : inPlace m₂ a = inPlace m₁ a := by
    unfold inPlace
    unfold nodeOf at nr
    rw [nr]
  obtain ⟨_, _, stores₁⟩ := (writeRegion_iff m₁ (roomArg a r₁)).mp (Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry _ _ h₁) w₁
  obtain ⟨_, _, stores₂⟩ := (writeRegion_iff m₂ (roomArg a r₂)).mp (Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry _ _ h₂) w₂
  obtain ⟨R₁, e₁, _, end₁⟩ := (writeOk_iff m₁ (roomArg a r₁)).mp (Ssz.Proofs.Reference.DecodeEntry3.writeOk_of_entry _ _ h₁) w₁
  obtain ⟨R₂, e₂, _, end₂⟩ := (writeOk_iff m₂ (roomArg a r₂)).mp (Ssz.Proofs.Reference.DecodeEntry3.writeOk_of_entry _ _ h₂) w₂
  rw [ref_room] at e₁ e₂
  rw [ref, e₁] at e₂
  cases e₂
  apply entry_shrink h₁ (Nat.min_le_left _ _)
  · intro r rb x hx k hk
    rw [ref_room] at rb
    have P := stores₁ r ((ref_room m₁ a r₁).trans rb) x hx k hk
    have Q := stores₂ r ((ref_room m₂ a r₂).trans (ref.trans rb)) x hx k hk
    change valueRegion m₁ (roomArg a (min r₁ r₂)) (addr (x.1 + k))
    unfold valueRegion at P Q ⊢
    change (if (slotRef m₁ a).form = formPlace then Within (slotRef m₁ a).p (inPlace m₁ a) _ ∨
      Within (next m₁ a) r₁ _ else Within (slotRef m₁ a).p r₁ _) at P
    change (if (slotRef m₂ a).form = formPlace then Within (slotRef m₂ a).p (inPlace m₂ a) _ ∨
      Within (next m₂ a) r₂ _ else Within (slotRef m₂ a).p r₂ _) at Q
    change (if (slotRef m₁ a).form = formPlace then Within (slotRef m₁ a).p (inPlace m₁ a) _ ∨
      Within (next m₁ a) (min r₁ r₂) _ else Within (slotRef m₁ a).p (min r₁ r₂) _)
    rw [slot, inPlaceEq] at Q
    by_cases hp : (slotRef m₁ a).form = formPlace
    · rw [if_pos hp] at P ⊢
      rw [if_pos hp, place hp] at Q
      rcases P with P | P
      · exact Or.inl P
      · rcases Q with Q | Q
        · exact Or.inl Q
        · exact Or.inr ⟨P.1, by have := P.2; have := Q.2; omega⟩
    · rw [if_neg hp] at P Q ⊢
      exact ⟨P.1, by have := P.2; have := Q.2; omega⟩
  · intro r res
    rw [ref_room, e₁] at res
    cases res
    change (if (slotRef m₁ a).form = formPlace then R₁.next ≤ next m₁ a + r₁
      else R₁.next ≤ (slotRef m₁ a).p + r₁) at end₁
    change (if (slotRef m₂ a).form = formPlace then R₁.next ≤ next m₂ a + r₂
      else R₁.next ≤ (slotRef m₂ a).p + r₂) at end₂
    rw [slot] at end₂
    change R₁.next ≤ (if (slotRef m₁ a).form = formPlace then next m₁ a else (slotRef m₁ a).p) + min r₁ r₂
    by_cases hp : (slotRef m₁ a).form = formPlace
    · rw [if_pos hp] at end₁ ⊢
      rw [if_pos hp, place hp] at end₂
      omega
    · rw [if_neg hp] at end₁ end₂ ⊢
      omega

theorem admissible_shrink {e : Env} {m : Bytes} {a : Args} {room : Nat} (le : room ≤ a.room)
    (h : machineW.admissible e m a) : machineW.admissible e m (roomArg a room) := by
  refine ⟨admissible_sub ?_ ?_ h.1, h.2⟩
  · intro p hp
    rcases hp with read | ⟨wr, rg⟩
    · exact Or.inl (Or.inl read)
    · exact Or.inl (Or.inr ⟨wr, (inRegion_iff _ _ _).mpr (region_smaller le ((inRegion_iff _ _ _).mp rg))⟩)
  · intro p hp
    have walkSame : walk m (roomArg a room) = walk m a := by rw [walk_eq, walk_eq]; rfl
    unfold writableW at hp ⊢
    rw [walkSame] at hp
    exact hp

end Ssz.X86_64.ssz_decode_value.DecodePub
