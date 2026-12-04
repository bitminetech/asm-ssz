import SszProofs.X86_64.ssz_decode_value.Spec

/-! `HoldsStores` along a run: what each own store and each child call keeps.

- `lastStore_append`: the later stores win.
- `holds_append`: memory that holds `ws` and then changes only bytes of the stores `vs`
  (all below 2^64), and holds `vs`, holds `ws ++ vs`. This composes a child call (it
  changes only bytes of its own stores, `writableW`) and an own store. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.L0
open Ssz.Proofs.Reference.DecodeWalk

theorem lastStore_append (ws : List (Nat × ByteArray)) : ∀ (vs : List (Nat × ByteArray)) (p : Nat),
    lastStore (ws ++ vs) p = match lastStore vs p with
      | some x => some x
      | none => lastStore ws p := by
  induction ws with
  | nil => intro vs p; simp only [List.nil_append, lastStore]; cases lastStore vs p <;> rfl
  | cons w ws ih =>
    intro vs p
    obtain ⟨a, b⟩ := w
    simp only [List.cons_append, lastStore]
    rw [ih vs p]
    cases lastStore vs p <;> rfl

/-- No store of `vs` covers `p`. -/
theorem lastStore_none : ∀ (vs : List (Nat × ByteArray)) (p : Nat),
    (∀ w ∈ vs, ¬(w.1 ≤ p ∧ p < w.1 + w.2.size)) → lastStore vs p = none
  | [], _, _ => rfl
  | (a, b) :: rest, p, h => by
    simp only [lastStore]
    rw [lastStore_none rest p (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have := h (a, b) List.mem_cons_self
    simp only at this
    rw [if_neg this]

theorem lastStore_some : ∀ (ws : List (Nat × ByteArray)) (p : Nat) (x : UInt8),
    lastStore ws p = some x → ∃ w ∈ ws, w.1 ≤ p ∧ p < w.1 + w.2.size
  | [], _, _, h => by simp [lastStore] at h
  | (a, b) :: rest, p, x, h => by
    simp only [lastStore] at h
    cases hr : lastStore rest p with
    | some y =>
      obtain ⟨w, hw, c⟩ := lastStore_some rest p y hr
      exact ⟨w, List.mem_cons_of_mem _ hw, c⟩
    | none =>
      rw [hr] at h
      simp only at h
      by_cases c : a ≤ p ∧ p < a + b.size
      · exact ⟨(a, b), List.mem_cons_self, c⟩
      · rw [if_neg c] at h; cases h

theorem lastStore_cover : ∀ (ws : List (Nat × ByteArray)) (p : Nat),
    (∃ w ∈ ws, w.1 ≤ p ∧ p < w.1 + w.2.size) → lastStore ws p ≠ none
  | [], _, ⟨_, h, _⟩ => by cases h
  | (a, b) :: rest, p, ⟨w, hw, c⟩ => by
    simp only [lastStore]
    cases hr : lastStore rest p with
    | some y => simp
    | none =>
      simp only
      rcases List.mem_cons.mp hw with rfl | hm
      · rw [if_pos c]; simp
      · exact absurd hr (lastStore_cover rest p ⟨w, hm, c⟩)

/-- Every byte of every store lies below 2^64. -/
def StoresFit (ws : List (Nat × ByteArray)) : Prop := ∀ w ∈ ws, w.1 + w.2.size ≤ 2 ^ 64

theorem holds_append {M M' : Bytes} {ws vs : List (Nat × ByteArray)} (hw : HoldsStores M ws)
    (fitW : StoresFit ws) (same : ∀ p : Address, ¬InStores vs p → M' p = M p) (hv : HoldsStores M' vs) :
    HoldsStores M' (ws ++ vs) := by
  intro p x hp
  rw [lastStore_append] at hp
  cases hl : lastStore vs p with
  | some y => rw [hl] at hp; exact hv p x (by rw [hl]; exact hp)
  | none =>
    rw [hl] at hp
    have hx := hw p x hp
    obtain ⟨u, hu, u1, u2⟩ := lastStore_some ws p x hp
    have plt : p < 2 ^ 64 := by have := fitW u hu; omega
    unfold byteAt at hx ⊢
    rw [same (addr p) ?_]
    · exact hx
    · rintro ⟨w, hwm, h1, h2⟩
      unfold addr at h1 h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt plt] at h1 h2
      exact lastStore_cover vs p ⟨w, hwm, h1, h2⟩ hl

end Ssz.X86_64.ssz_decode_value
