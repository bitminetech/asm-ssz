import SszProofs.RISCV64.ssz_active_fields_word.Loop
import SszReference.Progressive.ActiveFields
import SszReference.Layout.Memory

/-! The word of the loop is the reference word: byte `k` of `activeWordOf ps` is `acc ps k` when
every position is below 256, and `rootAt` of a memory whose `out` bytes are `acc ps` is
`activeWordOf ps`. Only the definitions `setActiveBit`, `activeWordOf`, `bytesAt` are used. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Ssz.Reference
open Ssz.Layout

local notation "ofN" => BitVec.ofNat 64

theorem rev_ind {α : Type} {P : List α → Prop} (h0 : P []) (hs : ∀ l a, P l → P (l ++ [a])) :
    ∀ n l, l.length = n → P l
  | 0, l, h => by cases l with
    | nil => exact h0
    | cons _ _ => simp at h
  | n + 1, l, h => by
    rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
    · simp at h
    · have := hs L b (rev_ind h0 hs n L (by simpa using h))
      simpa [List.concat_eq_append] using this

theorem bit_shl_toBitVec (j : Nat) (hj : j < 8) :
    ((1 : UInt8) <<< UInt8.ofNat j).toBitVec = (1 : BitVec 8) <<< j := by
  have h : ∀ j, j < 8 → ((1 : UInt8) <<< UInt8.ofNat j).toBitVec = (1 : BitVec 8) <<< j := by decide
  exact h j hj

theorem activeWord_get : ∀ (ps : List Nat), (∀ p ∈ ps, p < 256) →
    (activeWordOf ps).size = 32 ∧ ∀ k, k < 32 → ((activeWordOf ps).get! k).toBitVec = acc ps k := by
  intro ps
  refine rev_ind (P := fun ps => (∀ p ∈ ps, p < 256) → (activeWordOf ps).size = 32 ∧
    ∀ k, k < 32 → ((activeWordOf ps).get! k).toBitVec = acc ps k) ?_ ?_ _ ps rfl
  · intro _
    refine ⟨by simp [activeWordOf, zeroNode, ByteArray.size], fun k hk => ?_⟩
    simp [activeWordOf, zeroNode, acc, ByteArray.get!, hk]
  · intro ps p ih h
    have ih' := ih (fun q hq => h q (by simp [hq]))
    have hp : p < 256 := h p (by simp)
    have e : activeWordOf (ps ++ [p]) = setActiveBit (activeWordOf ps) p := by
      unfold activeWordOf; rw [List.foldl_append]; rfl
    rw [e]
    refine ⟨by rw [setActiveBit_size, ih'.1], fun k hk => ?_⟩
    unfold setActiveBit
    rw [set_get _ _ _ _ (by rw [ih'.1]; omega), acc_snoc]
    by_cases hpk : p / 8 = k
    · rw [if_pos hpk, if_pos hpk, UInt8.toBitVec_or, bit_shl_toBitVec _ (Nat.mod_lt _ (by decide))]
      subst hpk
      rw [ih'.2 _ hk]
    · rw [if_neg hpk, if_neg hpk]
      exact ih'.2 k hk

theorem bytes_ext (x y : ByteArray) (h : x.size = y.size) (hg : ∀ k, k < x.size → x.get! k = y.get! k) : x = y := by
  cases x with
  | mk xs =>
    cases y with
    | mk ys =>
      have h' : xs.size = ys.size := h
      congr 1
      apply Array.ext h'
      intro i h1 h2
      have := hg i h1
      simp [ByteArray.get!, h1, h2] at this
      exact this

/-- `rootAt` of a memory whose `out` bytes are the word of the positions is the reference word. -/
theorem rootAt_eq {mem : Crypto.RISCV64.Memory} {out : Nat} {ps : List Nat} (hps : ∀ p ∈ ps, p < 256)
    (h : ∀ k, k < 32 → mem.read8 (ofN (out + k)) = acc ps k) :
    rootAt (fun p => mem.read8 p) out = activeWordOf ps := by
  obtain ⟨hs, hg⟩ := activeWord_get ps hps
  apply bytes_ext
  · unfold rootAt; rw [bytesAt_size, hs]
  · intro k hk
    have hk' : k < 32 := by unfold rootAt at hk; rwa [bytesAt_size] at hk
    have e1 : (rootAt (fun p => mem.read8 p) out).get! k = ⟨mem.read8 (ofN (out + k))⟩ := by
      unfold rootAt bytesAt byteAt addr
      simp [ByteArray.get!, hk']
    rw [e1]
    apply UInt8.toBitVec_inj.1
    rw [hg k hk']
    exact h k hk'

end Ssz.RISCV64.ssz_active_fields_word
