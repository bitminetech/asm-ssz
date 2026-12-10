import SszProofs.Reference.DecodeHelpers
import SszProofs.Reference.DecodeBasic

/-!
The progressive types decode as their bounded forms: EthLib's `deserialize` (for an input under
2^32 bytes) and the local `V010.deser` both read `ProgressiveList`, `ProgressiveBitList` and
`ProgressiveContainer` exactly as `List` with limit 2^64 - 1, `BitList` with limit 2^64 - 8 and
`Container`.
-/
namespace Ssz.Proofs.Reference.DecodeProgressive

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers

theorem highestBit_le (x : UInt8) : highestBit x ≤ 7 := by
  unfold highestBit
  repeat' split
  all_goals omega

theorem unpackDelimited_none (b : ByteArray) (small : b.size < 2 ^ 32) :
    unpackDelimited none b = unpackDelimited (some (2 ^ 64 - 8)) b := by
  unfold unpackDelimited
  have h : ¬ (8 * (b.size - 1) + highestBit (b[b.size - 1]?.getD 0) > 2 ^ 64 - 8) := by
    have := highestBit_le (b[b.size - 1]?.getD 0)
    omega
  simp [h]

theorem listSlices_none (e : Desc) (b : ByteArray) (small : b.size < 2 ^ 32) :
    listSlices e none b = listSlices e (some (2 ^ 64 - 1)) b := by
  unfold listSlices
  have h1 : ∀ w, ¬ (b.size / w > 2 ^ 64 - 1) := by
    intro w; have := Nat.div_le_self b.size w; omega
  have h2 : ∀ f, f ≤ b.size → ¬ (f / bytesPerOffset > 2 ^ 64 - 1) := by
    intro f hf; have := Nat.div_le_self f bytesPerOffset; omega
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first | rfl | (exfalso; first | exact h1 _ ‹_› | exact h2 (readUint b 0 bytesPerOffset) (by omega) ‹_›)

theorem deserialize_progressiveBitList (b : ByteArray) (small : b.size < 2 ^ 32) :
    deserialize (.progressiveBitList none) b = deserialize (.bitList (2 ^ 64 - 8)) b := by
  rw [deserialize, deserialize, unpackDelimited_none b small]

theorem deserialize_progressiveList (e : Desc) (b : ByteArray) (small : b.size < 2 ^ 32) :
    deserialize (.progressiveList e none) b = deserialize (.list e (2 ^ 64 - 1)) b := by
  rw [deserialize, deserialize, listSlices_none e b small]

theorem deserialize_progressiveContainer (a : List Bool) (names : List String) (fs : List Desc) (b : ByteArray) :
    deserialize (.progressiveContainer a names fs) b = deserialize (.container names fs) b := by
  rw [deserialize, deserialize]

theorem deser_progressiveBitList (l : Option Nat) (data : ByteArray) (pos scope : Nat) :
    V010.deser (.progressiveBitList l) data pos scope = V010.deser (.bitList (2 ^ 64 - 8)) data pos scope := by
  rw [V010.deser, V010.deser]

theorem deser_progressiveList (e : Desc) (l : Option Nat) (data : ByteArray) (pos scope : Nat) :
    V010.deser (.progressiveList e l) data pos scope = V010.deser (.list e (2 ^ 64 - 1)) data pos scope := by
  rw [V010.deser, V010.deser]

theorem deser_progressiveContainer (a : List Bool) (names : List String) (fs : List Desc) (data : ByteArray)
    (pos scope : Nat) :
    V010.deser (.progressiveContainer a names fs) data pos scope = V010.deser (.container names fs) data pos scope := by
  rw [V010.deser, V010.deser]

/-- Transfer `Eqn` from a bounded form to its progressive twin. -/
theorem eqn_alias {d d' : Desc} (data : ByteArray) (small : data.size < 2 ^ 32) (pos scope : Nat)
    (hdeser : V010.deser d data pos scope = V010.deser d' data pos scope)
    (hser : ∀ b : ByteArray, b.size < 2 ^ 32 → deserialize d b = deserialize d' b)
    (h : Eqn d' data pos scope) : Eqn d data pos scope := by
  unfold Eqn at h ⊢
  intro hp
  rw [hdeser, h hp]
  by_cases hf : pos + scope ≤ data.size
  · simp only [hf, if_true]
    rw [hser _ (by rw [slice_size data pos scope hf]; omega)]
  · simp only [hf, if_false]

theorem deser_bIte (s : Prop) [Decidable s] (N : Nat) (h : s → N = 2 ^ 64 - 8) (data : ByteArray) (pos scope : Nat) :
    V010.deser (if s then Desc.progressiveBitList none else Desc.bitList N) data pos scope =
      V010.deser (Desc.bitList N) data pos scope := by
  split
  · rename_i hs; rw [deser_progressiveBitList, h hs]
  · rfl

theorem deser_lIte (s : Prop) [Decidable s] (e : Desc) (N : Nat) (h : s → N = 2 ^ 64 - 1) (data : ByteArray)
    (pos scope : Nat) :
    V010.deser (if s then Desc.progressiveList e none else Desc.list e N) data pos scope =
      V010.deser (Desc.list e N) data pos scope := by
  split
  · rename_i hs; rw [deser_progressiveList, h hs]
  · rfl

theorem deser_cIte (s : Prop) [Decidable s] (a : List Bool) (names : List String) (fs : List Desc)
    (data : ByteArray) (pos scope : Nat) :
    V010.deser (if s then Desc.progressiveContainer a names fs else Desc.container names fs) data pos scope =
      V010.deser (Desc.container names fs) data pos scope := by
  split
  · rw [deser_progressiveContainer]
  · rfl

end Ssz.Proofs.Reference.DecodeProgressive
