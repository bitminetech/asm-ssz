import SszProofs.Reference.DecodeStruct
import SszProofs.Reference.DecodeProgressive
import SszReference.Reference.Decode
import SszReference.Reference.DecodeValue

/-!
The local v0.1.0 decode reference (`V010.decodeBytes`) and EthLib's unchanged
`deserialize` agree, for every type in the asm-ssz scope and every input
shorter than 2^32 bytes:

- (a) they accept exactly the same byte strings;
- (b) on acceptance they give the same value;
- (c) each v0.1.0 refusal is an EthLib refusal, and the reverse.

Refusal codes may differ. Where one is fixed, the exact mapping is proved for
the top-level fixed-size types: a wrong length is EthLib `scope` and v0.1.0
`TRUNCATED` (uint, boolean, bit vector) or `COUNT` (byte vector).
-/
namespace Ssz.Proofs.Reference.Decode

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeBasic Ssz.Proofs.Reference.DecodeVector Ssz.Proofs.Reference.DecodeList
  Ssz.Proofs.Reference.DecodeStruct Ssz.Proofs.Reference.DecodeProgressive

/-- The types asm-ssz decodes: the nine kinds and the three progressive ones (as their bounded
forms), with no empty vector. -/
inductive InScope : Desc → Prop
  | bool : InScope .bool
  | uint (w : Nat) : InScope (.uint w)
  | byteVector (n : Nat) : InScope (.byteVector n)
  | byteList (l : Nat) : InScope (.byteList l)
  | bitVector (n : Nat) : InScope (.bitVector n)
  | bitList (l : Nat) : InScope (.bitList l)
  | vector (e : Desc) (n : Nat) : n ≠ 0 → InScope e → InScope (.vector e n)
  | list (e : Desc) (l : Nat) : InScope e → InScope (.list e l)
  | container (names : List String) (fs : List Desc) : (∀ f ∈ fs, InScope f) → InScope (.container names fs)
  | progressiveBitList : InScope (.progressiveBitList none)
  | progressiveList (e : Desc) : InScope e → InScope (.progressiveList e none)
  | progressiveContainer (active : List Bool) (names : List String) (fs : List Desc) :
      (∀ f ∈ fs, InScope f) → InScope (.progressiveContainer active names fs)

/-- Every stream decode of a type in scope agrees with EthLib's slice decode. -/
theorem deser_eqn {d : Desc} (hd : InScope d) :
    ∀ (data : ByteArray), data.size < 2 ^ 32 → ∀ pos scope, Eqn d data pos scope := by
  induction hd with
  | bool => intro data _ pos scope; exact bool_eqn data pos scope
  | uint w => intro data _ pos scope; exact uint_eqn w data pos scope
  | byteVector n => intro data small pos scope; exact byteVector_eqn n data small pos scope
  | byteList l => intro data small pos scope; exact byteList_eqn l data small pos scope
  | bitVector n => intro data _ pos scope; exact bitVector_eqn n data pos scope
  | bitList l => intro data _ pos scope; exact bitList_eqn l data pos scope
  | vector e n hn _ ih =>
    intro data small pos scope
    cases hw : e.fixedSize with
    | some w => exact vector_fixed_eqn e n w hw data small (ih data small) hn pos scope
    | none => exact vector_var_eqn e n hw data small (ih data small) hn pos scope
  | list e l _ ih =>
    intro data small pos scope
    cases hw : e.fixedSize with
    | some w => exact list_fixed_eqn e l w hw data small (ih data small) pos scope
    | none => exact list_var_eqn e l hw data small (ih data small) pos scope
  | container names fs _ ih =>
    intro data small pos scope
    exact container_eqn names fs data small (fun f hf => ih f hf data small) pos scope
  | progressiveBitList =>
    intro data small pos scope
    exact eqn_alias data small pos scope (deser_progressiveBitList _ data pos scope)
      (fun b hb => deserialize_progressiveBitList b hb) (bitList_eqn _ data pos scope)
  | progressiveList e _ ih =>
    intro data small pos scope
    refine eqn_alias data small pos scope (deser_progressiveList e _ data pos scope)
      (fun b hb => deserialize_progressiveList e b hb) ?_
    cases hw : e.fixedSize with
    | some w => exact list_fixed_eqn e _ w hw data small (ih data small) pos scope
    | none => exact list_var_eqn e _ hw data small (ih data small) pos scope
  | progressiveContainer act names fs _ ih =>
    intro data small pos scope
    exact eqn_alias data small pos scope (deser_progressiveContainer act names fs data pos scope)
      (fun b _ => deserialize_progressiveContainer act names fs b)
      (container_eqn names fs data small (fun f hf => ih f hf data small) pos scope)

theorem slice_whole (data : ByteArray) : slice data 0 data.size = data := by
  unfold slice
  rw [Nat.zero_add, ByteArray.extract_zero_size]

/-- (a) and (b): v0.1.0 `decode_bytes` and EthLib's `deserialize` accept the same
inputs and give the same values. -/
theorem decodeBytes_agrees {d : Desc} (hd : InScope d) (data : ByteArray) (small : data.size < 2 ^ 32) :
    (V010.decodeBytes d data).toOption = (deserialize d data).toOption := by
  cases hd with
  | bool => unfold V010.decodeBytes; dsimp only; exact (bool_bytes data).symm
  | uint w =>
    unfold V010.decodeBytes
    dsimp only
    rw [uint_bytes]
    by_cases h : data.size = w
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true, V010.leNat]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]; rfl
  | byteVector n =>
    unfold V010.decodeBytes
    dsimp only
    rw [byteVector_bytes n data small]
    by_cases h : data.size = n
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]; rfl
  | byteList l =>
    unfold V010.decodeBytes
    dsimp only
    rw [byteList_bytes l data small]
    by_cases h : data.size ≤ l
    · rw [if_neg (by omega), if_pos h]; rfl
    · rw [if_pos (by omega), if_neg h]; rfl
  | bitVector n =>
    unfold V010.decodeBytes
    dsimp only
    rw [bitVector_bytes]
    by_cases h : data.size = (n + 7) / 8
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]; rfl
  | bitList l => unfold V010.decodeBytes; dsimp only; exact (bitList_bytes l data).symm
  | vector e n hn he =>
    have heq := deser_eqn (InScope.vector e n hn he) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.vector e n) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.vector e n) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.vector e n) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]
  | list e l he =>
    have heq := deser_eqn (InScope.list e l he) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.list e l) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.list e l) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.list e l) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]
  | container names fs hfs =>
    have heq := deser_eqn (InScope.container names fs hfs) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.container names fs) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.container names fs) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.container names fs) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]
  | progressiveBitList =>
    have heq := deser_eqn (InScope.progressiveBitList) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.progressiveBitList none) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.progressiveBitList none) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.progressiveBitList none) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]
  | progressiveList e he =>
    have heq := deser_eqn (InScope.progressiveList e he) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.progressiveList e none) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.progressiveList e none) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.progressiveList e none) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]
  | progressiveContainer act names fs hfs =>
    have heq := deser_eqn (InScope.progressiveContainer act names fs hfs) data small 0 data.size (Nat.zero_le _)
    rw [if_pos (by omega), Nat.zero_add, slice_whole] at heq
    unfold V010.decodeBytes
    dsimp only
    cases hv : V010.deser (.progressiveContainer act names fs) data 0 data.size with
    | error f =>
      rw [hv] at heq
      cases hx : deserialize (.progressiveContainer act names fs) data with
      | error _ => rfl
      | ok v => rw [hx] at heq; simp [Except.toOption] at heq
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hv] at heq
      cases hx : deserialize (.progressiveContainer act names fs) data with
      | error _ => rw [hx] at heq; simp [Except.toOption] at heq
      | ok w =>
        rw [hx] at heq
        simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [Except.toOption]

/-- (a): the same inputs are accepted. -/
theorem accepts_iff {d : Desc} (hd : InScope d) (data : ByteArray) (small : data.size < 2 ^ 32) :
    (∃ v, V010.decodeBytes d data = .ok v) ↔ ∃ v, deserialize d data = .ok v := by
  have h := decodeBytes_agrees hd data small
  constructor
  · rintro ⟨v, hv⟩
    rw [hv] at h
    cases hx : deserialize d data with
    | error _ => rw [hx] at h; simp [Except.toOption] at h
    | ok w => exact ⟨w, rfl⟩
  · rintro ⟨v, hv⟩
    rw [hv] at h
    cases hx : V010.decodeBytes d data with
    | error _ => rw [hx] at h; simp [Except.toOption] at h
    | ok w => exact ⟨w, rfl⟩

/-- (b): on acceptance the values are the same. -/
theorem same_value {d : Desc} (hd : InScope d) (data : ByteArray) (small : data.size < 2 ^ 32)
    (v w : Value) (hv : V010.decodeBytes d data = .ok v) (hw : deserialize d data = .ok w) : v = w := by
  have h := decodeBytes_agrees hd data small
  rw [hv, hw] at h
  simpa [Except.toOption] using h

/-- (c): every v0.1.0 refusal is an EthLib refusal, and every EthLib refusal a v0.1.0 one. -/
theorem refuses_iff {d : Desc} (hd : InScope d) (data : ByteArray) (small : data.size < 2 ^ 32) :
    (∃ f, V010.decodeBytes d data = .error f) ↔ ∃ e, deserialize d data = .error e := by
  have h := decodeBytes_agrees hd data small
  constructor
  · rintro ⟨f, hf⟩
    rw [hf] at h
    cases hx : deserialize d data with
    | error e => exact ⟨e, rfl⟩
    | ok _ => rw [hx] at h; simp [Except.toOption] at h
  · rintro ⟨e, he⟩
    rw [he] at h
    cases hx : V010.decodeBytes d data with
    | error f => exact ⟨f, rfl⟩
    | ok _ => rw [hx] at h; simp [Except.toOption] at h

/-! ## The exact code mapping for top-level fixed-size types of the wrong length -/

theorem code_uint (w : Nat) (data : ByteArray) (h : data.size ≠ w) :
    V010.decodeBytes (.uint w) data = .error Status.TRUNCATED ∧
      deserialize (.uint w) data = .error (.scope w data.size) := by
  refine ⟨by simp [V010.decodeBytes, h], ?_⟩
  rw [EthLib.Serialization.Ssz.deserialize]
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem code_bool (data : ByteArray) (h : data.size ≠ 1) :
    V010.decodeBytes .bool data = .error Status.TRUNCATED ∧
      deserialize .bool data = .error (.scope 1 data.size) := by
  refine ⟨by simp [V010.decodeBytes, V010.boolBytes, h], ?_⟩
  rw [EthLib.Serialization.Ssz.deserialize]
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem code_byteVector (n : Nat) (data : ByteArray) (small : data.size < 2 ^ 32) (h : data.size ≠ n) :
    V010.decodeBytes (.byteVector n) data = .error Status.COUNT ∧
      deserialize (.byteVector n) data = .error (.scope n data.size) := by
  refine ⟨by simp [V010.decodeBytes, h], ?_⟩
  rw [EthLib.Serialization.Ssz.deserialize]
  have big : ¬4294967296 ≤ data.size := by omega
  simp only [ge_iff_le, pow32, if_neg big, bind, Except.bind, pure, Except.pure]
  simp [h, throw, throwThe, MonadExceptOf.throw]

theorem code_bitVector (n : Nat) (data : ByteArray) (h : data.size ≠ (n + 7) / 8) :
    V010.decodeBytes (.bitVector n) data = .error Status.TRUNCATED ∧
      deserialize (.bitVector n) data = .error (.scope ((n + 7) / 8) data.size) := by
  refine ⟨by simp [V010.decodeBytes, h], ?_⟩
  rw [EthLib.Serialization.Ssz.deserialize]
  simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end Ssz.Proofs.Reference.Decode

namespace Ssz.Proofs.Reference.Decode

open EthLib.Serialization.Ssz Ssz.Reference

/-- The composite types, which `decode_bytes` decodes with the stream method. -/
def Composite : Desc → Prop
  | .vector _ _ | .list _ _ | .container _ _ => True
  | _ => False

/-- `ssz_deserialize` composes from `ssz_decode_value` along the allowed call: for a
composite type, v0.1.0 `decode_bytes` is the stream method over the whole input
(the L0 reference `decodeValue` at the caller's value, scope the input length),
then the `TRAILING_BYTES` check. -/
theorem decodeBytes_composite (d : Desc) (hd : Composite d) (data : ByteArray) :
    V010.decodeBytes d data =
      match V010.deser d data 0 data.size with
      | .error f => .error f
      | .ok (v, p) => if p ≠ data.size then .error Status.TRAILING_BYTES else .ok v := by
  cases d <;> first | rfl | (simp [Composite] at hd)

/-- The L0 decode reference accepts with the value of the stream method on the bytes
from `cursor.pos` to `ctx.end`. -/
theorem decodeValue_stream (D : Ssz.Layout.Descriptor) (m : Crypto.Baseline.Memory) (i : Nat)
    (s : Ssz.Layout.SlotRef) (scope pos next e : Nat) (r : Decoded)
    (h : decodeValue D m i s scope pos next e = .ok r) :
    ∃ d used, D.descOf i = some d ∧
      V010.deser d (Ssz.Layout.bytesAt m pos (e - pos)) 0 scope = .ok (r.value, used) ∧ r.pos = pos + used :=
  decodeValue_value D m i s scope pos next e r h

end Ssz.Proofs.Reference.Decode
