import SszProofs.Reference.DecodeHelpers

/-!
The v0.1.0 stream decoder and EthLib's slice decoder agree (`Eqn`) on the basic
types, byte vectors, byte lists, bit vectors and bit lists.
-/
namespace Ssz.Proofs.Reference.DecodeBasic

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers

/-! ## EthLib on one byte string -/

theorem uint_bytes (w : Nat) (b : ByteArray) :
    (deserialize (.uint w) b).toOption = if b.size = w then some (.uint (readUint b 0 w)) else none := by
  rw [deserialize]
  by_cases h : b.size = w <;> simp_except

theorem pow32 : (2 : Nat) ^ (8 * bytesPerOffset) = 4294967296 := rfl

theorem byteVector_bytes (n : Nat) (b : ByteArray) (small : b.size < 2 ^ 32) :
    (deserialize (.byteVector n) b).toOption = if b.size = n then some (.bytes b) else none := by
  rw [deserialize]
  have big : ¬4294967296 ≤ b.size := by omega
  simp only [ge_iff_le, pow32, if_neg big, bind, Except.bind, pure, Except.pure]
  by_cases h : b.size = n <;> simp_except

theorem byteList_bytes (l : Nat) (b : ByteArray) (small : b.size < 2 ^ 32) :
    (deserialize (.byteList l) b).toOption = if b.size ≤ l then some (.bytes b) else none := by
  rw [deserialize]
  have big : ¬4294967296 ≤ b.size := by omega
  simp only [ge_iff_le, pow32, if_neg big, bind, Except.bind, pure, Except.pure]
  by_cases h : b.size ≤ l
  · have : ¬b.size > l := by omega
    simp only [gt_iff_lt, if_neg this]; simp_except
  · have : b.size > l := by omega
    simp only [gt_iff_lt, if_pos this]; simp_except

theorem getD_last (b : ByteArray) (h : 0 < b.size) : b[b.size - 1]?.getD 0 = b[b.size - 1]! := by
  rw [getElem?_pos b (b.size - 1) (by omega), getElem!_pos b (b.size - 1) (by omega)]
  rfl

theorem bool_bytes (b : ByteArray) : (deserialize .bool b).toOption = (V010.boolBytes b).toOption := by
  rw [deserialize]
  unfold V010.boolBytes
  by_cases h : b.size = 1
  · have h0 : b[0]?.getD 0 = b[0]! := by
      rw [getElem?_pos b 0 (by omega), getElem!_pos b 0 (by omega)]; rfl
    rw [h0]
    by_cases z : b[0]! = 0
    · simp_except
    · by_cases o : b[0]! = 1
      · simp_except
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false, z, o]
        generalize b[0]! = byte at z o
        simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.toOption]
  · simp_except

/-- The bitlist count of a byte string whose last byte is not zero. -/
abbrev bitCount (b : ByteArray) : Nat := 8 * (b.size - 1) + highestBit b[b.size - 1]!

theorem unpackDelimited_toOption (l : Nat) (b : ByteArray) :
    (unpackDelimited (some l) b).toOption =
      if b.size ≠ 0 ∧ b[b.size - 1]! ≠ 0 ∧ bitCount b ≤ l then some (unpackBits b (bitCount b)) else none := by
  unfold unpackDelimited
  by_cases h0 : b.size = 0
  · have : (b.size == 0) = true := by simp [h0]
    simp only [this, if_true, ne_eq, h0, not_true_eq_false, false_and, if_false]
    rfl
  · have : (b.size == 0) = false := by simp [h0]
    simp only [this, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]
    rw [getD_last b (by omega)]
    by_cases hz : b[b.size - 1]! = 0
    · rw [if_neg (show ¬(b.size ≠ 0 ∧ b[b.size - 1]! ≠ 0 ∧ bitCount b ≤ l) from fun h => h.2.1 hz), hz]
      simp only [beq_self_eq_true, if_true]
      split <;> rfl
    · have hz' : (b[b.size - 1]! == 0) = false := by simp [hz]
      simp only [hz', Bool.false_eq_true, if_false]
      by_cases hl : bitCount b ≤ l
      · have hgt : ¬8 * (b.size - 1) + highestBit b[b.size - 1]! > l := by
          unfold bitCount at hl; omega
        simp only [hgt, if_false]
        rw [if_pos ⟨h0, hz, hl⟩]
        rfl
      · have hgt : 8 * (b.size - 1) + highestBit b[b.size - 1]! > l := by
          unfold bitCount at hl; omega
        simp only [hgt, if_true]
        rw [if_neg (fun h => hl h.2.2)]
        rfl

theorem bitListBytes_toOption (l : Nat) (b : ByteArray) :
    (V010.bitListBytes l b).toOption =
      if b.size ≠ 0 ∧ b[b.size - 1]! ≠ 0 ∧ bitCount b ≤ l then some (.bits (unpackBits b (bitCount b))) else none := by
  unfold V010.bitListBytes
  by_cases h0 : b.size = 0
  · rw [if_pos h0, if_neg (fun h => h.1 h0)]; rfl
  · rw [if_neg h0]
    by_cases hz : b[b.size - 1]! = 0
    · rw [if_neg (show ¬(b.size ≠ 0 ∧ b[b.size - 1]! ≠ 0 ∧ bitCount b ≤ l) from fun h => h.2.1 hz)]
      have hz' : b[b.size - 1]!.toNat = 0 := by rw [hz]; rfl
      split
      · rfl
      · first | rfl | (rw [if_pos hz']; rfl)
    · have hz' : ¬b[b.size - 1]!.toNat = 0 := by
        intro h; apply hz; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
      have hall : ¬(b.data.all fun x => x == 0) = true := by
        intro hall
        apply hz
        have hlt : b.size - 1 < b.data.size := by show b.size - 1 < b.size; omega
        have hlast := Array.all_eq_true.mp hall (b.size - 1) hlt
        rw [getElem!_pos b (b.size - 1) (by omega)]
        change b.data[b.size - 1] = 0
        simpa only [beq_iff_eq] using hlast
      rw [if_neg hall, if_neg hz']
      by_cases hl : bitCount b ≤ l
      · rw [if_neg (by unfold bitCount at hl; omega), if_pos ⟨h0, hz, hl⟩]; rfl
      · rw [if_pos (by unfold bitCount at hl; omega), if_neg (fun h => hl h.2.2)]; rfl

/-- EthLib's bitlist decode and v0.1.0's `decode_bytes` accept the same byte strings,
with the same bits. -/
theorem bitList_bytes (l : Nat) (b : ByteArray) :
    (deserialize (.bitList l) b).toOption = (V010.bitListBytes l b).toOption := by
  have hd' : deserialize (.bitList l) b = (unpackDelimited (some l) b).map .bits := by
    rw [deserialize]; cases unpackDelimited (some l) b <;> rfl
  rw [hd', bitListBytes_toOption]
  have hu := unpackDelimited_toOption l b
  cases hd : unpackDelimited (some l) b with
  | error e =>
    rw [hd] at hu
    simp only [Except.toOption] at hu
    split at hu
    · simp at hu
    · rename_i hc; rw [if_neg hc]; rfl
  | ok bits =>
    rw [hd] at hu
    simp only [Except.toOption] at hu
    split at hu
    · rename_i hc
      simp only [Option.some.injEq] at hu
      rw [if_pos hc, ← hu]; rfl
    · simp at hu

/-- EthLib's bitvector decode and v0.1.0's accept the same byte strings of the right
length, with the same bits. -/
theorem bitVector_bytes (n : Nat) (b : ByteArray) :
    (deserialize (.bitVector n) b).toOption =
      if b.size = (n + 7) / 8 then (V010.bitVectorBytes n b).toOption else none := by
  rw [deserialize]
  unfold V010.bitVectorBytes
  by_cases hsz : b.size = (n + 7) / 8
  · by_cases hm : n % 8 = 0
    · simp_except
    · have hpos : 0 < b.size := by omega
      rw [getD_last b hpos]
      by_cases hp : b[b.size - 1]! >>> UInt8.ofNat (n % 8) = 0 <;> simp_except
  · simp_except

/-! ## The stream methods -/

theorem uint_eqn (w : Nat) (data : ByteArray) (pos scope : Nat) : Eqn (.uint w) data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hs : scope = w
  · subst hs
    rw [if_neg (by omega)]
    by_cases hfit : pos + scope ≤ data.size
    · rw [read_some data pos scope hfit, if_pos hfit, uint_bytes, slice_size data pos scope hfit]
      simp [Except.toOption, V010.leNat, slice_size data pos scope hfit]
    · rw [read_none data pos scope hfit, if_neg hfit]; rfl
  · rw [if_pos hs]
    split
    · rename_i hfit
      rw [uint_bytes, slice_size data pos scope hfit, if_neg hs]; rfl
    · rfl

theorem byteVector_eqn (n : Nat) (data : ByteArray) (small : data.size < 2 ^ 32) (pos scope : Nat) :
    Eqn (.byteVector n) data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hs : scope = n
  · subst hs
    rw [if_neg (by omega)]
    by_cases hfit : pos + scope ≤ data.size
    · rw [read_some data pos scope hfit, if_pos hfit,
        byteVector_bytes _ _ (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit]
      simp [Except.toOption]
    · rw [read_none data pos scope hfit, if_neg hfit]; rfl
  · rw [if_pos hs]
    split
    · rename_i hfit
      rw [byteVector_bytes _ _ (by rw [slice_size data pos scope hfit]; omega),
        slice_size data pos scope hfit, if_neg hs]; rfl
    · rfl

theorem byteList_eqn (l : Nat) (data : ByteArray) (small : data.size < 2 ^ 32) (pos scope : Nat) :
    Eqn (.byteList l) data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hs : l < scope
  · rw [if_pos hs]
    split
    · rename_i hfit
      rw [byteList_bytes _ _ (by rw [slice_size data pos scope hfit]; omega),
        slice_size data pos scope hfit, if_neg (by omega)]; rfl
    · rfl
  · rw [if_neg hs]
    by_cases hfit : pos + scope ≤ data.size
    · rw [read_some data pos scope hfit, if_pos hfit,
        byteList_bytes _ _ (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit,
        if_pos (by omega)]
      simp [Except.toOption]
    · rw [read_none data pos scope hfit, if_neg hfit]; rfl

theorem map_toOption {α β ε : Type} (f : α → β) (r : Except ε α) :
    (r.map f).toOption = r.toOption.map f := by
  cases r <;> rfl

theorem bitVector_eqn (n : Nat) (data : ByteArray) (pos scope : Nat) : Eqn (.bitVector n) data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hs : scope = (n + 7) / 8
  · rw [if_neg (by omega)]
    by_cases hfit : pos + scope ≤ data.size
    · rw [read_some data pos scope hfit, if_pos hfit, bitVector_bytes, slice_size data pos scope hfit,
        if_pos hs]
      simp only
      rw [map_toOption]
    · rw [read_none data pos scope hfit, if_neg hfit]; rfl
  · rw [if_pos hs]
    split
    · rename_i hfit
      rw [bitVector_bytes, slice_size data pos scope hfit, if_neg hs]; rfl
    · rfl

theorem bitList_eqn (l : Nat) (data : ByteArray) (pos scope : Nat) : Eqn (.bitList l) data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hfit : pos + scope ≤ data.size
  · rw [read_some data pos scope hfit, if_pos hfit, bitList_bytes]
    simp only
    rw [map_toOption]
  · rw [read_none data pos scope hfit, if_neg hfit]; rfl

theorem bool_eqn (data : ByteArray) (pos scope : Nat) : Eqn .bool data pos scope := by
  unfold Eqn
  intro _
  rw [V010.deser]
  by_cases hs : scope = 1
  · subst hs
    rw [if_neg (by omega)]
    simp only
    rw [map_toOption]
    by_cases hfit : pos + 1 ≤ data.size
    · have hmin : min (pos + 1) data.size = pos + 1 := by omega
      rw [hmin, if_pos hfit]
      change (V010.boolBytes (slice data pos 1)).toOption.map _ = _
      rw [← bool_bytes]
      have hs1 : (data.extract pos (pos + 1)).size = 1 := slice_size data pos 1 hfit
      rw [hs1]
    · rw [if_neg hfit]
      have hsz : (data.extract pos (min (pos + 1) data.size)).size ≠ 1 := by
        rw [ByteArray.size_extract]; omega
      unfold V010.boolBytes
      rw [if_pos hsz]; rfl
  · rw [if_pos hs]
    split
    · rename_i hfit
      have hsz := slice_size data pos scope hfit
      rw [bool_bytes]
      unfold V010.boolBytes
      rw [hsz, if_pos hs]; rfl
    · rfl

end Ssz.Proofs.Reference.DecodeBasic
