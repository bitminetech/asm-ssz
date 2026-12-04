import SszProofs.Reference.DecodeStoresBytes

/-!
Stores of label 30 for a `BitList`: the `PartRef`, the first `ceil(bits / 8)` bytes, and
when the delimiter is not bit 0 of the last byte, that byte again with the delimiter
cleared. They realize the part image `packBits bits ceil(bits / 8)` of v0.1.0's bits.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-! ## The delimiter byte -/

theorem keep_table : ∀ n, n < 256 → ∀ d, d < 8 → 2 ^ d ≤ n → n < 2 ^ (d + 1) →
    MerkleBits.keepAll (UInt8.ofNat n) d = UInt8.ofNat n &&& ~~~((1 : UInt8) <<< UInt8.ofNat d) := by
  decide +kernel

/-- Keeping the bits below the highest set bit clears that bit. -/
theorem keep_clear (x : UInt8) (hx : x.toNat ≠ 0) :
    MerkleBits.keepAll x (Nat.log2 x.toNat) = x &&& ~~~((1 : UInt8) <<< UInt8.ofNat (Nat.log2 x.toNat)) := by
  have h1 := Nat.log2_self_le hx
  have h2 := @Nat.lt_log2_self x.toNat
  have hlt := x.toNat_lt
  have hd : Nat.log2 x.toNat < 8 := by
    apply Classical.byContradiction; intro hc
    have : 2 ^ 8 ≤ 2 ^ Nat.log2 x.toNat := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx' : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
  have := keep_table x.toNat hlt _ hd h1 h2
  rwa [hx'] at this

/-! ## The value v0.1.0 decodes -/

theorem deser_bitList {l rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser (.bitList l) (dat m pos0 e) rel scope = .ok (v, rel')) :
    scope ≠ 0 ∧ (byteAt m (pos0 + rel + scope - 1)).toNat ≠ 0 ∧
      v = .bits (unpackBits (bytesAt m (pos0 + rel) scope)
        (8 * (scope - 1) + Nat.log2 (byteAt m (pos0 + rel + scope - 1)).toNat)) := by
  rw [V010.deser, read_eq] at hv
  by_cases hc : rel + scope ≤ e - pos0
  · rw [if_pos hc] at hv
    dsimp only at hv
    unfold V010.bitListBytes at hv
    rw [bytesAt_size] at hv
    split at hv; · cases hv
    rename_i h0
    split at hv; · cases hv
    have hlast : (bytesAt m (pos0 + rel) scope)[scope - 1]! = byteAt m (pos0 + rel + scope - 1) := by
      rw [getElem!_pos (bytesAt m (pos0 + rel) scope) (scope - 1) (by rw [bytesAt_size]; omega),
        bytesAt_getElem]
      congr 1; omega
    rw [hlast] at hv
    split at hv; · cases hv
    rename_i h3
    dsimp only at hv
    rw [highestBit_log2 _ h3] at hv
    split at hv; · cases hv
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    exact ⟨h0, h3, hv.1.symm⟩
  · rw [if_neg hc] at hv; cases hv

/-! ## The walk's stores -/

/-- The stores of an accepted `decBitList`. -/
theorem decBitList_writes {n : TypeNode} {r b scope : Nat} {st st' : DState}
    (hw : decBitList m n r b scope e st = .ok st') :
    let d := Nat.log2 (byteAt m (st.pos + scope - 1)).toNat
    let bits := d + 8 * (scope - 1)
    let data := (bits + 7) / 8
    st'.writes = st.writes ++ [partRefWrite r st.next b bits] ++ [(st.next, bytesAt m st.pos data)] ++
      (if d = 0 then [] else
        [(st.next + data - 1, ⟨#[byteAt m (st.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩)]) := by
  unfold decBitList at hw
  split at hw; · cases hw
  split at hw; · cases hw
  dsimp only at hw
  split at hw
  · split at hw <;> cases hw
  split at hw; · cases hw
  cases hw
  dsimp only
  split
  · simp [DState.store]
  · simp [DState.store]

/-! ## The packed bytes -/

theorem packed_get (B : ByteArray) (bits data j : Nat) (hj : j < data) :
    (packBits (unpackBits B bits) data)[j]! = MerkleBits.keepAll (B[j]?.getD 0) (bits - j * 8) := by
  rw [getElem!_pos _ j (by rw [MerkleBits.packBits_size]; exact hj), MerkleBits.packBits_getElem,
    MerkleBits.packByte_unpack]

theorem bytesAt_getD (a n j : Nat) (hj : j < n) : (bytesAt m a n)[j]?.getD 0 = byteAt m (a + j) := by
  rw [getElem?_pos _ j (by rw [bytesAt_size]; exact hj)]
  simp only [Option.getD_some]
  exact bytesAt_getElem m a n j _

theorem bytesAt_get! (a n j : Nat) (hj : j < n) : (bytesAt m a n)[j]! = byteAt m (a + j) := by
  rw [getElem!_pos _ j (by rw [bytesAt_size]; exact hj)]
  exact bytesAt_getElem m a n j _

/-- A store of `n` bytes, then its last byte again. -/
theorem realizes_patch (c n : Nat) (B P : ByteArray) (X : UInt8) (hB : B.size = n) (hP : P.size = n)
    (hn : 1 ≤ n) (heq : ∀ k, k < n - 1 → P[k]! = B[k]!) (hl : P[n - 1]! = X) :
    Realizes ([(c, B)] ++ [(c + n - 1, ⟨#[X]⟩)]) (imgT c (Image.data P)) := by
  refine realizes_congr (realizes_append (realizes_single c B) (realizes_single (c + n - 1) ⟨#[X]⟩)) (fun p => ?_)
  unfold imgT
  simp only [cell_data]
  have h1 : (⟨#[X]⟩ : ByteArray).size = 1 := rfl
  rw [h1, hB, hP]
  by_cases hp1 : c ≤ p
  · by_cases hp2 : p - c < n
    · by_cases hp3 : p = c + n - 1
      · rw [if_pos (show c + n - 1 ≤ p by omega), if_pos (show p - (c + n - 1) < 1 by omega), if_pos hp1,
          if_pos hp2, if_pos hp1, if_pos hp2, show p - (c + n - 1) = 0 by omega, show p - c = n - 1 by omega, hl]
        rfl
      · rw [if_neg (show ¬c + n - 1 ≤ p by omega), if_pos hp1, if_pos hp2, if_pos hp1, if_pos hp2,
          heq _ (by omega)]
        rfl
    · rw [if_pos (show c + n - 1 ≤ p by omega), if_neg (show ¬p - (c + n - 1) < 1 by omega), if_pos hp1,
        if_neg hp2, if_pos hp1, if_neg hp2]
      rfl
  · rw [if_neg (show ¬c + n - 1 ≤ p by omega), if_neg hp1, if_neg hp1]; rfl

/-! ## A bit list part -/

theorem stores_bitList {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindBitList)
    (hs : n.sszSize = 0) (child : DecChild) {r b scope rel : Nat} {st st' : DState} {v : Value} {rel' : Nat}
    (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.bitList n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decPart D m child i n r b scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next v ws := by
  obtain ⟨h0, hlast, hv'⟩ := deser_bitList hv
  subst hv'
  unfold decPart at hw
  rw [if_neg (show ¬n.kind = kindContainer by rw [hk]; decide),
    if_neg (show ¬n.kind = kindByteList by rw [hk]; decide), if_pos hk] at hw
  have hwr := decBitList_writes hw
  dsimp only at hwr
  rw [← hpos] at hlast ⊢
  generalize hx : byteAt m (st.pos + scope - 1) = x at hwr hlast
  generalize hd : Nat.log2 x.toNat = d at hwr
  have hd8 : d + 8 * (scope - 1) = 8 * (scope - 1) + d := by omega
  rw [show 8 * (scope - 1) + d = d + 8 * (scope - 1) by omega]
  generalize hB : bytesAt m st.pos scope = B
  have hBs : B.size = scope := by rw [← hB, bytesAt_size]
  have hpc0 := DecodeComposes.imgP_bitList hn hk hs (unpackBits B (d + 8 * (scope - 1)))
  rw [DecodeComposes.unpackBits_size] at hpc0
  have hdlt : d < 8 := by
    have h2 := @Nat.lt_log2_self x.toNat
    have hlt := x.toNat_lt
    have h1 := Nat.log2_self_le hlast
    rw [hd] at h2 h1
    apply Classical.byContradiction; intro hc
    have : 2 ^ 8 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 8 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hd0 : d = 0
  · -- the delimiter is bit 0 of the last byte: the bytes before it are the part
    rw [if_pos hd0] at hwr
    refine ⟨_, by rw [hwr, List.append_nil, List.append_assoc], ?_⟩
    intro pc hpc
    rw [← imgP_uniq hpc0 hpc]
    refine ⟨good_data _, ?_⟩
    have hP : packBits (unpackBits B (d + 8 * (scope - 1))) ((d + 8 * (scope - 1) + 7) / 8) =
        bytesAt m st.pos ((d + 8 * (scope - 1) + 7) / 8) := by
      apply ba_ext
      · rw [MerkleBits.packBits_size, bytesAt_size]
      · intro j h1 h2
        have hj : j < (d + 8 * (scope - 1) + 7) / 8 := by rw [MerkleBits.packBits_size] at h1; exact h1
        rw [← getElem!_pos _ j h1, ← getElem!_pos _ j h2, packed_get _ _ _ j hj, bytesAt_get! _ _ _ hj,
          ← hB, bytesAt_getD _ _ _ (by omega)]
        exact MerkleBits.keepAll_self _ _ (Or.inl (by omega))
    rw [hP]
    refine realizes_congr (realizes_append (realizes_single r _) (realizes_single st.next _)) (fun p => ?_)
    rfl
  · rw [if_neg hd0] at hwr
    have hdata : (d + 8 * (scope - 1) + 7) / 8 = scope := by omega
    rw [hdata] at hwr
    refine ⟨_, by rw [hwr, List.append_assoc, List.append_assoc], ?_⟩
    intro pc hpc
    rw [← imgP_uniq hpc0 hpc]
    refine ⟨good_data _, ?_⟩
    have hR := realizes_patch st.next scope (bytesAt m st.pos scope)
      (packBits (unpackBits B (d + 8 * (scope - 1))) scope)
      (byteAt m (st.pos + scope - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)) (bytesAt_size _ _ _)
      (MerkleBits.packBits_size _ _) (by omega)
      (fun k hk => by
        rw [packed_get _ _ _ k (by omega), bytesAt_get! _ _ _ (by omega), ← hB, bytesAt_getD _ _ _ (by omega)]
        exact MerkleBits.keepAll_self _ _ (Or.inl (by omega)))
      (by
        rw [packed_get _ _ _ _ (by omega), ← hB, bytesAt_getD _ _ _ (by omega),
          show st.pos + (scope - 1) = st.pos + scope - 1 by omega, hx,
          show d + 8 * (scope - 1) - (scope - 1) * 8 = d by omega, ← hd]
        exact keep_clear x hlast)
    refine realizes_congr (realizes_append (realizes_single r _) hR) (fun p => ?_)
    rw [hdata]; rfl

end Ssz.Proofs.Reference.DecodeStores
