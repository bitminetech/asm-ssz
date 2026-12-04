import SszReference.Progressive.Spine
import EthLib.Serialization.Ssz.Codec.Layout
import EthLib.Serialization.Ssz.Merkle.Tree

/-!
Reference of `ssz_active_fields_word`: the 32 byte word with bit `p mod 8` of byte `p / 8`
set for the layout position `p` of each field, and its relation to EthLib's
`activeFieldsWord` and `layoutSlots`.

Environment fact used: every position is below 256 (a field position is a byte of the
layout, at most 256 entries).
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- One loop step of the assembly: `out[p / 8] |= 1 << (p mod 8)`. -/
def setActiveBit (w : ByteArray) (p : Nat) : ByteArray :=
  w.set! (p / 8) (w.get! (p / 8) ||| ((1 : UInt8) <<< UInt8.ofNat (p % 8)))

/-- The word of the assembly: 32 zero bytes, then one `setActiveBit` per position in the
order of the field records. -/
def activeWordOf (ps : List Nat) : ByteArray := ps.foldl setActiveBit zeroNode

/-- The layout as bits: length `last + 1`, true at the positions. -/
def activeBits (ps : List Nat) : List Bool :=
  (List.range (ps.getLast?.getD 0 + 1)).map fun i => decide (i ∈ ps)

/-- Bit `i` of a byte. -/
def ubit (x : UInt8) (i : Nat) : Bool := x.toBitVec.getLsbD i

theorem ubit_or (x y : UInt8) (i : Nat) : ubit (x ||| y) i = (ubit x i || ubit y i) := by
  simp [ubit, BitVec.getLsbD_or]

theorem ubit_zero (i : Nat) : ubit 0 i = false := by
  simp [ubit]

theorem ubit_one_shl (i j : Nat) (hi : i < 8) (hj : j < 8) :
    ubit ((1 : UInt8) <<< UInt8.ofNat j) i = decide (i = j) := by
  have h : ∀ i, i < 8 → ∀ j, j < 8 →
      ubit ((1 : UInt8) <<< UInt8.ofNat j) i = decide (i = j) := by decide
  exact h i hi j hj

theorem uint8_ext_bits {x y : UInt8} (h : ∀ i, i < 8 → ubit x i = ubit y i) : x = y :=
  UInt8.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)

/-- A write changes one byte. -/
theorem set_get (w : ByteArray) (i b : Nat) (v : UInt8) (h : i < w.size) :
    (w.set! i v).get! b = if i = b then v else w.get! b := by
  cases w with | mk d =>
  have h' : i < d.size := h
  simp [ByteArray.set!, ByteArray.get!]
  grind

/-- A step keeps the size. -/
theorem setActiveBit_size (w : ByteArray) (p : Nat) : (setActiveBit w p).size = w.size := by
  cases w with | mk d => simp [setActiveBit, ByteArray.set!, ByteArray.size]

/-- Bits of a step: only bit `p mod 8` of byte `p / 8` changes. -/
theorem setActiveBit_bit (w : ByteArray) (p b i : Nat) (hp : p / 8 < w.size) (hi : i < 8) :
    ubit ((setActiveBit w p).get! b) i =
      (ubit (w.get! b) i || decide (b * 8 + i = p)) := by
  unfold setActiveBit
  rw [set_get w (p / 8) b _ hp]
  by_cases hb : p / 8 = b
  · rw [if_pos hb, ubit_or, ubit_one_shl i (p % 8) hi (by omega)]
    have hd : decide (b * 8 + i = p) = decide (i = p % 8) :=
      decide_eq_decide.mpr (by omega)
    rw [hd]
    subst hb
    simp [Bool.or_comm]
  · rw [if_neg hb]
    have : ¬ (b * 8 + i = p) := by omega
    simp [this]

/-- The bytes after folding positions into a word. -/
theorem foldl_bits (ps : List Nat) (h256 : ∀ p ∈ ps, p < 256) :
    ∀ w : ByteArray, w.size = 32 →
      (ps.foldl setActiveBit w).size = 32 ∧
      ∀ b i, b < 32 → i < 8 →
        ubit ((ps.foldl setActiveBit w).get! b) i =
          (ubit (w.get! b) i || decide (b * 8 + i ∈ ps)) := by
  induction ps with
  | nil => intro w hw; exact ⟨hw, by simp⟩
  | cons p rest ih =>
    intro w hw
    have hp : p < 256 := h256 p (by simp)
    have hr : ∀ q ∈ rest, q < 256 := fun q hq => h256 q (by simp [hq])
    have hs : (setActiveBit w p).size = 32 := by rw [setActiveBit_size]; exact hw
    obtain ⟨h1, h2⟩ := ih hr (setActiveBit w p) hs
    refine ⟨h1, ?_⟩
    intro b i hb hi
    simp only [List.foldl_cons]
    rw [h2 b i hb hi, setActiveBit_bit w p b i (by omega) hi]
    by_cases h1 : b * 8 + i = p <;> by_cases h2 : b * 8 + i ∈ rest <;> simp [h1, h2]

/-- Bit `idx` of `activeBits`, as a membership test. -/
theorem activeBits_get (ps : List Nat) (hmax : ∀ p ∈ ps, p < ps.getLast?.getD 0 + 1) (idx : Nat) :
    (activeBits ps).toArray[idx]?.getD false = decide (idx ∈ ps) := by
  by_cases h : idx < ps.getLast?.getD 0 + 1
  · simp [activeBits, List.getElem?_map, List.getElem?_range, h]
  · have : idx ∉ ps := fun hm => h (hmax idx hm)
    simp [activeBits, List.getElem?_map, List.getElem?_range, h, this]

/-- The bit of a packed byte, as `packByte` forms it. -/
def hld (c : Bool) (j : Nat) : UInt8 := if c = true then (1 : UInt8) <<< UInt8.ofNat j else 0

theorem ubit_hld (c : Bool) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    ubit (hld c j) i = (c && decide (i = j)) := by
  cases c
  · simp [hld, ubit_zero]
  · simp [hld, ubit_one_shl i j hi hj]

/-- Bit `i` of the byte EthLib packs. -/
theorem packByte_bit (ps : List Nat) (hmax : ∀ p ∈ ps, p < ps.getLast?.getD 0 + 1) (b i : Nat)
    (hi : i < 8) :
    ubit (packByte (activeBits ps).toArray b) i = decide (b * 8 + i ∈ ps) := by
  have hp : packByte (activeBits ps).toArray b =
      hld ((activeBits ps).toArray[b * 8 + 0]?.getD false) 0 |||
      hld ((activeBits ps).toArray[b * 8 + 1]?.getD false) 1 |||
      hld ((activeBits ps).toArray[b * 8 + 2]?.getD false) 2 |||
      hld ((activeBits ps).toArray[b * 8 + 3]?.getD false) 3 |||
      hld ((activeBits ps).toArray[b * 8 + 4]?.getD false) 4 |||
      hld ((activeBits ps).toArray[b * 8 + 5]?.getD false) 5 |||
      hld ((activeBits ps).toArray[b * 8 + 6]?.getD false) 6 |||
      hld ((activeBits ps).toArray[b * 8 + 7]?.getD false) 7 := rfl
  rw [hp]
  simp only [ubit_or, ubit_hld _ i 0 hi (by decide), ubit_hld _ i 1 hi (by decide),
    ubit_hld _ i 2 hi (by decide), ubit_hld _ i 3 hi (by decide), ubit_hld _ i 4 hi (by decide),
    ubit_hld _ i 5 hi (by decide), ubit_hld _ i 6 hi (by decide), ubit_hld _ i 7 hi (by decide),
    activeBits_get ps hmax]
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every position is below `last + 1`, for strictly increasing positions. -/
theorem last_max (ps : List Nat) (hs : ps.Pairwise (· < ·)) (hne : ps ≠ []) :
    ∀ p ∈ ps, p < ps.getLast?.getD 0 + 1 := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    intro p hp
    cases rest with
    | nil =>
      simp at hp
      simp [hp]
    | cons r rest' =>
      have hpw := List.pairwise_cons.1 hs
      have hlast : (q :: r :: rest').getLast? = (r :: rest').getLast? := by
        simp [List.getLast?_cons_cons]
      rw [hlast]
      rcases List.mem_cons.1 hp with hq | hp'
      · subst hq
        have hm := hpw.1 ((r :: rest').getLast (by simp)) (List.getLast_mem _)
        have e : (r :: rest').getLast? = some ((r :: rest').getLast (by simp)) :=
          List.getLast?_eq_some_getLast (by simp)
        rw [e]
        simp only [Option.getD_some]
        omega
      · exact ih hpw.2 (by simp) p hp'

/-- EthLib's `activeFieldsWord` of the bits is the word of the assembly: for strictly
increasing positions, all below 256, and at least one. -/
theorem activeWordOf_eq (ps : List Nat) (hne : ps ≠ []) (hs : ps.Pairwise (· < ·))
    (h256 : ∀ p ∈ ps, p < 256) :
    activeWordOf ps = activeFieldsWord (activeBits ps) := by
  have hmax := last_max ps hs hne
  obtain ⟨hsz, hb⟩ := foldl_bits ps h256 zeroNode (by simp [zeroNode, ByteArray.size])
  unfold activeWordOf activeFieldsWord packBits
  generalize ps.foldl setActiveBit zeroNode = W at hsz hb ⊢
  cases W with
  | mk wd =>
    have hsz' : wd.size = 32 := hsz
    refine congrArg ByteArray.mk (Array.ext ?_ ?_)
    · simp [hsz']
    · intro b h1 h2
      simp only [Array.getElem_ofFn]
      have h3 : b < 32 := by rw [← hsz']; exact h1
      apply uint8_ext_bits
      intro i hi
      have h4 := hb b i h3 hi
      have h5 : (ByteArray.mk wd).get! b = wd[b]'h1 := by
        simp only [ByteArray.get!]
        exact getElem!_pos wd b h1
      rw [h5] at h4
      rw [h4]
      have h6 : ubit (zeroNode.get! b) i = false := by
        have : zeroNode.get! b = 0 := by
          have hb32 : b < (Array.replicate 32 (0 : UInt8)).size := by simp; omega
          simp only [zeroNode, ByteArray.get!]
          rw [getElem!_pos (Array.replicate 32 (0 : UInt8)) b hb32]
          simp
        rw [this, ubit_zero]
      rw [h6]
      rw [packByte_bit ps hmax b i hi]
      simp

/-! ### Layout: the n-th field sits at the n-th true bit -/

/-- `placeSlots` puts the field of rank `r` at the `r`-th true bit, and nothing at a false bit. -/
theorem placeSlots_spec (act : List Bool) :
    ∀ fields : List (Desc × Value), act.countP id = fields.length →
      ∃ slots, placeSlots act fields = .ok slots ∧ slots.length = act.length ∧
        ∀ i (hi : i < act.length),
          slots[i]? = some (if act[i] then fields[(act.take i).countP id]? else none) := by
  induction act with
  | nil =>
    intro fields h
    cases fields with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons f fs => simp at h
  | cons a act ih =>
    intro fields h
    cases a with
    | false =>
      obtain ⟨slots, h1, h2, h3⟩ := ih fields (by simpa using h)
      refine ⟨none :: slots, ?_, by simp [h2], ?_⟩
      · simp [placeSlots, h1]
        rfl
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          have := h3 i (by simpa using hi)
          simpa using this
    | true =>
      cases fields with
      | nil => simp at h
      | cons f fs =>
        obtain ⟨slots, h1, h2, h3⟩ := ih fs (by simpa using h)
        refine ⟨some f :: slots, ?_, by simp [h2], ?_⟩
        · simp [placeSlots, h1]
          rfl
        · intro i hi
          cases i with
          | zero => simp
          | succ i =>
            have := h3 i (by simpa using hi)
            simp [List.take_succ_cons, List.countP_cons, this]

/-- Counting positions below `i + 1`, for distinct positions. -/
theorem countP_lt_succ (ps : List Nat) (hnd : ps.Nodup) (i : Nat) :
    ps.countP (fun p => decide (p < i + 1)) =
      ps.countP (fun p => decide (p < i)) + (if i ∈ ps then 1 else 0) := by
  induction ps with
  | nil => simp
  | cons q rest ih =>
    have hq := List.nodup_cons.1 hnd
    have ih' := ih hq.2
    by_cases h1 : q < i
    · have hne : ¬ i = q := by omega
      have h1' : q < i + 1 := by omega
      simp [List.countP_cons, h1, h1', hne, ih'] <;> omega
    · by_cases h2 : q = i
      · have hnot : i ∉ rest := h2 ▸ hq.1
        have ih'' : rest.countP (fun p => decide (p < i + 1)) =
            rest.countP (fun p => decide (p < i)) := by simpa [hnot] using ih'
        simp [List.countP_cons, h2, ih''] <;> omega
      · have h3 : ¬ q < i + 1 := by omega
        have hne : ¬ i = q := by omega
        simp [List.countP_cons, h1, h3, hne, ih'] <;> omega

/-- The rank of the `n`-th position: the positions below it number `n`. -/
theorem countP_lt_getElem (ps : List Nat) (hs : ps.Pairwise (· < ·)) :
    ∀ n (hn : n < ps.length), ps.countP (fun p => decide (p < ps[n])) = n := by
  induction ps with
  | nil => intro n hn; simp at hn
  | cons q rest ih =>
    intro n hn
    have hp := List.pairwise_cons.1 hs
    cases n with
    | zero =>
      have h0' : ∀ a ∈ rest, q ≤ a := fun a ha => Nat.le_of_lt (hp.1 a ha)
      simpa [List.countP_cons] using h0'
    | succ n =>
      have hn' : n < rest.length := by simpa using hn
      have h1 := ih hp.2 n hn'
      have h2 : q < rest[n] := hp.1 _ (List.getElem_mem hn')
      simpa [List.countP_cons, h2] using h1

theorem activeBits_length (ps : List Nat) :
    (activeBits ps).length = ps.getLast?.getD 0 + 1 := by
  simp [activeBits]

theorem activeBits_getElem (ps : List Nat) (i : Nat) (hi : i < (activeBits ps).length) :
    (activeBits ps)[i] = decide (i ∈ ps) := by
  simp [activeBits]

/-- The true bits before position `i` are the positions below `i`. -/
theorem rank_prefix (ps : List Nat) (hnd : ps.Nodup) :
    ∀ i, i ≤ (activeBits ps).length →
      ((activeBits ps).take i).countP id = ps.countP (fun p => decide (p < i)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < (activeBits ps).length := by omega
    rw [List.take_succ, List.countP_append, ih (by omega), countP_lt_succ ps hnd i]
    have h : (activeBits ps)[i]? = some (decide (i ∈ ps)) := by
      rw [List.getElem?_eq_getElem hi', activeBits_getElem ps i hi']
    rw [h]
    by_cases hm : i ∈ ps <;> simp [hm]

/-- The number of true bits is the number of positions. -/
theorem count_activeBits (ps : List Nat) (hnd : ps.Nodup)
    (hmax : ∀ p ∈ ps, p < ps.getLast?.getD 0 + 1) :
    (activeBits ps).countP id = ps.length := by
  have h := rank_prefix ps hnd (activeBits ps).length (Nat.le_refl _)
  rw [List.take_length] at h
  rw [h, activeBits_length]
  exact List.countP_eq_length.2 (fun a ha => by simpa using hmax a ha)

/-- `layoutSlots` is `placeSlots` of the zipped fields when its two checks pass. -/
theorem layoutSlots_eq (active : List Bool) (fields : List Desc) (values : List Value)
    (h1 : fields.length = values.length) (h2 : active.countP id = fields.length) :
    layoutSlots active fields values = placeSlots active (fields.zip values) := by
  simp [layoutSlots, h1, h2]

/-- EthLib's `layoutSlots` over `activeBits ps`: the `n`-th field sits at the `n`-th position,
and the other positions are gaps. -/
theorem layoutSlots_activeBits (ps : List Nat) (hne : ps ≠ []) (hs : ps.Pairwise (· < ·))
    (fields : List Desc) (values : List Value)
    (hf : fields.length = ps.length) (hv : values.length = ps.length) :
    ∃ slots, layoutSlots (activeBits ps) fields values = .ok slots ∧
      slots.length = ps.getLast?.getD 0 + 1 ∧
      (∀ n (hn : n < ps.length),
        slots[ps[n]]? = some (some (fields[n]'(by omega), values[n]'(by omega)))) ∧
      (∀ i, i < slots.length → i ∉ ps → slots[i]? = some none) := by
  have hnd : ps.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have hmax := last_max ps hs hne
  have hcount := count_activeBits ps hnd hmax
  have hz : (fields.zip values).length = ps.length := by simp [List.length_zip]; omega
  obtain ⟨slots, h1, h2, h3⟩ :=
    placeSlots_spec (activeBits ps) (fields.zip values) (by rw [hcount, hz])
  refine ⟨slots, ?_, by rw [h2, activeBits_length], ?_, ?_⟩
  · rw [layoutSlots_eq _ _ _ (by omega) (by rw [hcount, hf]), h1]
  · intro n hn
    have hlt : ps[n] < (activeBits ps).length := by
      rw [activeBits_length]; exact hmax _ (List.getElem_mem _)
    rw [h3 _ hlt, if_pos (by rw [activeBits_getElem ps _ hlt]; simp),
      rank_prefix ps hnd _ (by omega), countP_lt_getElem ps hs n hn]
    simp [List.getElem?_zip_eq_some, hf, hv, hn]
  · intro i hi hnot
    have hi' : i < (activeBits ps).length := by rw [← h2]; exact hi
    rw [h3 i hi', if_neg (by rw [activeBits_getElem ps i hi']; simpa using hnot)]

end Ssz.Reference
