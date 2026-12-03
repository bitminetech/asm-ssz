import SszReference.Layout.Buffers
import SszReference.Reference.ZeroTableBytes
import SszProofs.Reference.ZeroTableRec
import SszProofs.Reference.ZeroTableHash0
import SszProofs.Reference.ZeroTableHash1
import SszProofs.Reference.ZeroTableHash2
import SszProofs.Reference.ZeroTableHash3
import SszProofs.Reference.ZeroTableHash4
import SszProofs.Reference.ZeroTableHash5
import SszProofs.Reference.ZeroTableHash6
import SszProofs.Reference.ZeroTableHash7

/-! The shipped zero hash table (include/ssz_zero_hashes.inc, as the generated
constant `Ssz.Reference.ZeroTableBytes`) is the table of SSZ zero subtree roots,
and the forms of that fact that the ISA proofs use:

- `entries_get`: entry `d` is `zeroSubtree d` for every `d ≤ 64`.
- `zeroTable_of_bits`: memory that holds the 2080 table bytes at `a` is a `ZeroTable`.
- `zeroTable_of_list`: the same, for a byte list that a kernel comparison equates
  with the constant (an ISA image's table bytes).
- `withTable`, `zeroTable_withTable`: a memory with the table written at `a`, for
  non-vacuity examples. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes Ssz.Layout Crypto.Baseline

/-! ## The entries are the zero roots -/

/-- Each entry of the list is the node of two copies of the entry before it. -/
def Chain : List ByteArray → Prop
  | a :: b :: t => combine a a = b ∧ Chain (b :: t)
  | _ => True

theorem chain_getElem? : ∀ (l : List ByteArray), Chain l →
    ∀ d a, l[d]? = some a → l[d + 1]? = some (combine a a) ∨ l[d + 1]? = none
  | [], _, _, _, h => by simp at h
  | [_], _, d, _, _ => by right; simp
  | x :: y :: t, hc, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; left; simp [hc.1]
  | _ :: y :: t, hc, d + 1, a, h => by
    have := chain_getElem? (y :: t) hc.2 d a (by simpa using h)
    simpa using this

/-- A chain that starts at the zero chunk lists the zero roots. -/
theorem chain_zeroSubtree (l : List ByteArray) (hc : Chain l) (h0 : l[0]? = some zeroChunk) :
    ∀ d, d < l.length → l[d]? = some (zeroSubtree d) := by
  intro d
  induction d with
  | zero => intro _; rw [h0, zeroSubtree_zero]
  | succ d ih =>
    intro hd
    rcases chain_getElem? l hc d _ (ih (by omega)) with h | h
    · rw [h, zeroSubtree_succ]
    · simp at h; omega

theorem entries_chain : Chain entries :=
  ⟨step0, step1, step2, step3, step4, step5, step6, step7,
   step8, step9, step10, step11, step12, step13, step14, step15,
   step16, step17, step18, step19, step20, step21, step22, step23,
   step24, step25, step26, step27, step28, step29, step30, step31,
   step32, step33, step34, step35, step36, step37, step38, step39,
   step40, step41, step42, step43, step44, step45, step46, step47,
   step48, step49, step50, step51, step52, step53, step54, step55,
   step56, step57, step58, step59, step60, step61, step62, step63, trivial⟩

theorem e0_eq : e0 = zeroChunk := by decide +kernel

theorem entries_length : entries.length = 65 := rfl

/-- Entry `d` of the shipped table is the root of the all-zero tree of depth `d`. -/
theorem entries_get (d : Nat) (hd : d ≤ 64) : entries[d]? = some (zeroSubtree d) :=
  chain_zeroSubtree entries entries_chain (by rw [← e0_eq]; rfl) d (by rw [entries_length]; omega)

/-! ## The flat bytes -/

theorem entries_size : ∀ e ∈ entries, e.size = 32 := by decide +kernel

theorem bits_length : bits.length = 2080 := by decide +kernel

/-- In a flattened list of lists of one length `n`, index `n * d + i` is item `i` of list `d`. -/
theorem getElem?_flatten_uniform {α : Type} (n : Nat) :
    ∀ (L : List (List α)), (∀ l ∈ L, l.length = n) →
      ∀ d i, i < n → L.flatten[n * d + i]? = (L[d]?).bind (·[i]?)
  | [], _, d, i, _ => by simp
  | l :: L, hL, 0, i, hi => by
    have hl := hL l (by simp)
    simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
      Option.bind_some]
    rw [List.getElem?_append_left (by omega)]
  | l :: L, hL, d + 1, i, hi => by
    have hl := hL l (by simp)
    have ih := getElem?_flatten_uniform n L (fun l' h' => hL l' (by simp [h'])) d i hi
    simp only [List.flatten_cons, List.getElem?_cons_succ]
    have hle : l.length ≤ n * (d + 1) + i := by rw [hl, Nat.mul_succ]; omega
    rw [List.getElem?_append_right hle, hl,
      show n * (d + 1) + i - n = n * d + i by rw [Nat.mul_succ]; omega]
    exact ih

/-- Byte `32 * d + i` of the table is byte `i` of entry `d`. -/
theorem bits_getElem? (d i : Nat) (hd : d ≤ 64) (hi : i < 32) :
    bits[32 * d + i]? = ((zeroSubtree d).data.toList[i]?).map UInt8.toBitVec := by
  have hflat := getElem?_flatten_uniform 32 (entries.map fun e => e.data.toList)
    (by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨e, he, rfl⟩ := hl
      rw [Array.length_toList]
      exact entries_size e he)
    d i hi
  rw [show bits = bytes.map UInt8.toBitVec from rfl, List.getElem?_map,
    show bytes = (entries.map fun e => e.data.toList).flatten from rfl, hflat,
    List.getElem?_map, entries_get d hd]
  rfl

/-! ## Memory that holds the table -/

/-- Memory whose 2080 bytes at `a` are the table bytes is a `ZeroTable` at `a`. -/
theorem zeroTable_of_bits (m : Memory) (a : Nat) (hfit : Fits a 2080)
    (hm : ∀ i, i < 2080 → bits[i]? = some (m (addr (a + i)))) : ZeroTable m a := by
  refine ⟨hfit, fun d hd => ?_⟩
  have hsize : (zeroSubtree d).size = 32 := by
    have := entries_get d hd
    have hmem : zeroSubtree d ∈ entries := List.mem_of_getElem? this
    exact entries_size _ hmem
  cases hz : zeroSubtree d with
  | mk arr =>
    rw [hz] at hsize
    simp only [bytesAt, ByteArray.mk.injEq]
    apply Array.ext'
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 32
    · have hb := bits_getElem? d i hd hi
      rw [hm (32 * d + i) (by omega), hz] at hb
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some]
      cases hx : arr.toList[i]? with
      | none => rw [hx] at hb; simp at hb
      | some x =>
        rw [hx] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        simp only [Option.some.injEq, byteAt, ← Nat.add_assoc] at hb ⊢
        rw [hb]
    · have hs : arr.toList.length = 32 := by simpa [ByteArray.size] using hsize
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The form for an ISA image: its table bytes `bs` (as `BitVec 8`) equal the
constant by one kernel comparison (`bs = bits`, by `decide +kernel`), and memory
holds `bs` at `a`. -/
theorem zeroTable_of_list (m : Memory) (a : Nat) (bs : List (BitVec 8)) (hbs : bs = bits)
    (hfit : Fits a 2080) (hm : ∀ i, i < 2080 → bs[i]? = some (m (addr (a + i)))) :
    ZeroTable m a :=
  zeroTable_of_bits m a hfit (hbs ▸ hm)

/-- The same, for table bytes given as `UInt8` (an image held as an array of
bytes compares `bs.toList = bytes`). -/
theorem zeroTable_of_bytes (m : Memory) (a : Nat) (bs : List UInt8) (hbs : bs = bytes)
    (hfit : Fits a 2080) (hm : ∀ i, i < 2080 → (bs[i]?).map UInt8.toBitVec = some (m (addr (a + i)))) :
    ZeroTable m a :=
  zeroTable_of_bits m a hfit (by
    intro i hi
    rw [← hm i hi, hbs]
    simp [bits, List.getElem?_map])

/-! ## A ready-made memory -/

/-- `m` with the table written at `a`. -/
def withTable (m : Memory) (a : Nat) : Memory := fun p =>
  if a ≤ p.toNat ∧ p.toNat < a + 2080 then bits[p.toNat - a]?.getD 0 else m p

theorem withTable_at (m : Memory) (a i : Nat) (hfit : Fits a 2080) (hi : i < 2080) :
    withTable m a (addr (a + i)) = bits[i]?.getD 0 := by
  have hlt : a + i < 2 ^ 64 := by unfold Fits at hfit; omega
  have ht : (addr (a + i)).toNat = a + i := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp [withTable, ht, hi, Nat.add_sub_cancel_left]

/-- Bytes outside the table are those of `m`. -/
theorem withTable_outside (m : Memory) (a : Nat) (p : Address)
    (hp : ¬ (a ≤ p.toNat ∧ p.toNat < a + 2080)) : withTable m a p = m p := by
  simp [withTable, hp]

/-- `withTable m a` is a `ZeroTable` at `a`. -/
theorem zeroTable_withTable (m : Memory) (a : Nat) (hfit : Fits a 2080) :
    ZeroTable (withTable m a) a := by
  apply zeroTable_of_bits _ a hfit
  intro i hi
  rw [withTable_at m a i hfit hi]
  have : i < bits.length := by rw [bits_length]; exact hi
  simp [List.getElem?_eq_getElem this]

/-- Non-vacuity: a memory at address 0x1000 that holds the table. -/
example : ZeroTable (withTable (fun _ => 0) 0x1000) 0x1000 :=
  zeroTable_withTable _ _ (by unfold Fits; omega)

end Ssz.Proofs.Reference.ZeroTable
