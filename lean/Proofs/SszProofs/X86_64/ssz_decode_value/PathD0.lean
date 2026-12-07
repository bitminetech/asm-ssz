import SszProofs.X86_64.ssz_decode_value.PathsP
import SszProofs.X86_64.ssz_decode_value.PathG
import SszProofs.Reference.DecodeStoresBase
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! Helpers of group (d) (and (c)) on x86-64.

- `node_self`: the node address of the call is its own node record.
- `read_other`: a word read after an 8-byte store apart from it.
- `Setup.curAt_stack`: `CurAt` survives a change of stack bytes only (with `RegionOffStack`).
- `split16`, `holds_congr`, `Setup.store16_holds`: two 8-byte stores at `p` and `p + 8` hold
  the 16-byte store `(p, A ++ B)` after the earlier stores.
- `part_region`: in place, variable size: the 16 bytes at `slot.p` lie in the value region. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

theorem node_self {m : Bytes} {a : Args} (he : entry m a) : (D m a).nodeAddr (nodeIndex m a) = a.node := by
  obtain ⟨j, hj, hn⟩ := isNodeAddr_of_entry he
  have hi : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn]; exact Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr _ j
  rw [hi, hn]

/-- A word read after an 8-byte store apart from it. -/
theorem read_other (M : Mem) (A B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (ap : B + 8 ≤ A ∨ A + 8 ≤ B) (v : Val) :
    (M.writeSize .q (nv A) v).readSize .q (nv B) = M.readSize .q (nv B) := by
  apply load_congr
  intro k hk
  rw [← BitVec.ofNat_add]
  exact store_nat_outside M A hA v _ (by rw [toNat_ofNat_lt (by omega)]; omega)

theorem split16 (ws : List (Nat × ByteArray)) (p : Nat) (A B : ByteArray) (hA : A.size = 8) (hB : B.size = 8)
    (x : Nat) : lastStore ((ws ++ [(p, A)]) ++ [(p + 8, B)]) x = lastStore (ws ++ [(p, A ++ B)]) x := by
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_append,
    Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeStores.lastStore_single, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    ByteArray.size_append, hA, hB]
  by_cases h1 : p ≤ x ∧ x < p + 8
  · rw [if_neg (show ¬(p + 8 ≤ x ∧ x < p + 8 + 8) by omega), if_pos h1, if_pos (show p ≤ x ∧ x < p + (8 + 8) by omega),
      Ssz.Proofs.Reference.DecodeStores.ba_append, hA, if_pos (show x - p < 8 by omega)]
    rfl
  · by_cases h2 : p + 8 ≤ x ∧ x < p + 8 + 8
    · rw [if_pos h2, if_pos (show p ≤ x ∧ x < p + (8 + 8) by omega), Ssz.Proofs.Reference.DecodeStores.ba_append, hA,
        if_neg (show ¬(x - p < 8) by omega), show x - p - 8 = x - (p + 8) by omega]
      rfl
    · rw [if_neg h2, if_neg h1, if_neg (show ¬(p ≤ x ∧ x < p + (8 + 8)) by omega)]
      rfl

theorem holds_congr {M : Bytes} {ws vs : List (Nat × ByteArray)} (hl : ∀ x, lastStore vs x = lastStore ws x)
    (h : HoldsStores M ws) : HoldsStores M vs := by
  intro p x hp; rw [hl] at hp; exact h p x hp

-- `valueRegion` unfolds the slot form test here: more heartbeats.
set_option maxHeartbeats 1000000 in
/-- In place, variable size: the 16 bytes at `slot.p` (its `PartRef`) lie in the value region. -/
theorem part_region {m : Bytes} {a : Args} (he : entry m a) (hpl : (slotRef m a).form = formPlace)
    (hs : (nd m a).sszSize = 0) (k : Nat) (hk : k < 16) :
    (slotRef m a).p + k < 2 ^ 64 ∧ InRegion m a (addr ((slotRef m a).p + k)) := by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hp16 := (Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs).2.1
  have hn64 : next m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  refine ⟨by omega, ?_⟩
  rw [inRegion_iff]
  unfold valueRegion inPlace
  rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a hi, if_pos hpl]
  dsimp only
  rw [if_neg (fun h' => h' hs)]
  left
  unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `CurAt` survives a change of stack bytes only. -/
theorem curAt_stack (rs : RegionOffStack e m a) {u v : Cpu} {st : DState} (c : CurAt e m a u st)
    (hv : ∀ p, ¬stack e p → v.mem.read p = u.mem.read p) : CurAt e m a v st := by
  have cf := h.cursor_fits
  have cur : ∀ d, d = 0 ∨ d = 8 → u64At v.mem.read (a.cursor + d) = u64At u.mem.read (a.cursor + d) := by
    intro d hd
    apply u64At_congr'
    intro j hj
    apply hv
    apply h.cursor_not_stack
    unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega
  refine ⟨?_, ?_, fun hw p x hp => ?_, fun p ns nc hs => ?_, c.inR⟩
  · have := cur 0 (Or.inl rfl); simp only [Nat.add_zero] at this; rw [this]; exact c.pos
  · rw [cur 8 (Or.inr rfl)]; exact c.next
  · obtain ⟨_, hreg⟩ := c.inR hw p x hp
    have ns := rs hw (addr p) ((inRegion_iff m a _).mpr hreg)
    have := c.stores hw p x hp
    unfold byteAt at this ⊢
    rw [hv _ ns]; exact this
  · rw [hv p ns]; exact c.keep p ns nc hs

/-- Two 8-byte stores at `p` and `p + 8` after the stores `ws`: the stores `ws ++ [(p, A ++ B)]`
hold. -/
theorem store16_holds {M : Mem} {ws : List (Nat × ByteArray)} {p x y : Nat} (hp : p + 16 ≤ 2 ^ 64)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hw : HoldsStores M.read ws)
    (lt : ∀ q z, lastStore ws q = some z → q < 2 ^ 64) :
    HoldsStores ((M.writeSize .q (nv p) (nv x)).writeSize .q (nv (p + 8)) (nv y)).read
      (ws ++ [(p, u64Bytes x ++ u64Bytes y)]) := by
  have hsx : (u64Bytes x).size = 8 := Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size x
  have hsy : (u64Bytes y).size = 8 := Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size y
  apply holds_congr (fun z => (split16 ws p _ _ hsx hsy z).symm)
  have h1 : HoldsStores (M.writeSize .q (nv p) (nv x)).read (ws ++ [(p, u64Bytes x)]) := by
    apply holds_append' hw lt
    · intro q hq
      apply store_nat_outside M p (by omega) _ q
      by_contra c
      exact hq ⟨_, List.mem_cons_self, show p ≤ q.toNat by omega,
        show q.toNat < p + (u64Bytes x).size by rw [hsx]; omega⟩
    · exact h.store_bytes (by omega) hx
  apply holds_append' h1
  · intro q z hq
    rw [Ssz.X86_64.ssz_decode_value.lastStore_append] at hq
    cases hl : lastStore [(p, u64Bytes x)] q with
    | some w =>
      obtain ⟨w', hw', c1, c2⟩ := lastStore_some _ _ _ hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'; rw [hsx] at c2; omega
    | none => rw [hl] at hq; exact lt q z hq
  · intro q hq
    apply store_nat_outside _ (p + 8) (by omega) _ q
    by_contra c
    exact hq ⟨_, List.mem_cons_self, show p + 8 ≤ q.toNat by omega,
      show q.toNat < p + 8 + (u64Bytes y).size by rw [hsy]; omega⟩
  · exact h.store_bytes (by omega) hy

end Setup

end Ssz.X86_64.ssz_decode_value
