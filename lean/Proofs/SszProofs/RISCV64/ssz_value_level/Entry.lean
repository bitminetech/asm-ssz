import SszProofs.RISCV64.ssz_value_level.Kinds

/-! The entry of `ssz_value_level` gives `Safe m a (pubOf m a)`. -/

namespace Ssz.RISCV64.ssz_value_level

open Ssz.Contract.ValueLevel
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference

theorem node_eq {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) :
    (D m a).node? i = some (nodeAt m a.node) := by
  unfold Descriptor.node?; rw [if_pos F.hi, F.node]; rfl

theorem pub_node {m : Bytes} {a : Args} :
    (pubOf m a).kind = (nodeAt m a.node).kind ∧ (pubOf m a).ssz = (nodeAt m a.node).sszSize ∧
      (pubOf m a).chunks = (nodeAt m a.node).chunks ∧ (pubOf m a).elem = (nodeAt m a.node).element ∧
      (pubOf m a).p = (slotRef m a).p ∧ (pubOf m a).form = (slotRef m a).form ∧
      (pubOf m a).nodes = ctxNodes m a.ctx ∧ (pubOf m a).len = (nodeAt m a.node).length ∧
      (pubOf m a).flds = ctxFields m a.ctx := by
  unfold pubOf; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The kinds that read the element node are a vector or a list. -/
theorem elem_kind {m : Bytes} {a : Args} {i : Nat} (ent : entry m a) (F : DFacts m a i)
    (hu : usesElem (pubOf m a).form (pubOf m a).kind (pubOf m a).ssz) :
    (nodeAt m a.node).kind = 7 ∨ (nodeAt m a.node).kind = 8 := by
  have sv := ent.2.2.2.2.1
  rw [nodeIndex_eq F] at sv
  have hf := sv_facts (node_eq F) sv.2.1
  obtain ⟨pk, ps, -, -, -, pf, -, -, -⟩ := pub_node (m := m) (a := a)
  unfold usesElem at hu
  rw [pk, ps, pf] at hu
  split at hu
  · next h =>
    have := (hf.2 (by simpa [formPlace] using h)).2.2 hu.1
    omega
  · next h =>
    split at hu
    · next h2 =>
      have := hf.1 (by simpa [formPlace] using h) h2
      omega
    · omega

theorem safe {m : Bytes} {a : Args} (ent : entry m a) : Safe m a (pubOf m a) := by
  obtain ⟨i, F⟩ := dfacts ent
  have sv := ent.2.2.2.2.1
  rw [nodeIndex_eq F] at sv
  have hn := node_eq F
  have hf := sv_facts hn sv.2.1
  obtain ⟨pk, ps, pc, pe, pp, pf, pn, pl, pfl⟩ := pub_node (m := m) (a := a)
  have rn : ∀ k, k ≤ 64 → k % 8 = 0 → ReadSafe m a (a.node + k) := fun k hk hk8 => by
    have := rs_node ent F F.hi hk hk8; rwa [← F.node] at this
  have lvA := ent.2.2.2.2.2.1
  have lvF : a.level + levelSize ≤ 2 ^ 64 := ent.2.2.2.2.2.2.1
  have apv := ent.2.2.2.2.2.2.2.2.2
  rw [nodeIndex_eq F] at apv
  have spanR : ∀ p, slotSpan (D m a) m i (slotRef m a) p → readable m a p := fun p hp => by
    right; right; rw [nodeIndex_eq F]; exact hp
  obtain ⟨-, -, sal, sfit⟩ := sv
  unfold SlotAligned at sal
  unfold SlotFits at sfit
  rw [hn] at sal sfit
  simp only [Option.getD_some] at sal sfit
  have spanE : ∀ p, slotSpan (D m a) m i (slotRef m a) p ↔
      (if (slotRef m a).form = formPlace then
        if (nodeAt m a.node).sszSize ≠ 0 then Within (slotRef m a).p (nodeAt m a.node).memSize p
        else Within (slotRef m a).p 16 p ∨ Within ((slotRef m a).b + partOffset m (slotRef m a).p)
          (partUsed (D m a) m i ((slotRef m a).b + partOffset m (slotRef m a).p) (partCount m (slotRef m a).p)) p
      else Within (slotRef m a).p (u64At m (slotRef m a).p) p) := fun p => by
    unfold slotSpan; rw [hn]; rfl
  have hkE := elem_kind ent F
  generalize slotRef m a = sr at *
  generalize nodeAt m a.node = nd at *
  refine ⟨by simpa using rs_slot ent (k := 0) (by decide) (by decide), rs_slot ent (by decide) (by decide),
    rs_slot ent (by decide) (by decide), by simpa using rn 0 (by decide) (by decide),
    rn 8 (by decide) (by decide), rn 16 (by decide) (by decide), rn 24 (by decide) (by decide),
    rn 56 (by decide) (by decide), (by simpa using rs_ctx ent F (k := 0) (by decide) (by decide)), rs_ctx ent F (k := 8) (by decide) (by decide), ?_, ?_, ?_, ?_, lvA, lvF⟩
  · -- a progressive container: the `flags` word of its last field record
    intro hk9 hs
    rw [pk] at hk9
    obtain ⟨hlen, hend⟩ := (F.all i F.hi).container_fields hn (by rw [hk9]; rfl)
    obtain ⟨hfit, hrs⟩ := rs_lastFlag ent F hlen hend
    unfold lastFlag
    rw [pl, pe, pfl, F.fields]
    exact ⟨by omega, hfit, hrs⟩
  · -- a nested value: the `PartRef` at `p + 8` lies inside its `size` bytes
    intro hf0 hk9
    rw [pf] at hf0; rw [pk] at hk9
    have hfp : sr.form ≠ formPlace := by simpa [formPlace] using hf0
    obtain ⟨hz, hvf, hrest⟩ := hf.2 hfp
    have h24 := vf24 F.all hn hz hk9
    rw [if_neg (fun h => hfp h.1)] at sal
    rw [if_neg hfp] at sfit
    have hspan : ∀ p, Within sr.p (u64At m sr.p) p → slotSpan (D m a) m i sr p := fun p hp => by
      rw [spanE, if_neg hfp]; exact hp
    unfold Fits at sfit
    rw [pp]
    refine ⟨by omega, ?_, ?_⟩ <;>
      refine rs_of (B := sr.p) (n := u64At m sr.p) (by omega) (by omega) (by omega) sfit.1
        (fun p hp => spanR p (hspan p hp)) (fun p hp => apv p (hspan p hp))
  · -- in place, a variable-size type: the `PartRef` at `p`
    intro hf0 hs0
    rw [pf] at hf0; rw [ps] at hs0
    have hfp : sr.form = formPlace := by simpa [formPlace] using hf0
    have hsz : ¬nd.sszSize ≠ 0 := by simpa using hs0
    rw [if_neg (fun h => h.2 hs0)] at sal
    rw [if_pos hfp, if_neg hsz] at sfit
    have hspan : ∀ p, Within sr.p 16 p → slotSpan (D m a) m i sr p := fun p hp => by
      rw [spanE, if_pos hfp, if_neg hsz]; exact Or.inl hp
    have f16 := sfit.1
    unfold Fits at f16
    rw [pp]
    refine ⟨?_, ?_⟩ <;>
      refine rs_of (B := sr.p) (n := 16) (by omega) (by omega) (by omega) f16
        (fun p hp => spanR p (hspan p hp)) (fun p hp => apv p (hspan p hp))
  · -- the element node of a vector or a list
    intro hu
    have hk := hkE hu
    have he := elem_lt F.all hn hk
    have hea : eAddr (pubOf m a).nodes (pubOf m a).elem = (D m a).nodeAddr nd.element := by
      rw [pn, pe, F.nodes]; unfold eAddr Descriptor.nodeAddr nodeStride; rfl
    have dF := F.dF
    have nE := F.nodesEnd
    have h72 : 72 * nd.element + 72 ≤ 72 * (D m a).nodesCount := by omega
    rw [hea]
    refine ⟨?_, by simpa using rs_node ent F he (k := 0) (by decide) (by decide),
      rs_node ent F he (by decide) (by decide), rs_node ent F he (by decide) (by decide)⟩
    rw [pe]
    unfold D at *
    omega

end Ssz.RISCV64.ssz_value_level
