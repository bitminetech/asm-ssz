import SszProofs.X86_64.ssz_value_level.Equal
import SszProofs.X86_64.ssz_value_level.Cover

/-! The condition `NoWrap` follows from the contract entry since the strict `SlotFits`
and `Descriptor.BitLengthFits` (Contract/CHANGES.md, 2026-12-03), so `equal` holds with no
extra hypothesis. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

/-- A `BitList` part that reads has at most `length` entries. -/
theorem bitList_count (D : Descriptor) (m : Crypto.Baseline.Memory) (r i a cap cnt : Nat) (n : TypeNode)
    (x : EthLib.Serialization.Ssz.Value)
    (hn : D.node? i = some n) (hk : n.kind = kindBitList) (h : readPart D m r i a cap cnt = some x) :
    cnt ≤ n.length := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
    rw [Ssz.X86_64.ssz_value_level.Reader.readPart_succ D m r i a cap cnt n hn] at h
    by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs] at h; cases h
    rw [if_neg hs, if_neg (by rw [hk]; decide), if_pos hk] at h
    by_cases hc : cnt ≤ n.length
    · exact hc
    · rw [if_neg (fun c => hc c.1)] at h; cases h

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem bitFits (hk : (nodeAt m a.node).kind = kindBitList) : (nodeAt m a.node).length ≤ 2 ^ 64 - 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb⟩ := h.valid
  exact hb _ _ h.node_some (Or.inr hk)

theorem noWrap : NoWrap m a := by
  have hn := h.node_some
  obtain ⟨_, hsome, _, hfits⟩ := h.slotValid
  unfold slotValue at hsome
  rw [hn] at hsome
  refine ⟨fun hf hk9 => ?_, fun hf hs => ?_⟩
  · simp only [if_neg hf] at hsome
    split at hsome
    rotate_left; · simp at hsome
    rename_i hv
    split at hsome
    rotate_left; · simp at hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    rw [h.node_eq] at hk9
    have hfit : (slotRef m a).p + u64At m (slotRef m a).p < 2 ^ 64 := by
      unfold SlotFits at hfits; rw [h.node_eq] at hfits; simp only [if_neg hf] at hfits; exact hfits.2
    have hr : valueFuel (D m a) = (4 * (D m a).nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg hk9] at hx
    split at hx
    rotate_left; · cases hx
    rename_i hoff
    have ho := hoff.2.2
    refine ⟨by unfold partOffset at ho ⊢; omega, fun hb => ?_⟩
    have hb' : (nodeAt m a.node).kind = kindBitList := by first | (rw [h.node_eq] at hb; exact hb) | exact hb
    have c1 := bitList_count _ m _ _ _ _ _ _ _ hn hb' hx
    have c2 := h.bitFits hb'
    unfold partCount at c1 ⊢; omega
  · refine ⟨Ssz.X86_64.ssz_value_level.Reader.value_level_partBelow m a h.entry hf hs, fun hb => ?_⟩
    simp only [if_pos hf, if_neg (show ¬(nodeAt m a.node).sszSize ≠ 0 by rw [h.node_eq] at hs; simpa using hs)] at hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hb' : (nodeAt m a.node).kind = kindBitList := by first | (rw [h.node_eq] at hb; exact hb) | exact hb
    have c1 := bitList_count _ m _ _ _ _ _ _ _ hn hb' hx
    have c2 := h.bitFits hb'
    unfold partCount at c1 ⊢; omega

end Setup

/-- `ssz_value_level` on x86-64 meets its contract: from every admissible entry that meets the
entry conditions the call finishes, every finished run meets the guarantees of section 8, and
the call returns under the System V ABI. -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  apply equal_of_noWrap
  intro e m a entry adm
  exact (setup_of entry adm).noWrap

end Ssz.X86_64.ssz_value_level
