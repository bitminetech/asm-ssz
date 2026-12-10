import SszProofs.RISCV64.ssz_build_proof.Level4
import SszProofs.RISCV64.ssz_build_proof.Seg70b

/-! `ssz_build_proof`: the walk on the reference level (`walk_eq`), a pass from label 30 to its end
(`passRun`), and the branch of pass 1 against `branchNodes` (`branch_nodes`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (valueLevel proofLevels buildProofWalk valueLevelWalk topSlotRef)

local notation "ofN" => BitVec.ofNat 64

/-- The root's reference level. -/
abbrev rootL (m : Bytes) (a : Args) : Level :=
  refL m a (descriptorAt m a.type).root (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)

/-- The nodes of a pass. -/
abbrev passL (m : Bytes) (a : Args) : Except Nat (List ByteArray) :=
  proofLevels (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (rootL m a) (index m a) (dD m a)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxHeartbeats 4000000 in
/-- The walk once the index is at least 2 and the scratch check passes. -/
theorem walk_eq (ent : entry m a) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1) (hbig : ¬scr m a < nScr m a) :
    walk m a = match passL m a with
      | .error c => .error c
      | .ok nodes => if branchSize m a.branch < 24 + 32 * dD m a then .error Status.BUFFER_TOO_SMALL
          else .ok nodes.reverse := by
  have hv := ent.1.1
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.type hv
  unfold walk buildProofWalk
  rw [if_neg h0, if_neg h1, Ssz.Proofs.Reference.ValueLevelWalk.valueLevelWalk_eq _ hk (Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.type hv)]
  have : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = true := by
    rw [need_eq hv]; unfold scr at hbig; unfold scratchSize; simp only [decide_eq_true_eq]; omega
  rw [this]
  rfl

/-- The fuel covers the root. -/
theorem root_fuel (ent : entry m a) : levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root ≤
    valueFuel (descriptorAt m a.type) := by
  have := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_root_le m a.type ent.1.1
  have rl := (Ssz.Proofs.Reference.CallSite.BuildProofCall.top_valid ent).1
  have : Builder.maxLevels = 12 := rfl
  unfold valueFuel; omega

set_option maxHeartbeats 4000000 in
/-- A pass from label 30 to label 70 or a refusal. -/
theorem passRun (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {P : Nat}
    {u : CPU} (h : At30 b e m a P u) :
    Reach b e m a P [] (passL m a) (337 + (valueFuel (descriptorAt m a.type) + 1) * LC) u := by
  obtain ⟨t, A, n, cs, g, q, hn, hc, pc, cr⟩ := pass30 ent adm (by omega) hbig h
  have R := levelRun (P := P) ent adm hb hbig (valueFuel (descriptorAt m a.type)) _ _ _ _ 0 [] t cr pc
    (fun _ => rfl) (root_fuel ent) (Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos ent.1.1 cr.st.level)
  exact Reach.mono (by omega) (Reach.pre g q hc R)

/-- The branch nodes of pass 1, from the leaf up. -/
theorem branch_nodes {M : Memory} {nodes : List ByteArray} (hl : nodes.length = dD m a)
    (hw : Written m a M nodes) (hoff : u64At (fun p => M.read8 p) (a.branch + 8) = 24)
    (hcnt : u64At (fun p => M.read8 p) (a.branch + 16) = dD m a) :
    branchNodes (fun p => M.read8 p) a.branch = nodes.reverse := by
  unfold branchNodes branchCount branchOffset
  rw [hoff, hcnt]
  apply List.ext_getElem
  · simp [hl]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    have hk : k < dD m a := by simpa using h1
    have := hw (nodes.length - 1 - k) (by omega)
    unfold rootAt nodeAt at this
    rw [← this, show dD m a - 1 - (nodes.length - 1 - k) = k by omega]

end

end Ssz.RISCV64.ssz_build_proof
