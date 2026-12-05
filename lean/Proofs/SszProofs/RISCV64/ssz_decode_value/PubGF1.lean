import SszProofs.RISCV64.ssz_decode_value.PathF9
import SszProofs.RISCV64.ssz_decode_value.PubSelf4
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! Group F for two calls, part 1: the command `extract_runc`, and the numbers and walks of two
agreeing calls that the container passes use.

- `extract_runc thm as new`: `thm` ends in a `RunC` statement; this adds `thm_u` (the same
  statement with `RunC` unfolded) and runs `extract_lists thm_u as new`. The result `new` has the
  access list `new_A` as an explicit term.
- `fRecs_same`, `fAddr_same`, `fv_same`, `nodeAddr_same`, `D_same`: the field records and
  addresses of C₂ are those of C₁.
- `passSame`: pass 1 of the two calls is the same walk (child calls by `childOfAgree`).
-/

namespace Ssz.RISCV64.PubExtract

open Lean Meta Elab Command

/-- `extract_runc thm as new`: `thm : ∀ xs, RunC ...`; `thm_u` is `thm` with `RunC` unfolded, then
`extract_lists thm_u as new`. -/
elab "extract_runc " thm:ident " as " nm:ident : command => do
  let uName ← liftTermElabM do
    let thmName ← realizeGlobalConstNoOverloadWithInfo thm
    let info ← getConstInfo thmName
    let (ty, val) ← forallTelescope info.type fun xs S => do
      let some S' ← unfoldDefinition? S | throwError "extract_runc: the statement does not unfold"
      let c := mkAppN (.const thmName (info.levelParams.map Level.param)) xs
      return (← mkForallFVars xs S', ← mkLambdaFVars xs c)
    let uName := thmName.appendAfter "_u"
    addDecl (.thmDecl { name := uName, levelParams := info.levelParams, type := ty, value := val })
    return uName
  elabCommand (← `(extract_lists $(mkIdent uName) as $nm))

end Ssz.RISCV64.PubExtract

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall FieldsAt)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C₁ C₂ : Call}

theorem gfD_same (g : Good C₁) (h : Agree2 C₁ C₂) : DescSame (D C₁.m C₁.a) (D C₂.m C₂.a) := by
  have e : D C₂.m C₂.a = D C₂.m C₁.a := by rw [h.a]; rfl
  rw [e]; exact (Agree2.nums g h).1

theorem fRecs_same (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) : fRecs C₂ = fRecs C₁ := by
  have hS := gfD_same g h
  have hk := h40.kind
  obtain ⟨-, hN, -⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C₁.m C₁.a g.ent []
  have hi := nodeIdx_lt g.ent
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D C₁.m C₁.a) hi
  unfold nd at hk
  obtain ⟨fs, hfs, -⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D C₁.m C₁.a) hN _ _ hn hk
  have e1 : fRecs C₁ = fs := Ssz.Proofs.Reference.EncodeComposes.fieldRecs_eq _ _ _ hfs
  have e2 : fRecs C₂ = fs := by
    unfold fRecs
    rw [Agree2.nd g h]
    exact Ssz.Proofs.Reference.EncodeComposes.fieldRecs_eq _ _ _ (by rw [fieldsOf_same hS]; exact hfs)
  rw [e1, e2]

theorem fAddr_same (g : Good C₁) (h : Agree2 C₁ C₂) (k : Nat) : fAddr C₂ k = fAddr C₁ k := by
  unfold fAddr
  rw [Agree2.nd g h]
  exact fieldAddr_same (gfD_same g h) _

theorem gfNodeAddr (g : Good C₁) (h : Agree2 C₁ C₂) (j : Nat) :
    (D C₂.m C₂.a).nodeAddr j = (D C₁.m C₁.a).nodeAddr j :=
  nodeAddr_same (gfD_same g h) j

theorem fv_same (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) : ∀ k, fv C₂ k = fv C₁ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (if fv C₂ k = 0 ∧ fieldVariable ((fRecs C₂).getD k default) = true then fAddr C₂ k else fv C₂ k) =
      (if fv C₁ k = 0 ∧ fieldVariable ((fRecs C₁).getD k default) = true then fAddr C₁ k else fv C₁ k)
    rw [ih, fRecs_same g h h40, fAddr_same g h]

/-- The record of field `k` is the same for both calls. -/
theorem fR_same (g : Good C₁) (h : Agree2 C₁ C₂) (h40 : Is40 C₁) {k : Nat} (hk₂ : k < (fRecs C₂).length)
    (hk₁ : k < (fRecs C₁).length) : fR C₂ k hk₂ = fR C₁ k hk₁ :=
  List.getElem_of_eq (fRecs_same g h h40) hk₂

end

end Ssz.RISCV64.ssz_decode_value.Pub
