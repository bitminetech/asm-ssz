import Lean

/-! `extract_witness`: a theorem `∀ xs, ∃ w₁ … wₖ, P xs w₁ … wₖ` whose proof term builds its
witnesses with `Exists.intro` (no elimination of an existential before them) gives a new
theorem `∀ xs, P xs t₁ … tₖ` with the witness terms `tᵢ` of that proof written out. The new
theorem's value is the old proof's own subterm; the kernel checks it again. Used to read the
exact access lists of block lemmas that state them as `∃ A n`. -/

namespace Ssz.RISCV64.MerkleRecPubX

open Lean Meta Elab Command

/-- Peel `let`, `have`, beta redexes and `Exists.intro` from a proof term: the witnesses and the
proof of the body. -/
partial def peel (e : Expr) : MetaM (List Expr × Expr) := do
  let e := e.headBeta
  match e with
  | .letE _ _ v b _ => peel (b.instantiate1 v)
  | .mdata _ b => peel b
  | _ =>
    if e.isAppOfArity ``Exists.intro 4 then
      let (ws, p) ← peel (e.getArg! 3)
      return (e.getArg! 2 :: ws, p)
    else if e.isAppOfArity ``letFun 4 then
      peel ((e.getArg! 3).beta #[e.getArg! 2])
    else
      return ([], e)

/-- `extract_witness thm as new`: the theorem `new` is `thm` with its witnesses written out. Every
witness that is a list (an access list) becomes a definition `new_A` (`new_A1`, `new_A2`, … when
there are several) over the binders it uses, and the statement of `new` names it. -/
elab "extract_witness " thm:ident " as " nm:ident : command => liftTermElabM do
  let thmName ← realizeGlobalConstNoOverloadWithInfo thm
  let info ← getConstInfo thmName
  let some v := info.value? (allowOpaque := true) | throwError "no value"
  let ns ← getCurrNamespace
  let name := ns ++ nm.getId
  let (ty, val) ← lambdaTelescope v fun xs body => do
    let (ws, p) ← peel body
    if ws.isEmpty then throwError "no Exists.intro at the head of the proof"
    let p ← instantiateMVars p
    let mut ty := (← instantiateMVars (← inferType p)).headBeta
    let lists ← ws.filterM fun w => do
      let t ← whnfR (← inferType w)
      return t.isAppOf ``List
    let mut i := 0
    for w in lists do
      i := i + 1
      let w ← instantiateMVars w
      let used := xs.filter fun x => w.containsFVar x.fvarId!
      let dname := if lists.length == 1 then name.appendAfter "_A" else name.appendAfter s!"_A{i}"
      let dval ← mkLambdaFVars used w
      let dty ← inferType dval
      let dv : DefinitionVal := { name := dname, levelParams := info.levelParams, type := dty, value := dval, hints := .abbrev, safety := .safe }
      addAndCompile (.defnDecl dv)
      let app := mkAppN (.const dname (info.levelParams.map Level.param)) used
      ty := ty.replace fun x => if x == w then some app else none
    return (← mkForallFVars xs ty, ← mkLambdaFVars xs p)
  addDecl (.thmDecl { name, levelParams := info.levelParams, type := ty, value := val })

end Ssz.RISCV64.MerkleRecPubX
