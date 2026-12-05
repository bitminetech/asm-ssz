import Lean

/-! `extract_lists thm as new`: a stronger `extract_witness` for block lemmas that take apart
existentials before they build their own.

`thm : ∀ xs, ∃ y₁ … yₖ, P` is proved by a term that, after `let`, `have`, `id` and matcher
unfolding, is a tree of `casesOn` (of any inductive), `dite` and `absurd` nodes whose leaves are
`Exists.intro` chains. A `casesOn` whose major premise unfolds (through theorem constants) to a
constructor is reduced. A witness `yᵢ` is *closed* when, at every leaf, it is the same term and it
uses no variable bound inside the tree. The new theorem `new : ∀ xs, ∃ (open yᵢ), P[closed yᵢ := tᵢ]`
keeps the other witnesses existential; every closed `List Access` witness becomes a definition
`new_A` (`new_A1`, `new_A2`, … when there are several) over the binders it uses. The proof is the
old proof with every node rebuilt at the new statement; the kernel checks it. -/

namespace Ssz.RISCV64.PubExtract

open Lean Meta Elab Command

/-- Strip `let`, `have`, metadata, `id` and beta redexes; unfold matchers. -/
partial def norm (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  match e with
  | .letE _ _ v b _ => norm (b.instantiate1 v)
  | .mdata _ b => norm b
  | _ =>
    if e.isAppOfArity ``letFun 4 then return ← norm ((e.getArg! 3).beta #[e.getArg! 2])
    if e.isAppOfArity ``id 2 then return ← norm (e.getArg! 1)
    -- casts between equal types
    if e.isAppOf ``Eq.ndrec && e.getAppNumArgs ≥ 6 then
      if (← instantiateMVars (e.getArg! 1)) == (← instantiateMVars (e.getArg! 4)) then
        return ← norm (mkAppN (e.getArg! 3) (e.getAppArgs.extract 6 e.getAppNumArgs))
    if (e.isAppOf ``Eq.mpr || e.isAppOf ``Eq.mp) && e.getAppNumArgs ≥ 4 then
      if (← instantiateMVars (e.getArg! 0)) == (← instantiateMVars (e.getArg! 1)) then
        return ← norm (mkAppN (e.getArg! 3) (e.getAppArgs.extract 4 e.getAppNumArgs))
    if let .const c _ := e.getAppFn then
      if (← Meta.isMatcher c) then
        if let some e' ← Meta.unfoldDefinition? e then return ← norm e'
    return e

/-- The `casesOn` layout of an application, if it is one: the inductive, the major premise's
position and the number of extra arguments after the minor premises. -/
def casesInfo (e : Expr) : MetaM (Option (InductiveVal × Nat × Nat)) := do
  let .const c _ := e.getAppFn | return none
  unless isCasesOnRecursor (← getEnv) c do return none
  let ival ← getConstInfoInduct c.getPrefix
  let major := ival.numParams + 1 + ival.numIndices
  let n := e.getAppNumArgs
  if n < major + 1 + ival.ctors.length then return none
  return some (ival, major, n - (major + 1 + ival.ctors.length))

/-- Open `n` binders of a function (lambda binders, or the binders of its type). -/
partial def openN {α : Type} (f : Expr) (n : Nat) (k : Array Expr → Expr → MetaM α) (acc : Array Expr := #[]) :
    MetaM α := do
  if n = 0 then return ← k acc f
  match f with
  | .lam nm ty b bi => withLocalDecl nm bi ty fun x => openN (b.instantiate1 x) (n - 1) k (acc.push x)
  | _ =>
    let fty ← whnf (← inferType f)
    match fty with
    | .forallE nm ty _ bi => withLocalDecl nm bi ty fun x => openN (mkApp f x) (n - 1) k (acc.push x)
    | _ => throwError "extract_lists: cannot open a binder of {f}"

/-- Open `n` binders of a `∀` type. -/
partial def openForall {α : Type} (t : Expr) (n : Nat) (k : Array Expr → Expr → MetaM α) (acc : Array Expr := #[]) :
    MetaM α := do
  if n = 0 then return ← k acc t
  match ← whnf t with
  | .forallE nm ty b bi => withLocalDecl nm bi ty fun x => openForall (b.instantiate1 x) (n - 1) k (acc.push x)
  | _ => throwError "extract_lists: cannot open a ∀ binder"

def isTree (e : Expr) : MetaM Bool := do
  if (← casesInfo e).isSome then return true
  return e.isAppOfArity ``dite 5 || e.isAppOfArity ``absurd 4 || e.isAppOfArity ``False.elim 2

/-- Unfold theorem constants at the head of a proof until a constructor or a case tree shows. -/
partial def toTree (e : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let e ← norm e
  if ← isTree e then return some e
  let .const c lv := e.getAppFn | return none
  let info ← getConstInfo c
  if info matches .ctorInfo _ then return some e
  if fuel = 0 then return none
  match info with
  | .thmInfo _ =>
    let v ← instantiateValueLevelParams info lv (allowOpaque := true)
    toTree (v.beta e.getAppArgs) (fuel - 1)
  | _ => return none

/-- Reduce a `casesOn` whose major premise is a constructor, or commute it into the case tree
its major premise unfolds to. -/
def iota (deep : Bool) (e : Expr) : MetaM (Option Expr) := do
  let some (ival, major, nx) ← casesInfo e | return none
  let args := e.getAppArgs
  let nC := ival.ctors.length
  let extra := args.extract (major + 1 + nC) args.size
  let some X ← toTree args[major]! | return none
  -- the outer `casesOn` around a new major premise
  let outer : Expr → Expr := fun x => mkAppN (mkAppN e.getAppFn ((args.extract 0 (major + 1 + nC)).set! major x)) extra
  if let .const cn _ := X.getAppFn then
    if let some i := ival.ctors.idxOf? cn then
      let fields := X.getAppArgs.extract ival.numParams X.getAppNumArgs
      return some (mkAppN ((args[major + 1 + i]!).beta fields) extra)
  unless deep do return none
  if let some (ivI, majI, nxI) ← casesInfo X then
    let aI := X.getAppArgs
    let mut aI' := aI
    for j in [0:ivI.ctors.length] do
      let ci ← getConstInfoCtor ivI.ctors[j]!
      let mi := aI[majI + 1 + j]!
      let mi' ← openN mi (ci.numFields + nxI) fun fs body => mkLambdaFVars fs (outer body)
      aI' := aI'.set! (majI + 1 + j) mi'
    return some (mkAppN X.getAppFn aI')
  if X.isAppOfArity ``dite 5 then
    let t ← openN (X.getArg! 3) 1 fun h b => mkLambdaFVars h (outer b)
    let f ← openN (X.getArg! 4) 1 fun h b => mkLambdaFVars h (outer b)
    return some (mkApp5 X.getAppFn (X.getArg! 0) (X.getArg! 1) (X.getArg! 2) t f)
  if X.isAppOfArity ``absurd 4 || X.isAppOfArity ``False.elim 2 then return some X
  let _ := nx
  return none

/-- A theorem application at the head of a proof, unfolded. -/
def unfoldThm (e : Expr) : MetaM (Option Expr) := do
  let .const c lv := e.getAppFn | return none
  let info ← getConstInfo c
  unless info matches .thmInfo _ do return none
  let v ← instantiateValueLevelParams info lv (allowOpaque := true)
  return some (v.beta e.getAppArgs)

/-- Witness slots: `none` = unreachable branch (any). A slot `i` holds a function of the slots
before it (`fun y₀ … yᵢ₋₁ => wᵢ`), or `none` when it is not closed. -/
abbrev Ws := Option (Array (Option Expr))

def joinW (a b : Ws) : Ws :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some ((x.zip y).map fun (p, q) => if p == q then p else none)

/-- Join the two branches of `dite c`: differing closed slots become `ite c`. -/
def joinIte (c inst : Expr) (a b : Ws) : MetaM Ws := do
  match a, b with
  | none, x => return x
  | x, none => return x
  | some x, some y =>
    let mut r := #[]
    for (p, q) in x.zip y do
      match p, q with
      | some p, some q =>
        if p == q then r := r.push (some p) else
          let t ← lambdaTelescope p fun ys b1 => do
            let b2 := q.beta ys
            let τ ← inferType b1
            let lvl ← getLevel τ
            mkLambdaFVars ys (mkAppN (.const ``ite [lvl]) #[τ, c, inst, b1, b2])
          r := r.push (some t)
      | _, _ => r := r.push none
    return some r

def hideW (fs : Array Expr) (w : Ws) : Ws :=
  w.map (·.map fun o => o.bind fun t => if fs.any (fun f => t.containsFVar f.fvarId!) then none else some t)

/-- The slots of one `Exists.intro` chain, each as a function of the slots before it. -/
def chainSlots (ws : Array Expr) : MetaM (Array (Option Expr)) := do
  let mut r := #[]
  for i in [0:ws.size] do
    let w := ws[i]!
    let t ← go (ws.extract 0 i) 0 #[] w
    r := r.push (some t)
  return r
where
  go (prev : Array Expr) (j : Nat) (ys : Array Expr) (w : Expr) : MetaM Expr := do
    if h : j < prev.size then
      let pj := prev[j]
      withLocalDeclD `y (← inferType pj) fun y => do
        let w' := if pj.isFVar then w.replaceFVar pj y else w
        go prev (j + 1) (ys.push y) w'
    else mkLambdaFVars ys w

/-- Pass 1: the witnesses of the leaves (`k` existentials). -/
partial def findW (deep : Bool) (k : Nat) (e : Expr) : MetaM Ws := do
  let e ← norm e
  if let some r ← iota deep e then return ← findW deep k r
  if let some (ival, major, nx) ← casesInfo e then
    let mut acc : Ws := none
    for i in [0:ival.ctors.length] do
      let minor := e.getArg! (major + 1 + i)
      let ci ← getConstInfoCtor ival.ctors[i]!
      let w ← openN minor (ci.numFields + nx) fun fs b => do
        return hideW fs (← findW deep k b)
      acc := joinW acc w
    return acc
  if e.isAppOfArity ``dite 5 then
    let w1 ← openN (e.getArg! 3) 1 fun h b => do return hideW h (← findW deep k b)
    let w2 ← openN (e.getArg! 4) 1 fun h b => do return hideW h (← findW deep k b)
    return ← joinIte (e.getArg! 1) (e.getArg! 2) w1 w2
  if e.isAppOfArity ``absurd 4 || e.isAppOfArity ``False.elim 2 then return none
  if let some u ← unfoldThm e then return ← findW deep k u
  let mut ws : Array Expr := #[]
  let mut cur := e
  for _ in [0:k] do
    cur ← norm cur
    unless cur.isAppOfArity ``Exists.intro 4 do
      if cur.isAppOf ``Eq.ndrec then
        throwError "extract_lists: cast {cur.getArg! 1} ~> {cur.getArg! 4} motive {cur.getArg! 2}"
      throwError "extract_lists: expected Exists.intro, found {cur.getAppFn}"
    ws := ws.push (← instantiateMVars (cur.getArg! 2))
    cur := cur.getArg! 3
  return some (← chainSlots ws)

/-- The new statement: closed witnesses substituted, the others kept. -/
partial def mkTarget (S : Expr) (plan : List (Option Expr)) (prev : Array Expr := #[]) : MetaM Expr := do
  match plan with
  | [] => return S
  | p :: rest =>
    let S ← whnfR S
    unless S.isAppOfArity ``Exists 2 do throwError "extract_lists: statement is not ∃"
    let body := S.getArg! 1
    match p with
    | some w =>
      let w' := w.beta prev
      mkTarget (body.beta #[w']) rest (prev.push w')
    | none =>
      let α := S.getArg! 0
      let lam ← withLocalDeclD `y α fun y => do mkLambdaFVars #[y] (← mkTarget (body.beta #[y]) rest (prev.push y))
      return mkApp2 S.getAppFn α lam

/-- Every subterm `ite c x y` of `T` replaced by `x` (or `y`), with the cast back to `T`. -/
partial def castIte (c h : Expr) (pos : Bool) (T : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let found := T.find? fun s => s.isAppOfArity ``ite 5 && s.getArg! 1 == c
  match found with
  | none => k T
  | some it =>
    let τ := it.getArg! 0
    let x := if pos then it.getArg! 3 else it.getArg! 4
    let T' := T.replace fun s => if s == it then some x else none
    let inner ← castIte c h pos T' k
    let motive ← withLocalDeclD `z τ fun z => do
      mkLambdaFVars #[z] (T.replace fun s => if s == it then some z else none)
    -- eqv : ite c x y = x; we need T = T'
    let eqv ← mkAppOptM (if pos then ``if_pos else ``if_neg)
      #[some c, some (it.getArg! 2), some h, some τ, some (it.getArg! 3), some (it.getArg! 4)]
    let cg ← mkCongrArg motive eqv
    mkEqMPR cg inner

/-- Pass 2: the proof rebuilt at the new statement. -/
partial def rebuild (deep : Bool) (plan : List (Option Expr)) (e : Expr) (T : Expr) : MetaM Expr := do
  let e ← norm e
  if let some r ← iota deep e then return ← rebuild deep plan r T
  if let some (ival, major, nx) ← casesInfo e then
    let args := e.getAppArgs
    let motive := args[ival.numParams]!
    let newMotive ← openN motive (ival.numIndices + 1) fun xs body =>
      openForall body nx fun ex _ => do mkLambdaFVars xs (← mkForallFVars ex T)
    let mut args' := args.set! ival.numParams newMotive
    for i in [0:ival.ctors.length] do
      let minor := args[major + 1 + i]!
      let ci ← getConstInfoCtor ival.ctors[i]!
      let m' ← openN minor (ci.numFields + nx) fun fs b => do
        mkLambdaFVars fs (← rebuild deep plan b T)
      args' := args'.set! (major + 1 + i) m'
    return mkAppN e.getAppFn args'
  if e.isAppOfArity ``dite 5 then
    let c := e.getArg! 1
    let t ← openN (e.getArg! 3) 1 fun h b => do
      mkLambdaFVars h (← castIte c h[0]! true T fun T' => rebuild deep plan b T')
    let f ← openN (e.getArg! 4) 1 fun h b => do
      mkLambdaFVars h (← castIte c h[0]! false T fun T' => rebuild deep plan b T')
    return mkApp5 e.getAppFn T c (e.getArg! 2) t f
  if e.isAppOfArity ``absurd 4 then
    return mkApp4 e.getAppFn (e.getArg! 0) T (e.getArg! 2) (e.getArg! 3)
  if e.isAppOfArity ``False.elim 2 then
    return mkApp2 e.getAppFn T (e.getArg! 1)
  if let some u ← unfoldThm e then return ← rebuild deep plan u T
  chain plan e T
where
  chain (plan : List (Option Expr)) (e : Expr) (T : Expr) : MetaM Expr := do
    match plan with
    | [] => return e
    | p :: rest =>
      let e ← norm e
      unless e.isAppOfArity ``Exists.intro 4 do throwError "extract_lists: expected Exists.intro (pass 2)"
      let w := e.getArg! 2
      let h := e.getArg! 3
      match p with
      | some _ => chain rest h T
      | none =>
        let T ← whnfR T
        let α := T.getArg! 0
        let lam := T.getArg! 1
        let h' ← chain rest h (lam.beta #[w])
        return mkApp4 (.const ``Exists.intro T.getAppFn.constLevels!) α lam w h'

/-- `extract_lists thm as new`. -/
elab "extract_lists " thm:ident " as " nm:ident : command => liftTermElabM do
  let thmName ← realizeGlobalConstNoOverloadWithInfo thm
  let info ← getConstInfo thmName
  let some v := info.value? (allowOpaque := true) | throwError "no value"
  let name := (← getCurrNamespace) ++ nm.getId
  let (ty, val) ← forallTelescope info.type fun xs S => do
    -- count the existentials of the statement
    let mut k := 0
    let mut S' := S
    while S'.isAppOfArity ``Exists 2 && (S'.getArg! 1).isLambda do
      k := k + 1
      S' := (S'.getArg! 1).bindingBody!
    let body := v.beta xs
    let listTy0 := mkApp (.const ``List [.zero]) (.const `Crypto.RISCV64.Access [])
    -- first without commuting into the case trees of other theorems; with it when a list stays open
    let mut tys : Array Expr := #[]
    let mut S2 := S
    for _ in [0:k] do
      tys := tys.push (S2.getArg! 0)
      S2 := (S2.getArg! 1).bindingBody!
    let shallow ← try findW false k body catch _ => pure none
    let mut ok := false
    if let some ws := shallow then
      ok := true
      for (o, t) in ws.zip tys do
        if o.isNone && (← isDefEq t listTy0) then ok := false
    let deep := !ok
    let some ws ← (if ok then pure shallow else findW true k body)
      | throwError "extract_lists: every branch is unreachable"
    let mut plan : List (Option Expr) := []
    let mut i := 0
    let listTy := mkApp (.const ``List [.zero]) (.const `Crypto.RISCV64.Access [])
    let isListTy : Expr → MetaM Bool := fun w => lambdaTelescope w fun _ b => do isDefEq (← inferType b) listTy
    let nLists ← ws.foldlM (init := 0) fun n o => do
      match o with
      | some w => return if (← isListTy w) then n + 1 else n
      | none => return n
    let mut planD : List (Option Expr) := []
    for o in ws do
      match o with
      | none => plan := plan ++ [none]; planD := planD ++ [none]
      | some w =>
        plan := plan ++ [some w]
        if (← isListTy w) then
          i := i + 1
          let used := xs.filter fun x => w.containsFVar x.fvarId!
          let dname := if nLists == 1 then name.appendAfter "_A" else name.appendAfter s!"_A{i}"
          let entry ← lambdaTelescope w fun ys body => do
            let usedY := ys.filter fun y => body.containsFVar y.fvarId!
            let dval ← mkLambdaFVars (used ++ usedY) body
            let dty ← inferType dval
            let dv : DefinitionVal := { name := dname, levelParams := info.levelParams, type := dty, value := dval, hints := .abbrev, safety := .safe }
            addAndCompile (.defnDecl dv)
            mkLambdaFVars ys (mkAppN (.const dname (info.levelParams.map Level.param)) (used ++ usedY))
          planD := planD ++ [some entry]
        else planD := planD ++ [some w]
    let T ← mkTarget S plan
    let TD ← mkTarget S planD
    let p ← rebuild deep plan body T
    return (← mkForallFVars xs TD, ← mkLambdaFVars xs p)
  addDecl (.thmDecl { name, levelParams := info.levelParams, type := ty, value := val })

end Ssz.RISCV64.PubExtract
