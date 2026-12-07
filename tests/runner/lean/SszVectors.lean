import SszReference.Reference.Codec
import SszReference.Reference.GetGeneralizedIndex
import SszReference.Reference.VerifyMerkleProof
import SszReference.Reference.Merkle
import SszReference.Reference.Decode
import SszReference.Layout.Image
import SszReference.Contract.L0
import SszReference.Reference.BuildProof

/-!
Runs the asm-ssz function test vectors (tests/generator/README.md) against
the Lean references.

Usage: `lake exe ssz-reference-vectors [VECTOR_DIR]`, default
`~/.cache/asm-ssz/vectors`. It reads every `*.bin` file of `manifest.txt` and
exits non-zero when a file is missing or a case fails.

For each case kind:
1. static: EthLib `deserialize` accepts the encoding; `serialize` gives it back;
   the descriptor is valid (`Builder`); the canonical image reads back as the
   value (`readTop`); `hashTreeRoot` and the L0 references
   (`valueLevel`, `levelRoot`) give the root; `serializeSize` is 24 + length;
   `Reference.deserialize` accepts and `deserializeSize` is the image size.
2. proof: `buildProof` gives the branch, `nodeRoot` the leaf, and
   `Reference.verifyMerkleProof` accepts it against `hashTreeRoot`; the L0
   walk `buildProofL0` on the canonical image gives the same branch.
3. generalized index: `Reference.getGeneralizedIndex` gives the status and index.
4. verify: `Reference.verifyMerkleProof` gives the status and `valid`.
5. reject: `Reference.deserialize` gives the status.
6. proof outcome: `Reference.buildProof` gives the status and branch, and the
   L0 walk `buildProofL0` on the canonical image gives the same outcome.
7. size-only rejection: `Reference.decode` gives the `ssz_deserialize_size`
   refusal for a type too large to materialize.
-/

open Ssz Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

structure Cursor where
  data : ByteArray
  pos : Nat

abbrev Parse := StateT Cursor (Except String)

def takeBytes (n : Nat) : Parse ByteArray := do
  let c ← get
  if c.pos + n > c.data.size then throw s!"truncated at {c.pos}"
  set { c with pos := c.pos + n }
  pure (c.data.extract c.pos (c.pos + n))

def leNat (b : ByteArray) : Nat := b.toList.foldr (fun x acc => acc * 256 + x.toNat) 0

def takeU64 : Parse Nat := do pure (leNat (← takeBytes 8))
def takeBlob : Parse ByteArray := do takeBytes (← takeU64)

/-- Memory holding `arena` from address 0, zero elsewhere. -/
def arenaMemory (arena : ByteArray) : Crypto.Baseline.Memory :=
  fun p => (arena[p.toNat]?.getD 0).toBitVec

def descBase : Nat := 0x100

/-- An arena with the descriptor at `descBase` and each extra buffer after it, 8-aligned. -/
def layoutArena (desc : ByteArray) (extras : List ByteArray) : ByteArray × List Nat :=
  let start := descBase + roundUp8 desc.size + 64
  let (arena, bases, _) := extras.foldl (fun (acc : ByteArray × List Nat × Nat) e =>
    let (arena, bases, at_) := acc
    let arena := arena ++ ⟨Array.replicate (at_ - arena.size) 0⟩ ++ e
    (arena, bases ++ [at_], roundUp8 (at_ + e.size) + 64)) (⟨Array.replicate descBase 0⟩ ++ desc, [], start)
  (arena, bases)

/-- The descriptor checks of `DescriptorValid`, computed. -/
def descriptorOk (D : Descriptor) : Bool :=
  D.nodesOffset ≥ descFixed && D.nodesOffset % 8 == 0 &&
  D.nodesOffset + nodeStride * D.nodesCount ≤ D.fieldsOffset && D.fieldsOffset % 8 == 0 &&
  D.fieldsOffset + fieldStride * D.fieldsCount ≤ D.size && D.root < D.nodesCount &&
  (List.range D.nodesCount).all (fun i =>
    match D.node? i, Builder.info D D.fuel i with
    | some n, some info =>
      n.sszSize == info.ssz && n.memSize == info.mem && n.memAlign == info.align &&
      n.valueFixed == info.valueFixed && n.chunks == info.chunks &&
      n.scratch == Builder.scratchWork + info.work &&
      (if n.kind == kindVector || n.kind == kindList then i < n.element && n.element < D.nodesCount else true) &&
      (if n.kind == kindContainer then
        n.element + n.length ≤ D.fieldsCount &&
        match D.fieldsOf n with
        | some fs => fs.all (fun f => i < f.node && f.node < D.nodesCount) &&
            fs.map (fun f => (f.memOffset, f.sszOffset, f.flags)) == info.fields
        | none => false
       else true)
    | _, _ => false) &&
  (match Builder.info D D.fuel D.root with | some info => info.levels ≤ Builder.maxLevels | none => false) &&
  (match D.rootDesc with | some d => d.wellFormed == .ok () | none => false)

structure Tally where
  pass : Nat := 0
  fail : Nat := 0
  notes : Array String := #[]

def Tally.check (t : Tally) (name : String) (ok : Bool) (why : String) : Tally :=
  if ok then { t with pass := t.pass + 1 }
  else { t with fail := t.fail + 1, notes := if t.notes.size < 100000 then t.notes.push s!"{name}: {why}" else t.notes }

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x => let s := (Nat.toDigits 16 x.toNat); String.mk (if s.length < 2 then '0' :: s else s))

def statusText (r : Except Nat α) : String := match r with | .ok _ => "0" | .error c => toString c

/-- One static case. -/
def staticCase (desc enc root : ByteArray) : Except String Unit := do
  let (arena0, _) := layoutArena desc []
  let D := descriptorAt (arenaMemory arena0) descBase
  unless descriptorOk D do throw "descriptor not valid"
  let some d := D.rootDesc | throw "no EthLib type"
  let v ← match deserialize d enc with
    | .ok v => pure v
    | .error e => throw s!"EthLib deserialize refuses: {e.reason}"
  unless (EthLib.Serialization.Ssz.serialize d v) == (Except.ok enc : Except Err ByteArray) do throw "serialize differs"
  unless (EthLib.Serialization.Ssz.hashTreeRoot d v) == (Except.ok root : Except Err ByteArray) do throw "EthLib hashTreeRoot differs"
  unless serializeSize d v == (Except.ok (24 + enc.size) : Except Nat Nat) do throw "serializeSize differs"
  let some img := topImage D D.root v | throw "no image"
  let (arena, bases) := layoutArena desc [img.bytes]
  let m := arenaMemory arena
  let vb := bases.headD 0
  let D := descriptorAt m descBase
  unless readTop D m D.root vb == some v do throw "image does not read back"
  let n := (D.node? D.root).getD default
  let slot : SlotRef := ⟨vb, vb, if n.sszSize ≠ 0 then formPlace else formTop⟩
  unless (Contract.L0.slotValue D m D.root slot) == some v do throw "slotValue differs"
  let level := valueLevel D m D.root slot
  unless levelRoot D m (valueFuel D) level == root do throw "L0 levelRoot differs"
  match Reference.deserialize D enc with
  | .ok (v', size) =>
    unless v' == v do throw "Reference.deserialize value differs"
    unless size == img.size do throw s!"deserializeSize {size} differs from image {img.size}"
  | .error c => throw s!"Reference.deserialize refuses with {c}"
  match Reference.decode D enc with
  | .ok (v', size) =>
    unless v' == v do throw "Reference.decode (v0.1.0) value differs from EthLib"
    unless size == img.size do throw s!"decode size {size} differs from image {img.size}"
  | .error c => throw s!"Reference.decode (v0.1.0) refuses with {c}"

/-- `buildProofL0` on the canonical image of `v`, through `valueLevel` at the root slot. -/
def l0BuildProof (desc : ByteArray) (v : Value) (g : Nat) : Except String (Except Nat (List ByteArray)) := do
  let (arena0, _) := layoutArena desc []
  let D0 := descriptorAt (arenaMemory arena0) descBase
  let some img := topImage D0 D0.root v | throw "no image"
  let (arena, bases) := layoutArena desc [img.bytes]
  let m := arenaMemory arena
  let vb := bases.headD 0
  let D := descriptorAt m descBase
  let n := (D.node? D.root).getD default
  let slot : SlotRef := ⟨vb, vb, if n.sszSize ≠ 0 then formPlace else formTop⟩
  pure (buildProofL0 D m (valueLevel D m D.root slot) g true (2 ^ 64))

def runFile (path : System.FilePath) : IO Tally := do
  let data ← IO.FS.readBinFile path
  let parsed : Except String Tally := (do
    let magic ← takeBytes 8
    unless magic == "SSZVEC01".toUTF8 do throw "bad magic"
    let kind ← takeU64
    let nd ← takeU64
    let mut descs : Array ByteArray := #[]
    for _ in [0:nd] do descs := descs.push (← takeBlob)
    let nc ← takeU64
    let mut t : Tally := {}
    for _ in [0:nc] do
      let name := String.fromUTF8! (← takeBlob)
      let di ← if kind == 4 then pure 0 else takeU64
      let desc := descs[di]?.getD .empty
      let descType : Option Desc :=
        (descriptorAt (arenaMemory (layoutArena desc []).1) descBase).rootDesc
      match kind with
      | 1 =>
        let enc ← takeBlob
        let root ← takeBytes 32
        t := match staticCase desc enc root with
          | .ok () => t.check name true ""
          | .error why => t.check name false why
      | 2 =>
        let obj ← takeBlob
        let g ← takeU64
        let leaf ← takeBytes 32
        let count ← takeU64
        let mut branch : List ByteArray := []
        for _ in [0:count] do branch := branch ++ [← takeBytes 32]
        match descType with
        | none => t := t.check name false "no EthLib type"
        | some d =>
          match deserialize d obj with
          | .error e => t := t.check name false s!"deserialize refuses: {e.reason}"
          | .ok v =>
            let okBranch := EthLib.Serialization.Ssz.buildProof d v g == (Except.ok branch : Except Err (List ByteArray))
            let okLeaf := nodeRoot d v g == (Except.ok leaf : Except Err ByteArray)
            let okVerify := match EthLib.Serialization.Ssz.hashTreeRoot d v with
              | .ok r => Reference.verifyMerkleProof leaf branch g r == (Except.ok 1 : Except Nat Nat)
              | .error _ => false
            let okL0 := l0BuildProof desc v g == (Except.ok (Except.ok branch) : Except String (Except Nat (List ByteArray)))
            t := t.check name (okBranch && okLeaf && okVerify && okL0)
              s!"branch {okBranch} leaf {okLeaf} verify {okVerify} L0 walk {okL0}"
      | 3 =>
        let count ← takeU64
        let mut steps : List Nat := []
        for _ in [0:count] do steps := steps ++ [← takeU64]
        let status ← takeU64
        let index ← takeU64
        match descType with
        | none => t := t.check name false "no EthLib type"
        | some d =>
          let got := Reference.getGeneralizedIndex d steps
          let want : Except Nat Nat := if status == 0 then .ok index else .error status
          t := t.check name (got == want) s!"got {statusText got} want {status}"
      | 4 =>
        let leaf ← takeBytes 32
        let g ← takeU64
        let root ← takeBytes 32
        let count ← takeU64
        let mut branch : List ByteArray := []
        for _ in [0:count] do branch := branch ++ [← takeBytes 32]
        let status ← takeU64
        let valid ← takeU64
        let got := Reference.verifyMerkleProof leaf branch g root
        let want : Except Nat Nat := if status == 0 then .ok valid else .error status
        t := t.check name (got == want) s!"got {statusText got} want {status}"
      | 5 | 7 =>
        let enc ← takeBlob
        let status ← takeU64
        let (arena, _) := layoutArena desc []
        let D := descriptorAt (arenaMemory arena) descBase
        let got := Reference.decode D enc
        let diagnostic := if kind == 5 then
          let ethlib := match descType with
            | some d => match deserialize d enc with
              | .ok _ => "accepts" | .error e => e.reason
            | none => "no type"
          s!" (EthLib {ethlib})"
        else ""
        t := t.check name (statusText got == toString status)
          s!"got {statusText got} want {status}{diagnostic}"
      | 6 =>
        let obj ← takeBlob
        let g ← takeU64
        let status ← takeU64
        let count ← takeU64
        let mut branch : List ByteArray := []
        for _ in [0:count] do branch := branch ++ [← takeBytes 32]
        match descType with
        | none => t := t.check name false "no EthLib type"
        | some d =>
          match deserialize d obj with
          | .error e => t := t.check name false s!"deserialize refuses: {e.reason}"
          | .ok v =>
            let got := Reference.buildProof d v g true (2 ^ 64)
            let want : Except Nat (List ByteArray) := if status == 0 then .ok branch else .error status
            let l0 := l0BuildProof desc v g
            let okL0 := l0 == (Except.ok got : Except String (Except Nat (List ByteArray)))
            let l0Text := match l0 with | .ok r => statusText r | .error e => e
            t := t.check name (got == want && okL0) s!"got {statusText got} want {status} L0 walk {l0Text}"
      | _ => throw s!"unknown kind {kind}"
    pure t).run' ⟨data, 0⟩
  match parsed with
  | .ok t => pure t
  | .error e => pure { fail := 1, notes := #[s!"parse error: {e}"] }

def main (args : List String) : IO UInt32 := do
  let home := (← IO.getEnv "HOME").getD "."
  let dir : System.FilePath := args.headD (home ++ "/.cache/asm-ssz/vectors")
  let manifest := dir / "manifest.txt"
  unless ← manifest.pathExists do
    IO.eprintln s!"ssz-reference-vectors: {manifest} is missing; run tests/generator/run.sh {dir}"
    return 2
  let lines := (← IO.FS.readFile manifest).splitOn "\n" |>.filter (· ≠ "")
  let mut failed := 0
  let mut seen : List String := []
  for line in lines do
    let file := (line.splitOn " ").headD ""
    if seen.contains file then continue
    seen := seen ++ [file]
    let path := dir / file
    unless ← path.pathExists do
      IO.eprintln s!"{file}: missing"
      failed := failed + 1
      continue
    let t ← runFile path
    IO.println s!"{file}: {t.pass} passed, {t.fail} failed"
    for n in t.notes do IO.println s!"  {n}"
    failed := failed + t.fail
  IO.println s!"total failures: {failed}"
  return if failed == 0 then 0 else 1
