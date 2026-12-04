import SszProofs.RISCV64.ssz_value_level.Core
import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.ssz_value_level.Listed
import SszProofs.RISCV64.Footprint
import SszProofs.RISCV64.ContractBridge
import SszReference.Contract.ssz_value_level
import SszReference.Reference.ValueLevelWalk
import SszProofs.Reference.ValueLevelWalk
import SszProofs.RISCV64.ssz_value_level.Cover

/-! The machine view of `ssz_value_level`: the argument list, the admissible entry,
the public values that fix the path (`Pub`), the `Level` as the RISC-V code computes
it with 64-bit arithmetic (`asmLevel`), and the load and store side conditions
(`ReadSafe`, `Safe`) that the machine proof takes from the entry. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference (levelDepth vlPrologue)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.MachineL (Admissible)

abbrev Bytes := Crypto.Baseline.Memory

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.level]

/-- The RISC-V stack bound of the contract: a leaf without a frame. -/
def bound : Nat := 0

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_value_level (args a) bound (readable m a) (writable m a) e m

/-- The footprint check of one access. -/
abbrev Q (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok bound e (readable m a) (writable m a)

/-- The public values that fix the path of the code, its accesses and its step count. -/
structure Pub where
  p : Nat
  form : Nat
  kind : Nat
  ssz : Nat
  chunks : Nat
  elem : Nat
  nodes : Nat
  eSsz : Nat
  eKind : Nat
  /-- The container's `length` (field count). -/
  len : Nat
  /-- The `Ctx` field table address. -/
  flds : Nat
  deriving DecidableEq

/-- The code reads the element node (labels 23 and 30, or a fixed-size vector). -/
def usesElem (form kind ssz : Nat) : Prop :=
  if form ≠ 0 then kind ≠ 9 ∧ kind ≠ 4 ∧ kind ≠ 6
  else if ssz = 0 then kind ≠ 9 ∧ kind ≠ 4 ∧ kind ≠ 6
  else kind = 7

instance (form kind ssz : Nat) : Decidable (usesElem form kind ssz) := by
  unfold usesElem; infer_instance

/-- The element node address as `NODE` computes it: `ctx.nodes + 72 × element`. -/
def eAddr (nodes elem : Nat) : Nat := nodes + 72 * elem

@[irreducible] def pubOf (m : Bytes) (a : Args) : Pub :=
  let form := slotForm m a.slot
  let kind := u64At m a.node
  let ssz := u64At m (a.node + 24)
  let elem := u64At m (a.node + 16)
  let nodes := ctxNodes m a.ctx
  let ea := eAddr nodes elem
  ⟨slotP m a.slot, form, kind, ssz, u64At m (a.node + 56), elem, nodes,
    if usesElem form kind ssz then u64At m (ea + 24) else 0,
    if usesElem form kind ssz then u64At m ea else 0, u64At m (a.node + 8), u64At m (a.ctx + 8)⟩

/-! ## The `Level` the code writes -/

/-- Label 50: `len` packed bytes at `addr`. -/
def pk (L : Level) (addr len : Nat) : Level :=
  { L with mode := 0, a := addr, b := len, count := (len + 31) % 2 ^ 64 / 32 }

/-- Label 40: the container value at `addr`, `cnt` fields, node `node`. -/
def fl (L : Level) (node cnt addr : Nat) : Level :=
  { L with mode := 3, count := cnt, a := node, b := addr }

/-- `SSZ_CHUNKS_SPINE`: the `chunks` of a progressive type. -/
def spineChunks : Nat := 2 ^ 64 - 1

/-- The address of the `flags` word of the last field record of a container node, as label 40
computes it (no 64-bit wrap: `Safe.spine` shows it). -/
def lastFlag (P : Pub) : Nat := P.flds + 32 * (P.elem + P.len - 1) + 24

/-- Label 40 of a progressive container: positions mode, `count` one past the last position,
the active fields mixin. -/
def sp (m : Bytes) (a : Args) (P : Pub) (L : Level) (addr : Nat) : Level :=
  { L with mode := 4, count := u64At m (lastFlag P) / 256 + 1, mixin := 2, a := a.node, b := addr }

/-- Label 40: the container value at `addr`, a progressive one or not. -/
def flx (m : Bytes) (a : Args) (P : Pub) (L : Level) (addr : Nat) : Level :=
  if P.chunks = spineChunks then sp m a P L addr else fl L a.node (u64At m (a.node + 8)) addr

/-- Label 30: `cnt` elements of the node at `ea` from `start`. -/
def el (m : Bytes) (P : Pub) (L : Level) (ea start cnt : Nat) : Level :=
  if P.eSsz = 0 then { L with mode := 2, count := cnt, a := ea, b := start, walkV := start }
  else if P.eKind ≤ 2 then pk L start (cnt * P.eSsz % 2 ^ 64)
  else { L with mode := 1, count := cnt, a := ea, b := start, c := u64At m (ea + 32) }

/-- Label 20: the `PartRef` at `r`, its offset from `bb`. -/
def pt (m : Bytes) (a : Args) (P : Pub) (L : Level) (r bb : Nat) : Level :=
  let start := (bb + u64At m r) % 2 ^ 64
  let cnt := u64At m (r + 8)
  let ea := eAddr P.nodes P.elem
  if P.kind = 9 then flx m a P L start
  else if P.kind = 4 then pk { L with length := cnt, mixin := 1 } start cnt
  else if P.kind = 6 then pk { L with length := cnt, mixin := 1 } start ((cnt + 7) % 2 ^ 64 / 8)
  else if P.kind = 8 then el m P { L with length := cnt, mixin := 1 } ea start cnt
  else el m P L ea start cnt

/-- The `Level` as the RISC-V code computes it from the public values `P`. -/
def asmLevel (m : Bytes) (a : Args) (P : Pub) : Level :=
  let L := vlPrologue (levelDepth P.chunks)
  let len := u64At m (a.node + 8)
  if P.form ≠ 0 then
    if P.kind = 9 then flx m a P L P.p else pt m a P L (P.p + 8) P.p
  else if P.ssz = 0 then pt m a P L P.p (slotB m a.slot)
  else if P.kind = 9 then flx m a P L P.p
  else if P.kind = 7 then el m P L (eAddr P.nodes P.elem) P.p len
  else pk L P.p P.ssz

/-! ## Side conditions of the loads -/

/-- A u64 that the code may load: aligned, below 2^64, readable, and apart from `level`. -/
structure ReadSafe (m : Bytes) (a : Args) (x : Nat) : Prop where
  al : x % 8 = 0
  fit : x + 8 ≤ 2 ^ 64
  rd : ∀ i < 8, readable m a (BitVec.ofNat 64 (x + i))
  ap : ∀ i < 8, ¬Within a.level levelSize (BitVec.ofNat 64 (x + i))

/-- Every load and store of the path of `P` meets its side conditions. -/
structure Safe (m : Bytes) (a : Args) (P : Pub) : Prop where
  slot0 : ReadSafe m a a.slot
  slot8 : ReadSafe m a (a.slot + 8)
  slot16 : ReadSafe m a (a.slot + 16)
  node0 : ReadSafe m a a.node
  node8 : ReadSafe m a (a.node + 8)
  node16 : ReadSafe m a (a.node + 16)
  node24 : ReadSafe m a (a.node + 24)
  node56 : ReadSafe m a (a.node + 56)
  ctx0 : ReadSafe m a a.ctx
  ctx8 : ReadSafe m a (a.ctx + 8)
  /-- A progressive container has a last field record, whose `flags` the code loads. -/
  spine : P.kind = 9 → P.chunks = spineChunks →
    1 ≤ P.elem + P.len ∧ lastFlag P + 8 ≤ 2 ^ 64 ∧ ReadSafe m a (lastFlag P)
  partN : P.form ≠ 0 → P.kind ≠ 9 → P.p + 24 ≤ 2 ^ 64 ∧ ReadSafe m a (P.p + 8) ∧ ReadSafe m a (P.p + 16)
  partP : P.form = 0 → P.ssz = 0 → ReadSafe m a P.p ∧ ReadSafe m a (P.p + 8)
  elem : usesElem P.form P.kind P.ssz → P.elem * 72 < 2 ^ 64 ∧
    ReadSafe m a (eAddr P.nodes P.elem) ∧ ReadSafe m a (eAddr P.nodes P.elem + 24) ∧
    ReadSafe m a (eAddr P.nodes P.elem + 32)
  lvA : a.level % 8 = 0
  lvF : a.level + levelSize ≤ 2 ^ 64

/-- The entry assumptions of one run with public values `P`. -/
structure Good (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  base : e.base = base
  ent : entry m a
  adm : Adm e m a
  pub : pubOf m a = P
  safe : Safe m a P

end Ssz.RISCV64.ssz_value_level
