import SszProofs.X86_64.ssz_decode_value.Code
import SszProofs.X86_64.LocalCall
import SszProofs.X86_64.MerkleRecBound
import SszProofs.Reference.DecodeWalkLink
import SszProofs.Reference.CallSiteDecodeBounds

/-! The machines of `ssz_decode_value` on x86-64 and the statement of the induction.

- `machine`: the contract's machine (stack bound `decodeStack .x86_64` = 4224).
- `walk`: the loop-level walk of the call (`decWalk` at `valueFuel`, from the entry's
  cursor, no stores yet). Irreducible: its numbers come from memory.
- `specW`: the contract with three changes, used by the induction only:
  * `writable` is `cursor` and, in write mode, exactly the bytes of the walk's stores
    (`writableW`), so a caller knows that a child changes no byte of the caller's
    earlier stores that the child does not store again;
  * `result` is stated through the walk (`resultW`): the walk's verdict, its cursor and,
    in write mode, `HoldsStores` of its stores; `DecodeEntry3.decodeValue_link_entry`
    turns it into the contract's `result`;
  * `stackBound` is the cumulative bound `boundW` = frames × 176 (`DecodeBounds.decStack`),
    which shrinks along the recursion (`DecodeBounds.stack_call`) and is at most 4224
    (`DecodeBounds.dv_stack_spec`).
- `machineW`: the machine of `specW` with machine bound `boundW`.
- `rank`: the measure of the recursion, `DecodeBounds.decRank`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Proofs.Reference.CallSite.DecodeBounds Ssz.Proofs.Reference.CallSite.Measure

def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- The walk of one call, from the entry's cursor with no stores. -/
@[irreducible] def walk (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
    ⟨pos m a, next m a, []⟩

theorem walk_eq (m : Bytes) (a : Args) : walk m a =
    decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      ⟨pos m a, next m a, []⟩ := by
  unfold walk; rfl

/-- `p` is a byte of one of the stores `ws`. -/
def InStores (ws : List (Nat × ByteArray)) (p : Address) : Prop := ∃ w ∈ ws, Within w.1 w.2.size p

/-- The write footprint of the induction: `cursor`, and in write mode the walk's stores. -/
def writableW (m : Bytes) (a : Args) (p : Address) : Prop :=
  Within a.cursor 16 p ∨ (writes m a = true ∧ ∃ st, walk m a = .ok st ∧ InStores st.writes p)

/-- The result of the induction, through the walk. -/
@[irreducible] def resultW (m : Bytes) (a : Args) (status : Nat) (m' : Bytes) : Prop :=
  match walk m a with
  | .ok st => status = Status.OK ∧ u64At m' a.cursor = st.pos ∧ u64At m' (a.cursor + 8) = st.next ∧
      (writes m a = true → Ssz.Proofs.Reference.DecodeWalk.HoldsStores m' st.writes)
  | .error c => status = c

/-- The value region, folded (its `if` on the slot form must not reach `whnf`). -/
@[irreducible] def InRegion (m : Bytes) (a : Args) (p : Address) : Prop := valueRegion m a p

/-- The read footprint of the induction: the contract's, and in write mode the value region
(so the stack region is apart from it: a child's slot in the caller's frame lies off the
region, `Setup.regionOffStack`). -/
def readableW (m : Bytes) (a : Args) (p : Address) : Prop :=
  readable m a p ∨ (writes m a = true ∧ InRegion m a p)

/-- The measure of the recursion: the frames of the call. -/
def rank (m : Bytes) (a : Args) : Nat := decRank (D m a) (nodeIndex m a) (slotRef m a)

/-- The cumulative stack bound of the induction. -/
def boundW (m : Bytes) (a : Args) : Nat :=
  decStack .x86_64 (levelsOf (D m a) (nodeIndex m a)) (extra (D m a) (nodeIndex m a) (slotRef m a))

theorem boundW_eq (m : Bytes) (a : Args) : boundW m a = rank m a * 176 := rfl

/-- The contract of the induction. -/
def specW : Ssz.Contract.Spec Args :=
  { spec with readable := readableW, writable := writableW, result := resultW, stackBound := fun _ => boundW }

/-- The x86-64 machine of the contract. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine dv args (spec.stackBound .x86_64) readable writable

/-- The machine of the induction. -/
def machineW : Ssz.Contract.Machine Args :=
  Machine.machine dv args boundW readableW writableW

theorem specW_readable : specW.readable = readableW := rfl
theorem specW_writable : specW.writable = writableW := rfl
theorem specW_state : specW.state = state := rfl
theorem specW_callees : specW.callees = ["ssz_decode_value"] := rfl
theorem specW_entry : specW.entry = entry := rfl

/-- The induction hypothesis: `EqualAt` of the induction at every entry of a smaller rank. -/
def IH (SB : Bytes → Args → Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ m' a', rank m' a' < rank m a → entry m' a' → LocalCall.EqualAt specW .x86_64 SB machineW m' a'

/-- An entry of the induction machine that meets the contract. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : entry m a
  adm : Admissible dv (args a) (readableW m a) (writableW m a) e m
  bound : e.bound = boundW m a

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writableW m a p else readableW m a p ∨ writableW m a p

/-- The only callee. -/
def CallOk (c : String) : Prop := c = "ssz_decode_value"

end Ssz.X86_64.ssz_decode_value
