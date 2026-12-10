import SszProofs.ARM64.ssz_decode_value.Refuse
import SszProofs.ARM64.ssz_decode_value.Step3
import SszProofs.Reference.CallSiteDecodeMeasure
import SszProofs.Reference.DecodeRequests

/-!
The instruction bound `stB` of `ssz_decode_value` on ARM64 and the split of `Body stB` into
one statement per path group, so that the groups can be proved apart.

- `stB m a = 2 ^ (72 × (rank m a + 1))`, a function of the rank only. Every loop of the
  routine runs fewer than 2^64 turns (its counter or pointer is one register), a turn makes
  at most one child call and at most one inner scan of fewer than 2^64 turns, and a child has
  a smaller rank, so its own bound is at most `2 ^ (72 × rank m a)`. Three loops of
  2^64 turns of at most `2 ^ (72 × rank m a + 1)` events each stay below `stB m a − 32`.
- The walk of the call: `kid m a` (the walk of the children, fuel `childFuel`), `st0 m a`
  (the cursor at entry, no stores), `wv_eq` (the verdict is one `decStep`).
- `Core e m a u evs`: what holds at every label of the body: the segment from the state
  after ENTER, `Ctx`, `Good`, X19 = ctx, X20 = node, X21 = cursor, the saved cursor at
  `S0 + 128`, `slot.p` at `S0 + 144`, `slot.form` at `S0 + 152`.
- `CurAt m a u st`: the cursor words are `st.pos` and `st.next` modulo 2^64 (the walk's
  `next` is a natural number that may pass 2^64 in measure mode; the routine holds it as a word),
  and in write mode the stores of `st` hold.
- The labels, each a continuation (`Done` from every state at the label that meets its
  condition): `J5276` (after the prologue), `J20` (6720, fixed vector), `J30` (6820, a part),
  `J31` (6904, a part that is not a container), `J50` (7764, a vector or list part),
  `J40` (7276, a container), `J288` (8300, accepted, before the nested size store).
- The groups: `PathPro` (ENTER and the prologue to 6524), `PathA` (the dispatch at 6524 and
  the fixed size leaf with its byte copy), `PathB` (ByteList and BitList), `PathC` (the
  fixed vector loop), `PathD` (the container part with its self call), `PathE` (lists of
  fixed elements, the offset table checks, the nested element loop), `PathF` (container
  pass 1, the span checks, the variable field bodies), `PathG` (label 288).
- `body_of_paths`, `equal_of_paths`: the groups give `Body stB` and the contract's `Equal`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.Reference (DState DecChild decWalk decStep decFinish nodeRec)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel valueFuel_eq)

/-! ## The instruction bound -/

/-- The instruction bound of a call: a function of its rank. -/
def stB (m : Bytes) (a : Args) : Nat := 2 ^ (72 * (rank m a + 1))

theorem stB_ge (m : Bytes) (a : Args) : 2 ^ 72 * 2 ^ (72 * rank m a) ≤ stB m a := by
  unfold stB
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stB_big (m : Bytes) (a : Args) : 2 ^ 72 ≤ stB m a := by
  have h := stB_ge m a
  have : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  calc 2 ^ 72 = 2 ^ 72 * 1 := by omega
    _ ≤ 2 ^ 72 * 2 ^ (72 * rank m a) := Nat.mul_le_mul_left _ this
    _ ≤ stB m a := h

/-- A child's bound is at most `2 ^ (72 × rank)` of its caller. -/
theorem stB_child {m m' : Bytes} {a a' : Args} (h : rank m' a' < rank m a) :
    stB m' a' ≤ 2 ^ (72 * rank m a) := by
  unfold stB
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ## The walk of the call -/

/-- The walk of the children of the call. -/
def kid (m : Bytes) (a : Args) : DecChild := decWalk (D m a) m (endAddr m a) (childFuel (D m a))

/-- The cursor at entry, no stores. -/
def st0 (m : Bytes) (a : Args) : DState := ⟨pos m a, next m a, []⟩

theorem wv_eq (m : Bytes) (a : Args) :
    wv m a = decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) := by
  unfold wv kid st0
  rw [valueFuel_eq]
  rfl

/-- The walk state of a part (labels 30, 31, 50: `st0`, or `st0` with `next := slot.p + value_fixed` for a
nested value that is not a container) has `next` below 2^64. -/
theorem part_next_lt {m : Bytes} {a : Args} (he : entry m a) {r b : Nat} {stp : DState}
    (hP : Ssz.Proofs.Reference.CallSite.DecodeRel.PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    stp.next < 2 ^ 64 := by
  rcases hP with ⟨hpl, hk, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact Ssz.Proofs.Reference.DecodeRequests.nest_fit m a he hpl (Or.inr hk)
  · exact Ssz.Proofs.Reference.DecodeEntry3.next_lt m a

/-- The node record of the call. -/
abbrev nd (m : Bytes) (a : Args) : Ssz.Layout.TypeNode := nodeRec (D m a) (nodeIndex m a)

/-! ## What holds at every label -/

/-- The facts of every label of the body, from the state after ENTER. -/
structure Core (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  x19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.node
  x21 : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor
  saved : ∀ k, k < 16 → u.mem.read8 (S0 e.state + 128#64 + BitVec.ofNat 64 k) =
    m (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k)
  slotP : u.mem.read64 (S0 e.state + 144#64) = BitVec.ofNat 64 (slotRef m a).p
  slotForm : u.mem.read64 (S0 e.state + 152#64) = BitVec.ofNat 64 (slotRef m a).form

/-- The cursor words are `st.pos` and `st.next % 2^64`, and in write mode the stores of `st` hold. -/
structure CurAt (m : Bytes) (a : Args) (u : State) (st : DState) : Prop where
  pos : Ssz.Layout.u64At (fun p => u.mem.read8 p) a.cursor = st.pos
  next : Ssz.Layout.u64At (fun p => u.mem.read8 p) (a.cursor + 8) = st.next % 2 ^ 64
  stores : writes m a = true → HoldsStores (fun p => u.mem.read8 p) st.writes

/-- The registers of a part (labels 30, 31, 50): X22 = the `PartRef` address `r`, X23 =
the base `b` of its offsets, X24 = the node's kind, X25 = the scope. -/
structure PartRegs (m : Bytes) (a : Args) (u : State) (r b : Nat) : Prop where
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)

/-! ## The labels as continuations -/

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- 6524, after the prologue: X22 = `slot.p`, X23 = `slot.b`, X9 = `slot.form`, X25 =
`slot.scope`, X24 = the node's kind; the cursor as at entry. -/
def J5276 : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 16 → u.pc = e.base + BitVec.ofNat 64 6524 →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p →
    u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b →
    u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind →
    CurAt m a u (st0 m a) → Done e m a stB

/-- 6720 (label 20), a fixed size vector in place; X10 = the node's `ssz_size`. -/
def J20 : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6720 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind = Ssz.Layout.kindVector →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize → CurAt m a u (st0 m a) → Done e m a stB

/-- 6820 (label 30), a part: `PartRef` at `r`, offsets from `b`, state `stp`. -/
def J30 : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6820 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

/-- 6904 (label 31), a part that is not a container. -/
def J31 : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6904 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ Ssz.Layout.kindContainer →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

/-- 7764 (label 50), a vector or list part. -/
def J50 : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 7764 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindByteList →
    (nd m a).kind ≠ Ssz.Layout.kindBitList →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

/-- 7276 (label 40), a container at `v` with state `stf`: X22 = `v`, X24 = the kind,
X25 = the scope. -/
def J40 : Prop :=
  ∀ u evs v stf, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 7276 →
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    CurAt m a u stf → Done e m a stB

/-- 8300 (label 288), accepted with state `st` before `decFinish`. -/
def J288 : Prop :=
  ∀ u evs st, Core e m a u evs → evs.length + 32 ≤ stB m a → u.pc = e.base + BitVec.ofNat 64 8300 →
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) →
    CurAt m a u st → Done e m a stB

end

/-! ## The path groups -/

/-- ENTER and the prologue (6448 to 6520) to the state at 5276. -/
def PathPro (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → J5276 stB e m a → Done e m a stB

/-- (a) The dispatch at 6524 and the fixed size leaf with its byte copy (label 10). -/
def PathA (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a →
    J20 stB e m a → J30 stB e m a → J40 stB e m a → J288 stB e m a → J5276 stB e m a

/-- (b) ByteList (label 31) and BitList (labels 33 to 36: zero scan, delimiter clear). -/
def PathB (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → J50 stB e m a → J288 stB e m a → J31 stB e m a

/-- (c) The fixed vector loop (label 20). -/
def PathC (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → J20 stB e m a

/-- (d) The container part with its self call (label 30). -/
def PathD (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J31 stB e m a → J288 stB e m a →
    J30 stB e m a

/-- (e) Lists of fixed elements, the offset table checks and the nested element loop
(labels 50 to 69). -/
def PathE (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → J50 stB e m a

/-- (f) Container pass 1, the span checks and the variable field bodies (labels 40 to 49). -/
def PathF (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → J40 stB e m a

/-- (f) Label 288: the nested size store, then label 289. -/
def PathG (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → J288 stB e m a

/-- All path groups. -/
structure Paths (stB : Bytes → Args → Nat) : Prop where
  pro : PathPro stB
  a : PathA stB
  b : PathB stB
  c : PathC stB
  d : PathD stB
  e : PathE stB
  f : PathF stB
  g : PathG stB

/-! ## Assembly -/

theorem body_of_paths {stB : Bytes → Args → Nat} (P : Paths stB) : Body stB := by
  intro e m a he adm ih
  have j288 := P.g e m a he adm
  have j50 := P.e e m a he adm ih j288
  have j31 := P.b e m a he adm j50 j288
  have j30 := P.d e m a he adm ih j31 j288
  have j20 := P.c e m a he adm ih j288
  have j40 := P.f e m a he adm ih j288
  exact P.pro e m a he adm (P.a e m a he adm j20 j30 j40 j288)

/-- The contract's `Equal` on ARM64 with the instruction bound `stB`, from the path groups. -/
theorem equal_of_paths (P : Paths stB) : spec.Equal .arm64 stB machine :=
  equal_of_body stB (body_of_paths P)

end Ssz.ARM64.ssz_decode_value
