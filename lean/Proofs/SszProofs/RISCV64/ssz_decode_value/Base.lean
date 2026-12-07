import SszProofs.RISCV64.ssz_decode_value.Spec
import SszProofs.RISCV64.ssz_decode_value.Listed
import SszProofs.RISCV64.ssz_encode_value.Run
import SszProofs.RISCV64.MerkleRecCall
import SszProofs.RISCV64.MerkleRecRun
import SszProofs.Reference.DecodeEntry3

/-! The parameters of one call of `ssz_decode_value` and the states of its run.

A proof of one call fixes `C : Call`: the stack bound `B`, the entry memory `m`, the
arguments `a` and the entry environment `e`. `Good C` holds the entry conditions, the
admissibility, the stack bounds and the induction hypothesis (`DecBelow` of the rank).

The run (image offsets; `ssz_decode_value` starts at 0x1180):
- 0x1180..0x1198 ENTER 96 (frame 192 bytes at `sp1 = sp − 192`);
- 0x1198..0x11c2 the setup (`Head`): s1 ctx, s2 node, s3 cursor, the cursor words at
  sp1+32 and sp1+40, s4 p, s5 b, t0 form, s7 scope, p at sp1+48, form at sp1+56, s6 kind;
- 0x11c2..: the body, one path per kind; it ends at 0x18a2 (label 288, accepted) or at
  0x18fe (label 280, refused, status in a0);
- 0x18a2..0x190a: label 288 (`decFinish`), 0x18fe..0x190a: label 280 (cursor restored);
- 0x190a..0x1924: LEAVE 96 and `ret`.

The walk of the call (`walkOf`) is `decFinish slot (inner C)`; the body proves the
`inner` verdict (`Body`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

local notation "ofN" => BitVec.ofNat 64

/-- The parameters of one call proof. -/
structure Call where
  B : Nat
  m : Bytes
  a : Args
  e : Env

/-- The entry `sp`. -/
def sp0 (C : Call) : Addr := C.e.cpu.reg 2

/-- `sp` in the body: below the 192-byte frame. -/
def sp1 (C : Call) : Addr := C.e.cpu.reg 2 + -(ofN 192)

/-- An entry of the call: the contract entry, the machine, the stack and the induction
hypothesis. -/
structure Good (C : Call) : Prop where
  ent : entry C.m C.a
  adm : AdmB C.B C.e C.m C.a
  hB : frameBytes * rank C.m C.a ≤ C.B
  hb : C.B ≤ bound
  /-- The tight bound: the call's stack use is at most `B`, the contract's `192 × rank`. -/
  hBt : C.B ≤ frameBytes * rank C.m C.a
  ihExact : DecBelowExact (rank C.m C.a)

theorem Good.ih {C : Call} (g : Good C) : DecBelow (rank C.m C.a) :=
  fun B m a hr he hb hu => (g.ihExact B m a hr he hb hu).1

/-- The footprint check of one access. -/
abbrev Q (C : Call) : Access → Prop := Footprint.Ok C.B C.e (readable C.m C.a) (writable C.m C.a)

/-! ## The walk -/

/-- The fuel of the child calls: `valueFuel D = childFuel D + 1`. -/
def childFuel (D : Descriptor) : Nat := 4 * D.nodesCount + 7

/-- The body of one `decStep` (all of it but `decFinish`). -/
def stepInner (D : Descriptor) (m : Crypto.Baseline.Memory) (child : DecChild) (e i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) : Except Nat DState :=
  let n := nodeRec D i
  if s.form ≠ formPlace then
    let st0 := { st with next := s.p + n.valueFixed }
    if n.kind = kindContainer then decFields D m child n s.p scope e st0
    else decPart D m child i n (s.p + 8) s.p scope e st0
  else if n.sszSize = 0 then decPart D m child i n s.p s.b scope e st
  else if n.kind = kindContainer then decFields D m child n s.p scope e st
  else if n.kind = kindVector then
    if scope ≠ n.sszSize then .error Status.SCOPE
    else
      let en := nodeRec D n.element
      decFixedEntries child n.element n.length s.p en.memSize s.b en.sszSize st
  else decLeaf m n s.p scope e st

theorem decStep_eq (D : Descriptor) (m : Crypto.Baseline.Memory) (child : DecChild) (e i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) : decStep D m child e i s scope st = decFinish s (stepInner D m child e i s scope st) := rfl

/-- The walk state at entry. -/
def st0 (C : Call) : DState := ⟨pos C.m C.a, next C.m C.a, []⟩

/-- The walk of the call, as `decodeValue_link_entry` states it. -/
def walkOf (C : Call) : Except Nat DState :=
  decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a) (slotRef C.m C.a)
    (scope C.m C.a) (st0 C)

/-- The body's verdict. Irreducible: it is an `if` on numbers read from memory. -/
@[irreducible] def inner (C : Call) : Except Nat DState :=
  stepInner (D C.m C.a) C.m (decWalk (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a))) (endAddr C.m C.a)
    (nodeIndex C.m C.a) (slotRef C.m C.a) (scope C.m C.a) (st0 C)

theorem inner_eq (C : Call) : inner C =
    stepInner (D C.m C.a) C.m (decWalk (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a))) (endAddr C.m C.a)
      (nodeIndex C.m C.a) (slotRef C.m C.a) (scope C.m C.a) (st0 C) := by
  unfold inner; rfl

theorem walkOf_eq (C : Call) : walkOf C = decFinish (slotRef C.m C.a) (inner C) := by
  rw [inner_eq]
  unfold walkOf
  rw [show valueFuel (D C.m C.a) = childFuel (D C.m C.a) + 1 from rfl,
    Ssz.Proofs.Reference.DecodeWalk.decWalk_succ]
  rfl

/-! ## The memory of the run -/

/-- The cursor address. -/
def cur (C : Call) : Addr := ofN C.a.cursor

/-- The frame of the body: every change is a stack byte or a writable byte, the saved
registers, and the four locals that labels 280 and 288 read. -/
structure Frm (C : Call) (mem : Memory) : Prop where
  chg : MerkleRec.Chg C.B C.e (writable C.m C.a) C.m mem
  saved : ∀ k < 11, mem.read64 (FrameMacros.slot (sp0 C) k) = C.e.cpu.reg (FrameMacros.savedReg k)
  pos0 : mem.read64 (sp1 C + ofN 32) = C.e.cpu.mem.read64 (cur C)
  next0 : mem.read64 (sp1 C + ofN 40) = C.e.cpu.mem.read64 (cur C + ofN 8)
  p0 : mem.read64 (sp1 C + ofN 48) = C.e.cpu.mem.read64 (ofN C.a.slot)
  form0 : mem.read64 (sp1 C + ofN 56) = C.e.cpu.mem.read64 (ofN C.a.slot + ofN 16)

/-- The cursor and the stores of a walk state: `cursor.pos`, `cursor.next`, and in write
mode every stored byte, each store below 2^64. -/
structure Cur (C : Call) (st : DState) (mem : Memory) : Prop where
  pos : mem.read64 (cur C) = ofN st.pos
  next : mem.read64 (cur C + ofN 8) = ofN st.next
  holds : writes C.m C.a = true → Ssz.Proofs.Reference.DecodeWalk.HoldsStores (fun p => mem.read8 p) st.writes
  /-- In write mode every store of the walk lies below 2^64 (so no store wraps onto another). -/
  fit : writes C.m C.a = true → ∀ x, 2 ^ 64 ≤ x → Ssz.Proofs.Reference.DecodeWalk.lastStore st.writes x = none
  /-- Outside the frame and cursor, the modeled stores account for every changed value byte. -/
  keep : writes C.m C.a = true → ∀ p, ¬Machine.stack C.B C.e p → ¬Within C.a.cursor 16 p →
    Ssz.Proofs.Reference.DecodeWalk.lastStore st.writes p.toNat = none → mem.read8 p = C.m p

/-- The registers every state of the body keeps: `sp`, s0, s11 (never written), s1 ctx,
s3 cursor. -/
def keep (C : Call) : List (Nat × Addr) :=
  [(2, sp1 C), (8, C.e.cpu.reg 8), (27, C.e.cpu.reg 27), (9, ofN C.a.ctx), (19, cur C)]

/-- The view at 0x11c2, after the setup. -/
def view0 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, C.e.cpu.mem.read64 (ofN C.a.slot)), (21, C.e.cpu.mem.read64 (ofN C.a.slot + ofN 8)),
    (5, C.e.cpu.mem.read64 (ofN C.a.slot + ofN 16)), (6, C.e.cpu.mem.read64 (cur C + ofN 8)),
    (23, C.e.cpu.mem.read64 (ofN C.a.slot + ofN 24)),
    (22, C.e.cpu.mem.read64 (ofN C.a.node))])

/-- The view at label 288 (0x18a2). -/
def viewOk (C : Call) : Regs := MerkleRec.regsOf (keep C)

/-- The view at label 280 (0x18fe): the status in a0. -/
def viewErr (C : Call) (c : Nat) : Regs := MerkleRec.regsOf (keep C ++ [(10, ofN c)])

/-- A run of the body from `N` to `N'` of at most `k` instructions: its accesses pass the
footprint check and it calls only `ssz_decode_value`. -/
def RunC (C : Call) (N : Nat) (R : Regs) (M : Memory → Prop) (N' : Nat) (R' : Regs) (M' : Memory → Prop)
    (k : Nat) : Prop :=
  ∃ A n cs, n ≤ k ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem N R M N' R' M' A n cs

/-- **The body**: from the state after the setup (memory `Frm` and the entry walk state),
the code reaches label 288 with the accepted inner walk state, or label 280 with the
refusal code (below 2^64: each path loads a literal code or a child's status), in at most `k`
instructions. Each path of the routine proves one case. -/
def Body (C : Call) (k : Nat) : Prop :=
  (∀ st, inner C = .ok st →
    RunC C 0x11c2 (view0 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 0x18a2 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C st mem) k) ∧
  (∀ c, inner C = .error c → c < 2 ^ 64 ∧
    RunC C 0x11c2 (view0 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 0x18fe (viewErr C c) (Frm C) k)

namespace RunC
variable {C : Call}

theorem trans {N N1 N2 : Nat} {R R1 R2 : Regs} {M M1 M2 : Memory → Prop} {k1 k2 : Nat}
    (h1 : RunC C N R M N1 R1 M1 k1) (h2 : RunC C N1 R1 M1 N2 R2 M2 k2) : RunC C N R M N2 R2 M2 (k1 + k2) := by
  obtain ⟨A1, n1, c1, l1, k1', q1, r1⟩ := h1
  obtain ⟨A2, n2, c2, l2, k2', q2, r2⟩ := h2
  refine ⟨A1 ++ A2, n1 + n2, c1 ++ c2, by omega, fun x hx => ?_, fun x hx => ?_, r1.trans r2⟩
  · rcases List.mem_append.mp hx with h | h
    · exact k1' x h
    · exact k2' x h
  · rcases List.mem_append.mp hx with h | h
    · exact q1 x h
    · exact q2 x h

theorem le {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {k k' : Nat} (h : RunC C N R M N' R' M' k)
    (hk : k ≤ k') : RunC C N R M N' R' M' k' := by
  obtain ⟨A, n, c, l, k1, q, r⟩ := h
  exact ⟨A, n, c, by omega, k1, q, r⟩

theorem mono {N N' : Nat} {R R1 R2 R0 : Regs} {M M1 M2 M0 : Memory → Prop} {k : Nat}
    (h : RunC C N R1 M1 N' R2 M2 k)
    (hR : ∀ x v, R1 x = some v → R x = some v) (hM : ∀ mem, M mem → M1 mem)
    (hR' : ∀ x v, R0 x = some v → R2 x = some v) (hM' : ∀ mem, M2 mem → M0 mem) :
    RunC C N R M N' R0 M0 k := by
  obtain ⟨A, n, c, l, k1, q, r⟩ := h
  exact ⟨A, n, c, l, k1, q, r.mono hR hM hR' hM'⟩

/-- A block with no call. -/
theorem ofRun {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {A : List Access} {n k : Nat}
    (h : Run C.e.base C.e.cpu.mem N R M N' R' M' A n []) (q : ∀ x ∈ A, Q C x) (hn : n ≤ k) :
    RunC C N R M N' R' M' k :=
  ⟨A, n, [], hn, fun x hx => by simp at hx, q, h⟩

end RunC

end Ssz.RISCV64.ssz_decode_value
