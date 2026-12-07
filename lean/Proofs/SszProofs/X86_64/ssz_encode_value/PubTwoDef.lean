import SszProofs.X86_64.ssz_encode_value.PubTwoPr

/-! Statements of the two-run pieces of `ssz_encode_value` (x86-64), by path.

A piece is a `Prop` `TwoX` about two runs (`Pr`): given a state of each run at the same
place of the code with the same public parameters, both runs reach the end states and the
two pieces have equal observations (`Two`: one length, the same data bytes in order, the same
callee names). Every other conclusion is the one-run conclusion of the same path at each run's
own memory (`m₁` for run 1, `m₂` for run 2). Public values of run 2 equal those of run 1
(`Pr.ndEq`, `Pr.slEq`, `Pr.outEq`, `Pr.W0Eq`, `Pr.body`, `Pr.part_same`, ...).

Pieces with a child call take `ChildPub m₁ a`: `PubAtN` at every entry of fewer levels.
The one-run induction hypothesis at every entry is `ihOne`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody PartAt ChildOk elemPre elemSlot InSpan)
set_option maxHeartbeats 4000000

/-- The one-run induction hypothesis holds at every entry (from `equal`'s induction). -/
theorem ihOne (m : Bytes) (a : Args) : IH stepB m a := by
  intro m' a' _ ent'
  exact (LocalCall.equal_iff specL .x86_64 stepB machineL).mp (equalL_of_body body_ok) m' a' ent'

/-- The two-run induction hypothesis at the entry `m a`: `PubAtN` at every entry of fewer levels. -/
def ChildPub (m : Bytes) (a : Args) : Prop :=
  ∀ m' a', Ssz.Contract.EncodeValue.entry m' a' → lv m' a' < lv m a → PubAtN m' a'

/-! ## End states of a pair -/

/-- Both runs at the end of a call: label 90 with the walk's bytes, or a refusal at label 280. -/
def Fin2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (t₁ t₂ : Cpu) : Prop :=
  DoneC e₁ m₁ a t₁ (encodeWalkC (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a)) ∧
  DoneC e₂ m₂ a t₂ (encodeWalkC (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a))

/-- Both runs at an open path with the same parameters: label 40 or label 70. -/
def Rest2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (t₁ t₂ : Cpu) : Prop :=
  (∃ v, AtFields e₁ m₁ a t₁ v ∧ AtFields e₂ m₂ a t₂ v ∧
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) ∨
  (∃ ee c A, AtVar e₁ m₁ a t₁ ee c (A % 2 ^ 64) ∧ AtVar e₂ m₂ a t₂ ee c (A % 2 ^ 64) ∧
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A ∧ (nodeRec (D m₁ a) ee).sszSize = 0)

/-- Both runs at the end or at an open path. -/
def FinRest2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (t₁ t₂ : Cpu) : Prop :=
  Fin2 e₁ e₂ m₁ m₂ a t₁ t₂ ∨ Rest2 e₁ e₂ m₁ m₂ a t₁ t₂

/-- The states the dispatch reaches in both runs (the six cases of `Setup.dispatch`). -/
def DispCases (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (t₁ t₂ : Cpu) : Prop :=
  ((sl m₁ a).form ≠ 0 ∧ (nd m₁ a).kind = kindContainer ∧
     AtFields e₁ m₁ a t₁ (sl m₁ a).p ∧ AtFields e₂ m₂ a t₂ (sl m₁ a).p) ∨
  ((sl m₁ a).form ≠ 0 ∧ (nd m₁ a).kind ≠ kindContainer ∧
     AtPart e₁ m₁ a t₁ ((sl m₁ a).p + 8) (sl m₁ a).p ∧ AtPart e₂ m₂ a t₂ ((sl m₁ a).p + 8) (sl m₁ a).p) ∨
  ((sl m₁ a).form = 0 ∧ (nd m₁ a).sszSize = 0 ∧
     AtPart e₁ m₁ a t₁ (sl m₁ a).p (sl m₁ a).b ∧ AtPart e₂ m₂ a t₂ (sl m₁ a).p (sl m₁ a).b) ∨
  ((sl m₁ a).form = 0 ∧ (nd m₁ a).sszSize ≠ 0 ∧ (nd m₁ a).kind = kindContainer ∧
     AtFields e₁ m₁ a t₁ (sl m₁ a).p ∧ AtFields e₂ m₂ a t₂ (sl m₁ a).p) ∨
  ((sl m₁ a).form = 0 ∧ (nd m₁ a).sszSize ≠ 0 ∧ (nd m₁ a).kind = kindVector ∧
     AtVec e₁ m₁ a t₁ (sl m₁ a).p ∧ AtVec e₂ m₂ a t₂ (sl m₁ a).p) ∨
  ((sl m₁ a).form = 0 ∧ (nd m₁ a).sszSize ≠ 0 ∧ (nd m₁ a).kind ≠ kindContainer ∧ (nd m₁ a).kind ≠ kindVector ∧
     AtLeaf e₁ m₁ a t₁ (sl m₁ a).p (nd m₁ a).sszSize ∧ AtLeaf e₂ m₂ a t₂ (sl m₁ a).p (nd m₁ a).sszSize)

/-- What the recursive call leaves in one run (`Setup.call_ret` without its bounds). -/
def CallOut (e : Env) (m : Bytes) (a : Args) (u f : Cpu) (J j : Nat) (t : SlotRef) (pre : ByteArray)
    (H : Nat → Prop) (cb : ByteArray) (ok : Bool) : Prop :=
  ChildOk (D m a) m j t cb ok ∧ (writes m a = true → ok = true) ∧ ((nodeRec (D m a) j).sszSize ≠ 0 → ok = true) ∧
  encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
  lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a ∧
  encodedLength (mcall e u J).read (cargs e m a j) = cb.size ∧ AfterRet e m a u f J ∧
  (ok = true → f.regs.get .rax = 0 ∧ OutH m a f.mem (pre ++ cb) H) ∧ (ok = false → f.regs.get .rax = nv 31)

/-! ## Local pieces -/

/-- The head and the dispatch (offsets 0 to 0x5b), from the entries. -/
def TwoDispatch : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a →
    ∃ t₁ t₂, Two e₁ e₂ e₁.cpu t₁ e₂.cpu t₂ ∧ DispCases e₁ e₂ m₁ m₂ a t₁ t₂

/-- `COPY_OUT` at a site `c`: `n` bytes at `S` (inside the value's span) are copied after `o`. -/
def TwoCopy : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (c : Nat), CopySite c →
    ∀ (u₁ u₂ : Cpu), Base e₁ m₁ a u₁ → Base e₂ m₂ a u₂ → u₁.rip = pcAt e₁.link c → u₂.rip = pcAt e₂.link c →
    ∀ (S n : Nat) (o : ByteArray), u₁.regs.get .rsi = nv S → u₂.regs.get .rsi = nv S →
      u₁.regs.get .rdx = nv n → u₂.regs.get .rdx = nv n → Out m₁ a u₁.mem o → Out m₂ a u₂.mem o →
      o.size + n ≤ encodedLength m₁ a →
      (∀ k < n, readable m₁ a (nv (S + k)) ∧ ¬Within a.cursor 8 (nv (S + k))) →
      (∀ k < n, slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) (nv (S + k))) → S + n ≤ 2 ^ 64 →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Base e₁ m₁ a t₁ ∧ Base e₂ m₂ a t₂ ∧
        t₁.rip = pcAt e₁.link (c + 24) ∧ t₂.rip = pcAt e₂.link (c + 24) ∧
        Out m₁ a t₁.mem (o ++ bytesAt m₁ S n) ∧ Out m₂ a t₂.mem (o ++ bytesAt m₂ S n) ∧
        (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → t₁.regs.get g = u₁.regs.get g) ∧
        (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → t₂.regs.get g = u₂.regs.get g) ∧
        (∀ d, d + 8 ≤ 144 → u64At t₁.mem.read (R e₁ - 136 + d) = u64At u₁.mem.read (R e₁ - 136 + d)) ∧
        (∀ d, d + 8 ≤ 144 → u64At t₂.mem.read (R e₂ - 136 + d) = u64At u₂.mem.read (R e₂ - 136 + d))

/-- A fixed-size leaf (offsets 0x5d to the jump to label 90). -/
def TwoLeaf : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a →
    (sl m₁ a).form = 0 → (nd m₁ a).sszSize ≠ 0 → (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind ≠ kindVector →
    ∀ (u₁ u₂ : Cpu), AtLeaf e₁ m₁ a u₁ (sl m₁ a).p (nd m₁ a).sszSize →
      AtLeaf e₂ m₂ a u₂ (sl m₁ a).p (nd m₁ a).sszSize →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Done e₁ m₁ a t₁ (W0 m₁ a) ∧ Done e₂ m₂ a t₂ (W0 m₂ a)

/-- A fixed-size vector, label 20 to label 60. -/
def TwoVec : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a →
    (sl m₁ a).form = 0 → (nd m₁ a).sszSize ≠ 0 → (nd m₁ a).kind ≠ kindContainer → (nd m₁ a).kind = kindVector →
    ∀ (u₁ u₂ : Cpu), AtVec e₁ m₁ a u₁ (sl m₁ a).p → AtVec e₂ m₂ a u₂ (sl m₁ a).p →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        At60 e₁ m₁ a t₁ (nd m₁ a).element (nd m₁ a).length (sl m₁ a).p ∧
        At60 e₂ m₂ a t₂ (nd m₁ a).element (nd m₁ a).length (sl m₁ a).p ∧
        encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems (nd m₁ a).element (nd m₁ a).length (sl m₁ a).p

/-- Label 30 up to the test of `Container` (`Setup.part_head`). -/
def TwoPartHead : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (r b : Nat),
    PartAt (slotRef m₁ a) (nd m₁ a) r b → ∀ (u₁ u₂ : Cpu), AtPart e₁ m₁ a u₁ r b → AtPart e₂ m₂ a u₂ r b →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ AtP e₁ m₁ a t₁ 194 r b ∧ AtP e₂ m₂ a t₂ 194 r b ∧
        Cc.ne.eval t₁.flags = !decide (nv (nd m₁ a).kind = 9#64) ∧
        Cc.ne.eval t₂.flags = !decide (nv (nd m₁ a).kind = 9#64)

/-- Label 30 after the read of the `PartRef` (`Setup.part_kinds`). -/
def TwoPartKinds : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (r b : Nat),
    PartAt (slotRef m₁ a) (nd m₁ a) r b → ∀ (u₁ u₂ : Cpu), AtP e₁ m₁ a u₁ 194 r b → AtP e₂ m₂ a u₂ 194 r b →
      Cc.ne.eval u₁.flags = !decide (nv (nd m₁ a).kind = 9#64) →
      Cc.ne.eval u₂.flags = !decide (nv (nd m₁ a).kind = 9#64) →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        ((nd m₁ a).kind = kindContainer ∧
           AtFields e₁ m₁ a t₁ (b + partOffset m₁ r) ∧ AtFields e₂ m₂ a t₂ (b + partOffset m₁ r) ∨
         (nd m₁ a).kind = kindByteList ∧ Done e₁ m₁ a t₁ (W0 m₁ a) ∧ Done e₂ m₂ a t₂ (W0 m₂ a) ∨
         (nd m₁ a).kind = kindBitList ∧ AtP e₁ m₁ a t₁ 248 r b ∧ AtP e₂ m₂ a t₂ 248 r b ∨
         (nd m₁ a).kind ≠ kindContainer ∧ (nd m₁ a).kind ≠ kindByteList ∧ (nd m₁ a).kind ≠ kindBitList ∧
           At60 e₁ m₁ a t₁ (nd m₁ a).element (partCount m₁ r) ((b + partOffset m₁ r) % 2 ^ 64) ∧
           At60 e₂ m₂ a t₂ (nd m₁ a).element (partCount m₁ r) ((b + partOffset m₁ r) % 2 ^ 64))

/-- A `BitList` part from offset 0xf8 to label 90 (`Setup.bits_run`). -/
def TwoBits : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (r b : Nat),
    PartAt (slotRef m₁ a) (nd m₁ a) r b → (nd m₁ a).kind = kindBitList →
    ∀ (u₁ u₂ : Cpu), AtP e₁ m₁ a u₁ 248 r b → AtP e₂ m₂ a u₂ 248 r b →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Done e₁ m₁ a t₁ (W0 m₁ a) ∧ Done e₂ m₂ a t₂ (W0 m₂ a)

/-- The tests of label 60 (`Setup.at60`). -/
def TwoAt60 : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (ee c A : Nat),
    ee < (D m₁ a).nodesCount → ∀ (u₁ u₂ : Cpu), At60 e₁ m₁ a u₁ ee c A → At60 e₂ m₂ a u₂ ee c A →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        ((nodeRec (D m₁ a) ee).sszSize = 0 ∧ AtVar e₁ m₁ a t₁ ee c A ∧ AtVar e₂ m₂ a t₂ ee c A ∨
         (nodeRec (D m₁ a) ee).sszSize ≠ 0 ∧ (nodeRec (D m₁ a) ee).kind ≤ kindBoolean ∧
           AtBasic e₁ m₁ a t₁ (nodeRec (D m₁ a) ee).sszSize c A ∧
           AtBasic e₂ m₂ a t₂ (nodeRec (D m₁ a) ee).sszSize c A ∨
         (nodeRec (D m₁ a) ee).sszSize ≠ 0 ∧ ¬(nodeRec (D m₁ a) ee).kind ≤ kindBoolean ∧
           LoopE e₁ m₁ a t₁ ee c A 0 ∧ LoopE e₂ m₂ a t₂ ee c A 0)

/-- Basic elements: their `c × sz` bytes as they are (`Setup.basic_run`). -/
def TwoBasic : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (ee c A : Nat),
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A →
    (nodeRec (D m₁ a) ee).sszSize ≠ 0 → (nodeRec (D m₁ a) ee).kind ≤ kindBoolean →
    ∀ (u₁ u₂ : Cpu), AtBasic e₁ m₁ a u₁ (nodeRec (D m₁ a) ee).sszSize c A →
      AtBasic e₂ m₂ a u₂ (nodeRec (D m₁ a) ee).sszSize c A →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Done e₁ m₁ a t₁ (W0 m₁ a) ∧ Done e₂ m₂ a t₂ (W0 m₂ a)

/-! ## The recursive call -/

/-- One recursive call at a `SER_CALL` site (`Setup.call_ret`): the callee runs have the same
trace by `ChildPub`; both runs get the same child bytes `cb` and verdict `ok`. -/
def TwoCall : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ChildPub m₁ a →
    ∀ (u₁ u₂ : Cpu) (J j : Nat) (t : SlotRef) (pre : ByteArray) (H : Nat → Prop), CallSite J →
      AtCall e₁ m₁ a u₁ J j t pre H → AtCall e₂ m₂ a u₂ J j t pre H → PCall m₁ a j t pre → PCall m₂ a j t pre →
      ∃ f₁ f₂ cb ok, Two e₁ e₂ u₁ f₁ u₂ f₂ ∧ CallOut e₁ m₁ a u₁ f₁ J j t pre H cb ok ∧
        CallOut e₂ m₂ a u₂ f₂ J j t pre H cb ok

/-! ## Loops with calls -/

/-- The exit of the element loop: all `c` elements done (`Setup.elem_exit`). -/
def TwoElemExit : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ∀ (ee c A : Nat) (u₁ u₂ : Cpu),
    LoopE e₁ m₁ a u₁ ee c A c → LoopE e₂ m₂ a u₂ ee c A c →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        Done e₁ m₁ a t₁ (elemPre (D m₁ a) (cw m₁ a) ee A c .empty) ∧
        Done e₂ m₂ a t₂ (elemPre (D m₂ a) (cw m₂ a) ee A c .empty)

/-- Composite fixed-size elements, from the loop at element `k` to label 90 (`Setup.elem_loop`). -/
def TwoElemLoop : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ChildPub m₁ a → ∀ (ee c A : Nat),
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A →
    (nodeRec (D m₁ a) ee).sszSize ≠ 0 → ¬(nodeRec (D m₁ a) ee).kind ≤ kindBoolean →
    ee < (D m₁ a).nodesCount → (∀ k ≤ c, A + k * (nodeRec (D m₁ a) ee).memSize < 2 ^ 64) →
    ∀ (k : Nat) (u₁ u₂ : Cpu), LoopE e₁ m₁ a u₁ ee c A k → LoopE e₂ m₂ a u₂ ee c A k →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        Done e₁ m₁ a t₁ (elemPre (D m₁ a) (cw m₁ a) ee A c .empty) ∧
        Done e₂ m₂ a t₂ (elemPre (D m₂ a) (cw m₂ a) ee A c .empty)

/-- A container, label 40 to label 90 or label 280: pass 1, pass 2, accept and refuse
(`Setup.fields_run`). -/
def TwoFields : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ChildPub m₁ a → ∀ (v : Nat),
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v →
    ∀ (u₁ u₂ : Cpu), AtFields e₁ m₁ a u₁ v → AtFields e₂ m₂ a u₂ v →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Fin2 e₁ e₂ m₁ m₂ a t₁ t₂

/-- Variable-size elements, label 70 to label 90 or label 280, accept and refuse
(`Setup.var_run`). -/
def TwoVarRun : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → ChildPub m₁ a → ∀ (ee c A : Nat),
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A →
    (nodeRec (D m₁ a) ee).sszSize = 0 →
    ∀ (u₁ u₂ : Cpu), AtVar e₁ m₁ a u₁ ee c (A % 2 ^ 64) → AtVar e₂ m₂ a u₂ ee c (A % 2 ^ 64) →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Fin2 e₁ e₂ m₁ m₂ a t₁ t₂

end Ssz.X86_64.ssz_encode_value
