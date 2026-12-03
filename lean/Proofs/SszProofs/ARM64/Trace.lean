import SszProofs.ARM64.Machine
import Proofs.ARM64.ImportedAccess
import Proofs.ARM64.ImportedHeaderPadding

/-!
The access trace of one call under the imported model.

The imported model keeps no access log. `mkEvent` records, for each executed
instruction, its address, the lowest stack address it reaches, its data
accesses and its call target, computed from the decoded instruction and the
state before it:

- data accesses of an asm-ssz instruction are asm-crypto's `dataAccesses`
  (the addresses and widths of the imported LDR, STR, LDP and STP
  definitions; the permitted asm-ssz classes have no other memory access);
- a BL to `crypto_sha256` records the footprint of asm-crypto's checked
  theorem (`permissionReadFootprint`, `permissionWriteFootprint`): the
  24-byte header and used payload of the input ByteList, the image, the
  416-byte callee stack, and the 32-byte digest. The callee's own
  instructions are executed and counted, and the projection attributes
  their accesses to this footprint.

`DWalk base sha d s t evs` is the rest of a call from `s` at call depth `d`:
steps of the imported semantics, where each BL or BLR adds one level and each
RET removes one, up to the RET at depth 0, which ends the call. The return
address plays no part, so a call may return into asm-ssz code (a local call)
or to the same address as an outer call (recursion).
`Walk base sha ret s t evs` is a whole call (`DWalk` at depth 0) that ends at
`ret`.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

/-- One executed instruction, as the contract trace sees it. -/
structure Event where
  pc : BitVec 64
  low : BitVec 64
  accesses : List DataAccess
  target : Option (BitVec 64)
  deriving DecidableEq

/-- The checked footprint of one `crypto_sha256` call from state `s` (asm-crypto
`permissionReadFootprint` and `permissionWriteFootprint`). -/
def shaFootprint (sha : BitVec 64) (s : State) : List DataAccess :=
  [⟨false, s.readReg64 .x0, 24⟩,
   ⟨false, inputPayload s, (s.mem.read64 (s.readReg64 .x0 + 16#64)).toNat⟩,
   ⟨false, sha, 896⟩,
   ⟨false, entryStack s, 416⟩, ⟨true, entryStack s, 416⟩,
   ⟨true, s.readReg64 .x1, 32⟩]

def accessesOf (sha : BitVec 64) (i : Instr) (s : State) : List DataAccess :=
  match i with
  | .bl off => if s.pc + off = sha then shaFootprint sha s else []
  | _ => dataAccesses i s

def lowOf (sha : BitVec 64) (i : Instr) (s : State) : BitVec 64 :=
  match i with
  | .bl off => if s.pc + off = sha then entryStack s else s.sp
  | _ => s.sp

def targetOf (i : Instr) (s : State) : Option (BitVec 64) :=
  match i with
  | .bl off => some (s.pc + off)
  | _ => none

def mkEvent (sha : BitVec 64) (i : Instr) (s : State) : Event :=
  ⟨s.pc, lowOf sha i s, accessesOf sha i s, targetOf i s⟩

/-- `BL` and `BLR`: a call, one level deeper. -/
def callInstr : Instr → Bool
  | .bl _ => true
  | .blr _ => true
  | _ => false

def retInstr : Instr → Bool
  | .ret _ => true
  | _ => false

/-- The call depth after one instruction at depth `d`: a call adds one level, a
RET removes one. -/
def depthAfter (i : Instr) (d : Nat) : Nat :=
  if callInstr i = true then d + 1 else if retInstr i = true then d - 1 else d

theorem depthAfter_flat {i : Instr} (d : Nat) (nr : retInstr i = false) (nc : callInstr i = false) :
    depthAfter i d = d := by
  simp [depthAfter, nr, nc]

theorem depthAfter_call {i : Instr} (d : Nat) (c : callInstr i = true) : depthAfter i d = d + 1 := by
  simp [depthAfter, c]

theorem depthAfter_ret {i : Instr} (d : Nat) (r : retInstr i = true) : depthAfter i d = d - 1 := by
  have : callInstr i = false := by cases i <;> simp_all [retInstr, callInstr]
  simp [depthAfter, r, this]

/-- Depth is relative: `k` extra levels below shift every step alike, unless the
step is the RET that ends the call. -/
theorem depthAfter_shift (i : Instr) (d k : Nat) (inner : ¬(retInstr i = true ∧ d = 0)) :
    depthAfter i (d + k) = depthAfter i d + k := by
  unfold depthAfter
  by_cases c : callInstr i = true
  · simp only [c, if_true]; omega
  · by_cases r : retInstr i = true
    · simp only [c, r, if_true]
      have : d ≠ 0 := fun h => inner ⟨r, h⟩
      simp only [Bool.false_eq_true, if_false]; omega
    · simp only [c, r, Bool.false_eq_true, if_false]

/-- The rest of a call from `s` at call depth `d`, up to the RET at depth 0. -/
inductive DWalk (base sha : BitVec 64) : Nat → State → State → List Event → Prop
  | last {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : (program base sha).fetchMem s.mem s.pc = some i) (isret : retInstr i = true)
      (alive : ((program base sha).evalInst i s).status = .Running) :
      DWalk base sha 0 s ((program base sha).evalInst i s) [mkEvent sha i s]
  | step {d : Nat} {s t : State} {i : Instr} {evs : List Event} (running : s.status = .Running)
      (fetched : (program base sha).fetchMem s.mem s.pc = some i)
      (inner : ¬(retInstr i = true ∧ d = 0))
      (rest : DWalk base sha (depthAfter i d) ((program base sha).evalInst i s) t evs) :
      DWalk base sha d s t (mkEvent sha i s :: evs)

theorem DWalk.unique {base sha : BitVec 64} {d : Nat} {s t t' : State} {evs evs' : List Event}
    (a : DWalk base sha d s t evs) (b : DWalk base sha d s t' evs') : t = t' ∧ evs = evs' := by
  induction a generalizing t' evs' with
  | last running fetched isret alive =>
    cases b with
    | last _ fetched' _ _ =>
      rw [fetched] at fetched'; cases fetched'; exact ⟨rfl, rfl⟩
    | step _ fetched' inner _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
  | step running fetched inner rest ih =>
    cases b with
    | last _ fetched' isret _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
    | step _ fetched' _ rest' =>
      rw [fetched] at fetched'; cases fetched'
      obtain ⟨h1, h2⟩ := ih rest'
      exact ⟨h1, by rw [h2]⟩

/-- A call ends in a running state. -/
theorem DWalk.alive {base sha : BitVec 64} {d : Nat} {s t : State} {evs : List Event}
    (w : DWalk base sha d s t evs) : t.status = .Running := by
  induction w with
  | last _ _ _ alive => exact alive
  | step _ _ _ _ ih => exact ih

/-- Each event of a call is one step of the imported relation. -/
theorem DWalk.run {base sha : BitVec 64} {d : Nat} {s t : State} {evs : List Event}
    (w : DWalk base sha d s t evs) : Run (program base sha) evs.length s t := by
  induction w with
  | last running fetched _ _ => exact .single (.exec running fetched)
  | step running fetched _ _ ih => exact .step (.exec running fetched) ih

/-- A whole call from `s` that returns to `ret`. -/
def Walk (base sha ret : BitVec 64) (s t : State) (evs : List Event) : Prop :=
  DWalk base sha 0 s t evs ∧ t.pc = ret

/-- The final RET of a call that returns to `ret`. -/
theorem Walk.last {base sha ret : BitVec 64} {s : State} {i : Instr} (running : s.status = .Running)
    (fetched : (program base sha).fetchMem s.mem s.pc = some i) (isret : retInstr i = true)
    (back : ((program base sha).evalInst i s).pc = ret)
    (alive : ((program base sha).evalInst i s).status = .Running) :
    Walk base sha ret s ((program base sha).evalInst i s) [mkEvent sha i s] :=
  ⟨.last running fetched isret alive, back⟩

theorem Walk.unique {base sha ret : BitVec 64} {s t t' : State} {evs evs' : List Event}
    (a : Walk base sha ret s t evs) (b : Walk base sha ret s t' evs') : t = t' ∧ evs = evs' :=
  a.1.unique b.1

theorem Walk.alive {base sha ret : BitVec 64} {s t : State} {evs : List Event}
    (w : Walk base sha ret s t evs) : t.status = .Running := w.1.alive

theorem Walk.back {base sha ret : BitVec 64} {s t : State} {evs : List Event}
    (w : Walk base sha ret s t evs) : t.pc = ret := w.2

theorem Walk.run {base sha ret : BitVec 64} {s t : State} {evs : List Event}
    (w : Walk base sha ret s t evs) : Run (program base sha) evs.length s t := w.1.run

/-! ## Segments -/

/-- A segment from `s` at depth `d` to `u` at depth `d'`: any rest of the call
from `u` at depth `d'` continues it. -/
def DSeg (base sha : BitVec 64) (d d' : Nat) (s u : State) (evs : List Event) : Prop :=
  ∀ t rest, DWalk base sha d' u t rest → DWalk base sha d s t (evs ++ rest)

theorem DSeg.nil {base sha : BitVec 64} (d : Nat) (s : State) : DSeg base sha d d s s [] := fun _ _ w => w

theorem DSeg.trans {base sha : BitVec 64} {d d' d'' : Nat} {s u v : State} {a b : List Event}
    (one : DSeg base sha d d' s u a) (two : DSeg base sha d' d'' u v b) : DSeg base sha d d'' s v (a ++ b) := by
  intro t rest w
  rw [List.append_assoc]
  exact one t _ (two t rest w)

/-- One step that is not the RET ending the call. -/
theorem DSeg.cons {base sha : BitVec 64} {d d' : Nat} {s : State} {i : Instr} {u : State} {evs : List Event}
    (running : s.status = .Running) (fetched : (program base sha).fetchMem s.mem s.pc = some i)
    (inner : ¬(retInstr i = true ∧ d = 0))
    (rest : DSeg base sha (depthAfter i d) d' ((program base sha).evalInst i s) u evs) :
    DSeg base sha d d' s u (mkEvent sha i s :: evs) :=
  fun t r w => .step running fetched inner (rest t r w)

/-- A walk at depth `d` is a segment `k` levels further down: from depth
`d + k + 1` to depth `k`. In particular a whole call (`d = 0`) is a segment from
the callee's entry at depth `k + 1` back to the caller's depth `k`. -/
theorem DWalk.dseg {base sha : BitVec 64} {d : Nat} {s f : State} {evs : List Event}
    (w : DWalk base sha d s f evs) (k : Nat) : DSeg base sha (d + k + 1) k s f evs := by
  induction w with
  | @last s i running fetched isret alive =>
    intro t rest w'
    refine DWalk.step running fetched (fun h => by omega) ?_
    rw [depthAfter_ret _ isret, show 0 + k + 1 - 1 = k by omega]
    exact w'
  | @step d s t i evs running fetched inner rest ih =>
    intro t' rest' w'
    refine DWalk.step running fetched (fun h => by omega) ?_
    rw [show d + k + 1 = d + (k + 1) by omega, depthAfter_shift i d (k + 1) inner,
      show depthAfter i d + (k + 1) = depthAfter i d + k + 1 by omega]
    exact ih t' rest' w'

/-- A flat segment from `s` to `u` with events `evs`: it neither ends the call
nor changes the call depth, so it continues any rest of the call at any depth.
`ret` names the caller's return address; it plays no part. -/
def Seg (_base _sha _ret : BitVec 64) (s u : State) (evs : List Event) : Prop :=
  ∀ d t rest, DWalk _base _sha d u t rest → DWalk _base _sha d s t (evs ++ rest)

theorem Seg.nil {base sha ret : BitVec 64} (s : State) : Seg base sha ret s s [] := fun _ _ _ w => w

theorem Seg.trans {base sha ret : BitVec 64} {s u v : State} {a b : List Event}
    (one : Seg base sha ret s u a) (two : Seg base sha ret u v b) : Seg base sha ret s v (a ++ b) := by
  intro d t rest w
  rw [List.append_assoc]
  exact one d t _ (two d t rest w)

/-- A flat segment at depth `d`. -/
theorem Seg.dseg {base sha ret : BitVec 64} {s u : State} {evs : List Event}
    (h : Seg base sha ret s u evs) (d : Nat) : DSeg base sha d d s u evs := h d

/-- A flat segment continues a whole call that returns to `ret`. -/
theorem Seg.walk {base sha ret : BitVec 64} {s u t : State} {evs rest : List Event}
    (h : Seg base sha ret s u evs) (w : Walk base sha ret u t rest) : Walk base sha ret s t (evs ++ rest) :=
  ⟨h 0 t rest w.1, w.2⟩

/-- The rest of a callee, from its entry one level below the caller to its
final RET: a segment from depth `k + 1` to depth `k` for every caller depth `k`. -/
def RetSeg (base sha : BitVec 64) (s u : State) (evs : List Event) : Prop :=
  ∀ k, DSeg base sha (k + 1) k s u evs

/-- A whole call is the rest of a callee. -/
theorem DWalk.retSeg {base sha : BitVec 64} {s f : State} {evs : List Event}
    (w : DWalk base sha 0 s f evs) : RetSeg base sha s f evs := by
  intro k
  have h := w.dseg k
  rw [Nat.zero_add] at h
  exact h

/-- A call instruction followed by the rest of its callee is flat. -/
theorem Seg.call {base sha ret : BitVec 64} {s : State} {i : Instr} {u : State} {evs : List Event}
    (running : s.status = .Running) (fetched : (program base sha).fetchMem s.mem s.pc = some i)
    (isCall : callInstr i = true) (callee : RetSeg base sha ((program base sha).evalInst i s) u evs) :
    Seg base sha ret s u (mkEvent sha i s :: evs) := by
  intro d t rest w
  have notRet : retInstr i = false := by cases i <;> simp_all [callInstr, retInstr]
  refine DWalk.step running fetched (by rw [notRet]; simp) ?_
  rw [depthAfter_call d isCall]
  exact callee d t rest w

/-- One step that neither calls nor returns. -/
theorem Seg.cons {base sha ret : BitVec 64} {s : State} {i : Instr} {u : State} {evs : List Event}
    (running : s.status = .Running) (fetched : (program base sha).fetchMem s.mem s.pc = some i)
    (notRet : retInstr i = false) (notCall : callInstr i = false)
    (rest : Seg base sha ret ((program base sha).evalInst i s) u evs) :
    Seg base sha ret s u (mkEvent sha i s :: evs) :=
  fun d t r w => .step running fetched (by rw [notRet]; simp)
    (by rw [depthAfter_flat d notRet notCall]; exact rest d t r w)

/-- A segment closed by the final RET. -/
theorem Seg.close {base sha ret : BitVec 64} {s u : State} {evs : List Event} {i : Instr}
    (seg : Seg base sha ret s u evs) (running : u.status = .Running)
    (fetched : (program base sha).fetchMem u.mem u.pc = some i) (isret : retInstr i = true)
    (back : ((program base sha).evalInst i u).pc = ret)
    (alive : ((program base sha).evalInst i u).status = .Running) :
    Walk base sha ret s ((program base sha).evalInst i u) (evs ++ [mkEvent sha i u]) :=
  seg.walk (Walk.last running fetched isret back alive)

/-- One step at a plain instruction of the loaded image that neither calls nor
returns. -/
theorem seg_plain {base sha ret : BitVec 64} {s : State} {o : Nat} {i : Instr} {u : State} {evs : List Event}
    (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 o) (aligned : o % 4 = 0) (inText : o < textBytes)
    (plain : relocations.any (·.offset == o) = false) (decoded : instrAt o = some i)
    (notRet : retInstr i = false)
    (rest : Seg base sha ret ((program base sha).evalInst i s) u evs)
    (notCall : callInstr i = false := by first | rfl | decide) :
    Seg base sha ret s u (mkEvent sha i s :: evs) := by
  have fetched : (program base sha).fetchMem s.mem s.pc = some i := by
    rw [pc]
    exact loaded_fetch_of_fetch linked.library ((fetch_plain base sha o aligned inText plain).trans decoded)
  exact Seg.cons running fetched notRet notCall rest

end Ssz.ARM64
