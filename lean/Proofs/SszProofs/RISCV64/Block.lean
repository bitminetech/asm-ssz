import SszProofs.RISCV64.Steps
import SszProofs.RISCV64.Bytes

/-! Running a straight-line block of listed asm-ssz instructions through
`runCall`, and the authority every block keeps. -/

namespace Ssz.RISCV64.Block

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt Kind nextDepth Event runCall)
open Ssz.RISCV64.Steps (runCall_local)
open Ssz.RISCV64.Bytes (Auth)

def runOps (ops : List Op) (s : CPU) : CPU := ops.foldl (fun s op => op.step s) s

def blockEvents : List Op → CPU → List Event
  | [], _ => []
  | op :: ops, s => (op.accesses s, op.kind, op.step s) :: blockEvents ops (op.step s)

/-- Every instruction of the block is listed at the current pc, is permitted
and neither calls nor returns. -/
def Ready (base : Addr) : List Op → CPU → Prop
  | [], _ => True
  | op :: ops, s => localAt (s.pc - base).toNat = some op ∧
      (op.accesses s).all (Access.permitted s.mem) = true ∧ op.kind = .plain ∧ Ready base ops (op.step s)

theorem runCall_block {base : Addr} (ops : List Op) {s : CPU} {d n : Nat} {r : CPU × List Event}
    (ready : Ready base ops s) (rest : runCall base (runOps ops s) d n = some r) :
    runCall base s d (ops.length + n) = some (r.1, blockEvents ops s ++ r.2) := by
  induction ops generalizing s with
  | nil => simpa [runOps, blockEvents] using rest
  | cons op ops ih =>
    obtain ⟨listed, allowed, plain, tail⟩ := ready
    rw [show (op :: ops).length + n = (ops.length + n) + 1 by simp; omega,
      runCall_local listed allowed]
    simp only [plain, nextDepth]
    rw [ih tail rest]
    simp [blockEvents, plain]

theorem Auth.step {m0 : Memory} {s : CPU} {op : Op} (h : Auth m0 s.mem)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : Auth m0 (op.step s).mem :=
  h.after (Ssz.RISCV64.SailRun.op_mem op s allowed)

theorem Auth.block {base : Addr} {m0 : Memory} (ops : List Op) : ∀ {s : CPU},
    Ready base ops s → Auth m0 s.mem → Auth m0 (runOps ops s).mem := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons op ops ih =>
    intro s ready h
    obtain ⟨_, allowed, _, tail⟩ := ready
    exact ih tail (Ssz.RISCV64.Block.Auth.step h allowed)

theorem Auth.image {base : Addr} {m0 : Memory} : ∀ {s out : CPU} {code : List Instruction},
    ImageExecution base s code out → PermittedPath base s code → Auth m0 s.mem → Auth m0 out.mem
  | _, _, [], .nil _, _, h => h
  | _, _, i :: _, .cons _ _ rest, .cons _ allowed tailPerms, h =>
    Auth.image rest tailPerms (h.after (Ssz.RISCV64.SailRun.instruction_mem i _
      (List.all_eq_true.mpr fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))))

theorem permitted_of_auth {m0 m : Memory} (h : Auth m0 m) (a : Access) (p : a.permitted m0 = true) :
    a.permitted m = true := by
  cases a with
  | fetch addr n =>
    simp only [Access.permitted, Bool.and_eq_true] at p ⊢
    exact ⟨p.1, by rw [Ssz.RISCV64.Bytes.canExec_of_auth h]; exact p.2⟩
  | read addr w =>
    simp only [Access.permitted, Bool.and_eq_true] at p ⊢
    exact ⟨p.1, h.read _ _ p.2⟩
  | write addr w =>
    simp only [Access.permitted, Bool.and_eq_true] at p ⊢
    exact ⟨p.1, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth h]; exact p.2⟩

/-- `Ready` with every permission checked against a fixed entry memory `m0`. -/
def ReadyFrom (base : Addr) (m0 : Memory) : List Op → CPU → Prop
  | [], _ => True
  | op :: ops, s => localAt (s.pc - base).toNat = some op ∧
      (op.accesses s).all (Access.permitted m0) = true ∧ op.kind = .plain ∧
      ReadyFrom base m0 ops (op.step s)

theorem ready_of {base : Addr} {m0 : Memory} : ∀ {ops : List Op} {s : CPU},
    Auth m0 s.mem → ReadyFrom base m0 ops s → Ready base ops s
  | [], _, _, _ => trivial
  | op :: _, s, h, ⟨listed, perms, plain, tail⟩ => by
    have allowed : (op.accesses s).all (Access.permitted s.mem) = true :=
      List.all_eq_true.mpr fun a ha => permitted_of_auth h a (List.all_eq_true.mp perms a ha)
    exact ⟨listed, allowed, plain, ready_of (Auth.step h allowed) tail⟩

end Ssz.RISCV64.Block
