import SszProofs.RISCV64.Block
import SszProofs.RISCV64.Machine
import Proofs.RISCV64.CallResults

/-! Straight segments of a `runCall` run, composed by transitivity.

`Seg base m0 s d t d' acc n cs`: from `s` at call depth `d` the run reaches `t` at
depth `d'` after `n` instructions whose accesses, in order, are `acc` and whose
calls are `cs`; and `t` keeps the authority of the entry memory `m0`. A segment
is a prefix of every run from `t`. `Done` is a run that returns at depth 0.

One lemma per instruction form gives a segment with an opaque end state and a
few explicit facts about it, so no proof term holds a long chain of states. -/

namespace Ssz.RISCV64.Seg

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt Kind nextDepth Event runCall shaBase routineBase)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Steps (runCall_local)
open Ssz.RISCV64.SailRun (Placed imageSpan)

structure Seg (base : Addr) (m0 : Memory) (s : CPU) (d : Nat) (t : CPU) (d' : Nat)
    (acc : List Access) (n : Nat) (cs : List String) : Prop where
  run : ∀ fuel r, runCall base t d' fuel = some r → ∃ evs : List Event,
    runCall base s d (n + fuel) = some (r.1, evs ++ r.2) ∧ evs.flatMap (·.1) = acc ∧
      evs.length = n ∧ Machine.calls base evs = cs
  auth : Auth m0 t.mem

/-- A run from `s` at depth 0 that returns with final state `out`. -/
def Done (base : Addr) (s out : CPU) (acc : List Access) (n : Nat) (cs : List String) : Prop :=
  ∃ evs : List Event, runCall base s 0 n = some (out, evs) ∧ evs.flatMap (·.1) = acc ∧
    evs.length = n ∧ Machine.calls base evs = cs

theorem calls_append (base : Addr) (a b : List Event) :
    Machine.calls base (a ++ b) = Machine.calls base a ++ Machine.calls base b := by
  simp [Machine.calls, List.filterMap_append]

theorem Seg.trans {base : Addr} {m0 : Memory} {s t u : CPU} {d d' d'' n1 n2 : Nat}
    {acc1 acc2 : List Access} {cs1 cs2 : List String}
    (h1 : Seg base m0 s d t d' acc1 n1 cs1) (h2 : Seg base m0 t d' u d'' acc2 n2 cs2) :
    Seg base m0 s d u d'' (acc1 ++ acc2) (n1 + n2) (cs1 ++ cs2) where
  run fuel r hr := by
    obtain ⟨evs2, run2, a2, l2, c2⟩ := h2.run fuel r hr
    obtain ⟨evs1, run1, a1, l1, c1⟩ := h1.run (n2 + fuel) _ run2
    refine ⟨evs1 ++ evs2, ?_, ?_, ?_, ?_⟩
    · rw [show n1 + n2 + fuel = n1 + (n2 + fuel) by omega, run1]; simp
    · simp [a1, a2]
    · simp [l1, l2]
    · rw [calls_append, c1, c2]
  auth := h2.auth

theorem Seg.done {base : Addr} {m0 : Memory} {s t out : CPU} {n1 n2 : Nat}
    {acc1 acc2 : List Access} {cs1 cs2 : List String}
    (h1 : Seg base m0 s 0 t 0 acc1 n1 cs1) (h2 : Done base t out acc2 n2 cs2) :
    Done base s out (acc1 ++ acc2) (n1 + n2) (cs1 ++ cs2) := by
  obtain ⟨evs2, run2, a2, l2, c2⟩ := h2
  obtain ⟨evs1, run1, a1, l1, c1⟩ := h1.run n2 _ run2
  refine ⟨evs1 ++ evs2, ?_, ?_, ?_, ?_⟩
  · simpa using run1
  · simp [a1, a2]
  · simp [l1, l2]
  · rw [calls_append, c1, c2]

theorem allowed_of {m0 m : Memory} (auth : Auth m0 m) {l : List Access}
    (perms : l.all (Access.permitted m0) = true) : l.all (Access.permitted m) = true :=
  List.all_eq_true.mpr fun a ha => Ssz.RISCV64.Block.permitted_of_auth auth a (List.all_eq_true.mp perms a ha)

/-- One listed instruction that neither calls nor returns. -/
theorem Seg.plain {base : Addr} {m0 : Memory} {s : CPU} {op : Op} (d : Nat) (auth : Auth m0 s.mem)
    (listed : localAt (s.pc - base).toNat = some op)
    (perms : (op.accesses s).all (Access.permitted m0) = true) (plain : op.kind = .plain) :
    Seg base m0 s d (op.step s) d (op.accesses s) 1 [] where
  run fuel r hr := by
    refine ⟨[(op.accesses s, op.kind, op.step s)], ?_, by simp, rfl, ?_⟩
    · rw [Nat.add_comm, runCall_local listed (allowed_of auth perms)]
      simp only [plain, nextDepth]
      rw [hr]; simp [plain]
    · simp [Machine.calls, plain]
  auth := Ssz.RISCV64.Block.Auth.step auth (allowed_of auth perms)

/-- One listed call instruction: the depth grows by one. -/
theorem Seg.call {base : Addr} {m0 : Memory} {s : CPU} {op : Op} (d : Nat) (auth : Auth m0 s.mem)
    (listed : localAt (s.pc - base).toNat = some op)
    (perms : (op.accesses s).all (Access.permitted m0) = true) (call : op.kind = .call) :
    Seg base m0 s d (op.step s) (d + 1) (op.accesses s) 1 [Machine.calleeName base (op.step s).pc] where
  run fuel r hr := by
    refine ⟨[(op.accesses s, op.kind, op.step s)], ?_, by simp, rfl, ?_⟩
    · rw [Nat.add_comm, runCall_local listed (allowed_of auth perms)]
      simp only [call, nextDepth]
      rw [hr]; simp [call]
    · simp [Machine.calls, call]
  auth := Ssz.RISCV64.Block.Auth.step auth (allowed_of auth perms)

/-- The listed return at depth 0 ends the run. -/
theorem Done.ret {base : Addr} {m0 : Memory} {s : CPU} {op : Op} (auth : Auth m0 s.mem)
    (listed : localAt (s.pc - base).toNat = some op)
    (perms : (op.accesses s).all (Access.permitted m0) = true) (ret : op.kind = .ret) :
    Done base s (op.step s) (op.accesses s) 1 [] := by
  refine ⟨[(op.accesses s, op.kind, op.step s)], ?_, by simp, rfl, ?_⟩
  · rw [show (1 : Nat) = 0 + 1 from rfl, runCall_local listed (allowed_of auth perms)]
    simp [ret, nextDepth]
  · simp [Machine.calls, ret]

/-- A whole checked `crypto_sha256` call returns from depth `d + 1` to `d`. -/
theorem Seg.sha {base : Addr} {m0 : Memory} {s out : CPU} {code : List Instruction} (d : Nat)
    (auth : Auth m0 s.mem)
    (path : ImageExecution (shaBase base) s code out)
    (perms : PermittedPath (shaBase base) s code)
    (start : (s.pc - shaBase base).toNat ∈ Crypto.RISCV64.SailPort.shaStarts)
    (window : Crypto.RISCV64.SailPort.RAMWindow base imageSpan)
    (hasRet : ∃ i ∈ code, i.op = .ret) :
    Seg base m0 s (d + 1) out d (accessTrace code s) code.length [] where
  run fuel r hr := by
    refine ⟨Ssz.RISCV64.Steps.shaEvents code s, Ssz.RISCV64.Steps.runCall_sha path perms start window hasRet hr,
      Ssz.RISCV64.Steps.shaEvents_accesses code s, Ssz.RISCV64.Steps.shaEvents_length code s, ?_⟩
    unfold Machine.calls
    apply List.filterMap_eq_nil_iff.mpr
    intro ev hev
    simp [Ssz.RISCV64.Steps.shaEvents_no_call code s ev hev]
  auth := Ssz.RISCV64.Block.Auth.image path perms auth

/-! ## The checked SHA-256 path of a caller entry -/

/-- asm-crypto's caller entry gives the checked instruction path of the whole
call, its permissions, and the call's result and frame. -/
theorem sha_path (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) (extent : Nat)
    (entry : CallerEntry base s message extent) :
    ∃ out, ImageExecution base s (callCode message.bytes.size) out ∧
      PermittedPath base s (callCode message.bytes.size) ∧
      CallResult s out message ∧ FrameResult s out := by
  obtain ⟨out, run, result, frame⟩ := caller_result base s message extent entry
  obtain ⟨inputs, grants⟩ := entry.decoded_layout
  obtain ⟨target, call, _⟩ := serial_sha256 base s message.bytes inputs entry.output_outside
  have decoded := call.decoded
  have data := call_initial_data_permitted base s message.bytes inputs grants
  have allowed := decoded.initial_permitted s.mem (by have := entry.imageAligned; omega) entry.textExecute data
  have path := permittedPath_of_accesses base s _ entry.loaded entry.imageReadOnly allowed
  have executed := decoded.to_first_return path (call_has_return message.bytes.size)
  rw [call_instruction_count] at executed
  unfold callSteps at run
  rw [run] at executed
  obtain rfl := Option.some.inj executed
  exact ⟨out, decoded, path, result, frame⟩

end Ssz.RISCV64.Seg

namespace Ssz.RISCV64.Seg

open Crypto.RISCV64

theorem Seg.cast {base : Addr} {m0 : Memory} {s t : CPU} {d d' n n' : Nat} {acc acc' : List Access}
    {cs cs' : List String} (h : Seg base m0 s d t d' acc n cs) (ha : acc = acc') (hn : n = n')
    (hc : cs = cs') : Seg base m0 s d t d' acc' n' cs' := by
  subst ha hn hc; exact h

theorem Done.cast {base : Addr} {s t : CPU} {n n' : Nat} {acc acc' : List Access}
    {cs cs' : List String} (h : Done base s t acc n cs) (ha : acc = acc') (hn : n = n')
    (hc : cs = cs') : Done base s t acc' n' cs' := by
  subst ha hn hc; exact h

end Ssz.RISCV64.Seg

namespace Ssz.RISCV64.Seg

open Crypto.RISCV64

theorem Seg.refl {base : Addr} {m0 : Memory} {s : CPU} (d : Nat) (auth : Ssz.RISCV64.Bytes.Auth m0 s.mem) :
    Seg base m0 s d s d [] 0 [] where
  run fuel r hr := ⟨[], by simpa using hr, rfl, rfl, rfl⟩
  auth := auth

end Ssz.RISCV64.Seg
