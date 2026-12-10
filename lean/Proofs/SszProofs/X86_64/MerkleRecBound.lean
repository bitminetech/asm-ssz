import SszProofs.X86_64.LocalCall

/-! Stack bounds for the recursive Merkle helpers on x86-64.

The contracts of `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root` give one
constant stack bound (`recursiveStack`). A callee entered with that bound would own a
stack region that reaches below the caller's region, so the joint induction works with
a smaller bound per entry (`withBound`, a cumulative bound that shrinks along the
recursion) and lifts the result to the contract bound at the end (`equalAt_mono`).

- `stack_iff_gen`: the stack region of an entry as a range of `Nat` addresses.
- `shrink`: the same entry with a smaller stack region.
- `equalAt_mono`: `EqualAt` with the smaller machine bound and contract bound `b`
  gives `EqualAt` with any larger machine bound `B` and the contract's own bound,
  when `b ≤ B` and `b` is within the contract's bound. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine

/-- The stack region of an entry whose region does not wrap. -/
theorem stack_iff_gen (e : Env) (h1 : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8)
    (h2 : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have hp := p.isLt
  have hr := (e.cpu.regs.get .rsp).isLt
  have low : (stackLow e).toNat = ((e.cpu.regs.get .rsp).toNat + 8 - e.bound) % 2 ^ 64 := by
    unfold stackLow
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Val).toNat = 8 from rfl]
    omega
  unfold stack
  rw [delta_toNat, low]
  omega

/-- The same entry with the stack region cut to `n` bytes. -/
def shrink (e : Env) (n : Nat) : Env := { e with bound := n }

theorem stack_shrink {e : Env} {n : Nat} (hn : n ≤ e.bound) (h1 : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8)
    (h2 : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) (p : Address) (hp : stack (shrink e n) p) : stack e p := by
  have a := (stack_iff_gen (shrink e n) (Nat.le_trans hn h1) h2 p).mp hp
  rw [stack_iff_gen e h1 h2]
  simp only [shrink] at a
  omega

section
variable {Args : Type}

/-- A contract with the stack bound `b` in place of its own. -/
def withBound (spec : Ssz.Contract.Spec Args) (b : Bytes → Args → Nat) : Ssz.Contract.Spec Args :=
  { spec with stackBound := fun _ => b }

theorem admissible_shrink {r : Routine} {args : List Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    {n : Nat} (hn : n ≤ e.bound) (adm : Admissible r args R W e m) : Admissible r args R W (shrink e n) m := by
  have sub := stack_shrink hn (by have := adm.stackFits; omega) adm.stackFits.2
  exact {
    valid := adm.valid
    loaded := adm.loaded
    live := adm.live
    pc := adm.pc
    memory := adm.memory
    argCount := adm.argCount
    argFit := adm.argFit
    argValues := adm.argValues
    direction := adm.direction
    aligned := adm.aligned
    stackFits := ⟨by have := adm.stackFits; show n ≤ (e.cpu.regs.get .rsp).toNat + 8; omega, adm.stackFits.2⟩
    returnCanonical := adm.returnCanonical
    stackApart := fun p hp => adm.stackApart p (sub p hp)
    dataApart := adm.dataApart
    codePerm := adm.codePerm
    stackPerm := fun p hp => adm.stackPerm p (sub p hp)
    readPerm := adm.readPerm
    writePerm := adm.writePerm }

theorem dataBytes_shrink {e : Env} {n : Nat} (sub : ∀ p, stack (shrink e n) p → stack e p) (w : Bool)
    (obs : List (Cpu × Instr)) (p : Address) (hp : p ∈ dataBytes e w obs) : p ∈ dataBytes (shrink e n) w obs := by
  simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨h1, fun s => h2 (sub p s), h3⟩

/-- **Bound transfer.** `EqualAt` under the machine bound `b` and contract bound `b` gives
`EqualAt` under any larger machine bound `B` and the contract's own bound. -/
theorem equalAt_mono {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {b B : Bytes → Args → Nat} {m : Bytes} {a : Args}
    (hle : b m a ≤ B m a) (hspec : b m a ≤ spec.stackBound .x86_64 m a)
    (h : LocalCall.EqualAt (withBound spec b) .x86_64 sb
      (Machine.machine r argsOf b spec.readable spec.writable) m a) :
    LocalCall.EqualAt spec .x86_64 sb (Machine.machine r argsOf B spec.readable spec.writable) m a := by
  intro e adm
  obtain ⟨A, hb⟩ := adm
  have fits := A.stackFits
  have hn : b m a ≤ e.bound := by rw [hb]; exact hle
  have sub := stack_shrink hn (by omega) fits.2
  have adm' : (Machine.machine r argsOf b spec.readable spec.writable).admissible (shrink e (b m a)) m a :=
    ⟨admissible_shrink hn A, rfl⟩
  obtain ⟨⟨f, run, ex⟩, G⟩ := h _ adm'
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, rn, cl, _⟩ := ex
    exact ⟨f, project e f tr, tr, rn, cl, rfl⟩
  · intro f run ex
    obtain ⟨tr, rn, cl, hr⟩ := ex
    subst hr
    obtain ⟨G', R'⟩ := G f (project (shrink e (b m a)) f tr) ⟨tr, rn, cl, rfl⟩
    refine ⟨⟨G'.result, ?_, ?_, ?_, G'.rollback, G'.calls, ?_, G'.steps⟩, R'⟩
    · intro p hp
      exact G'.writes p (dataBytes_shrink sub true _ p hp)
    · intro p hp
      exact G'.reads p (dataBytes_shrink sub false _ p hp)
    · intro p nw ns
      exact G'.unchanged p nw (fun s => ns (sub p s))
    · exact Nat.le_trans G'.stack hspec

end

end Ssz.X86_64.MerkleRec

/-! ## Transitive callees

`Machine.calls` lists every `call` of a run, callees' own calls included. The contracts
list the closure of the allowed-call graph. `withBC` states the
step theorems with that closure as `closure`. -/

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine

/-- Every function a run of the three recursive helpers may reach. -/
def closure : List String :=
  ["ssz_level_leaf", "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word",
    "ssz_hash_pair", "ssz_child_level", "ssz_value_level", "crypto_sha256"]

section
variable {Args : Type}

/-- A contract with the stack bound `b` and the transitive callees `closure`. -/
def withBC (spec : Ssz.Contract.Spec Args) (b : Bytes → Args → Nat) : Ssz.Contract.Spec Args :=
  { spec with stackBound := fun _ => b, callees := closure }

end

end Ssz.X86_64.MerkleRec
