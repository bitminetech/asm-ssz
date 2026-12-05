import SszProofs.X86_64.ssz_build_proof.PubSeg70

/-! Exact pieces of `build_proof` (`ssz_child_level.PT`: run, length, balance, access list,
callee names) for the two-run proof.

`pt_block` and `pt_one` build a `PT` of a listed straight block or one listed instruction.
`BTwo.of_pt`: two pieces of one length from the two runs and two `PT`s from the same states with
one access list and one callee list are a `BTwo`. A piece of the `equal` proof and a `PT` of one
length from one state are one run (`ssz_child_level.run_unique`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

/-- A listed straight block with no call and no return. -/
theorem pt_block (e : Env) (j : Nat) (blk : List Instr) (ok : listed bp j blk = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false) :
    ∃ tr, PT e s (runBlock blk s) tr blk.length (accessList (observe s blk)) [] := by
  obtain ⟨T, R, E⟩ := rebuild e.link j blk ok s pc straight
  have pl : ∀ x ∈ T, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← E]; exact List.mem_map_of_mem hx
  refine ⟨T, R, by rw [← List.length_map (f := Prod.snd), E], fun d rest => closes_plain d T rest pl,
    by rw [E], ?_⟩
  apply MerkleRec.calls_none
  intro x hx
  rw [E] at hx
  apply (plain x.2 _).2
  rw [← MerkleRec.observe_instr blk s]
  exact List.mem_map_of_mem hx

/-- One listed instruction with no call and no return. -/
theorem pt_one (e : Env) (j : Nat) (i : Instr) (ok : listed bp j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) :
    PT e s (X86.step i s) [(s.rip, i)] 1 (accessOf i s) [] := by
  refine ⟨one_run bp member e.link j i ok s pc live text, rfl,
    fun d rest => closes_cons_plain d _ i rest r c, by simp [observe, accessList], ?_⟩
  apply MerkleRec.calls_none
  intro x hx
  simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact c

theorem _root_.Ssz.X86_64.ssz_child_level.PT.rp {e : Env} {s t : Cpu} {tr : List (Val × Instr)} {n : Nat} {A : List DataAccess} {C : List String}
    (X : PT e s t tr n A C) : RP e s t tr n := ⟨X.run, X.len, X.bal⟩

/-- Two exact pieces from the two runs with one length, one access list and one callee list. -/
theorem BTwo.of_pt {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (E : SameEnv e₁ e₂) {s₁ s₂ u₁ u₂ : Cpu}
    {x₁ x₂ : List (Val × Instr)} {n : Nat} {A : List DataAccess} {C : List String}
    (X₁ : PT e₁ s₁ u₁ x₁ n A C) (X₂ : PT e₂ s₂ u₂ x₂ n A C) : BTwo e₁ e₂ m₁ m₂ a s₁ u₁ s₂ u₂ :=
  ⟨_, _, n, X₁.rp, X₂.rp, SameObs.of_access E (by rw [X₁.acc, X₂.acc]) (by rw [X₁.calls, X₂.calls])⟩

/-- A piece and an exact piece of one length from one state: the exact piece for the piece's trace
and end state. -/
theorem BPiece.pt {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n : Nat}
    {A : List DataAccess} {C : List String} (P : BPiece e m a s t tr n) (X : PT e s u tr' n A C) :
    PT e s t tr n A C := by
  obtain ⟨rfl, rfl⟩ := ssz_child_level.run_unique P.run X.run (by rw [P.len, X.len])
  exact X

/-- A conditional jump keeps the memory. -/
theorem step_jcc_mem' (c : Cc) (d : Val) (len : Nat) (s : Cpu) (h : s.ms = none) :
    (X86.step ⟨.jcc c d, len⟩ s).mem = s.mem := by
  simp only [X86.step, h, Cpu.setRipChecked, Cpu.setRip, Cpu.halt, Cpu.stopped,
    Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- The end state of a piece and an exact piece of one length from one state are equal. -/
theorem BPiece.pt_end {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n : Nat}
    {A : List DataAccess} {C : List String} (P : BPiece e m a s t tr n) (X : PT e s u tr' n A C) : t = u :=
  (ssz_child_level.run_unique P.run X.run (by rw [P.len, X.len])).2

end Ssz.X86_64.ssz_build_proof
