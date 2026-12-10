import SszModels.ARM64.Program
import SszModels.ARM64.Decode
import SszModels.ARM64.Frame
import Proofs.ARM64.ImportedVerifiedCall

/-!
Shared execution facts for the asm-ssz ARM64 program under the pinned imported
model: counted runs of the unchanged `Arm64.Step` relation, the transfer of
steps between the library program and the asm-crypto program, and instruction
fetch from the loaded, linked image.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-- Exactly `n` steps of the imported small-step relation. -/
inductive Run (p : Program) : Nat → State → State → Prop where
  | refl (s : State) : Run p 0 s s
  | step {n : Nat} {s t u : State} (first : Step p s t) (rest : Run p n t u) : Run p (n + 1) s u

theorem Run.trans {p : Program} {m n : Nat} {s t u : State}
    (one : Run p m s t) (two : Run p n t u) : Run p (m + n) s u := by
  induction one with
  | refl => simpa using two
  | step first _ ih =>
    rw [Nat.add_right_comm]
    exact .step first (ih two)

theorem Run.steps {p : Program} {n : Nat} {s t : State} (run : Run p n s t) : Steps p s t := by
  induction run with
  | refl s => exact .refl s
  | step first _ ih => exact .step first ih

theorem Run.single {p : Program} {s t : State} (step : Step p s t) : Run p 1 s t := .step step (.refl t)

/-- A program with no external or override hook at any address. -/
def Hookless (p : Program) : Prop := ∀ address, p.externAt? address = none

/-- Two hookless programs with the same supervisor-call handler take the same steps:
`Step` reads instructions from memory, not from the program's code list. -/
theorem step_transfer {p q : Program} (hp : Hookless p) (hq : Hookless q) (svc : p.svc = q.svc)
    {s t : State} (step : Step p s t) : Step q s t := by
  have fetch : ∀ m pc, p.fetchMem m pc = q.fetchMem m pc := by
    intro m pc
    simp only [Program.fetchMem, hp pc, hq pc]
  cases step with
  | exec running fetched =>
    rename_i inst
    have same : p.evalInst inst s = q.evalInst inst s := by simp only [Program.evalInst, svc]
    rw [same]
    exact .exec running ((fetch _ _).symm.trans fetched)
  | halt_unmapped running fetched _ =>
    exact .halt_unmapped running ((fetch _ _).symm.trans fetched) (hq _)
  | extern _ hook _ => rw [hp] at hook; cases hook
  | extern_fault _ hook _ => rw [hp] at hook; cases hook

theorem run_transfer {p q : Program} (hp : Hookless p) (hq : Hookless q) (svc : p.svc = q.svc)
    {n : Nat} {s t : State} (run : Run p n s t) : Run q n s t := by
  induction run with
  | refl s => exact .refl s
  | step first _ ih => exact .step (step_transfer hp hq svc first) ih

theorem program_hookless (base sha : BitVec 64) : Hookless (program base sha) := by
  intro address
  simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

theorem shaProgram_hookless (sha : BitVec 64) : Hookless (shaProgram sha) :=
  program_no_hooks sha

theorem program_svc (base sha : BitVec 64) : (program base sha).svc = (shaProgram sha).svc := rfl

/-- The bounded evaluator of asm-crypto yields a counted run within its fuel. -/
theorem runToReturn_run (prog : Program) (fuel : Nat) (before after : State)
    (h : runToReturn prog fuel before = some after) : ∃ n, n ≤ fuel ∧ Run prog n before after := by
  induction fuel generalizing before with
  | zero => simp [runToReturn] at h
  | succ fuel ih =>
    simp only [runToReturn] at h
    split at h
    · contradiction
    next hrun =>
      have hr : before.status = .Running := Classical.byContradiction hrun
      cases hf : prog.fetchMem before.mem before.pc with
      | none => simp [hf] at h
      | some instruction =>
        simp only [hf, Bind.bind, Option.bind] at h
        split at h
        · contradiction
        next =>
          have hs := Step.exec (prog := prog) hr hf
          cases instruction <;>
            first
            | (simp only [Option.some.injEq] at h; subst after
               exact ⟨1, by omega, .single hs⟩)
            | (obtain ⟨n, bound, run⟩ := ih _ h
               exact ⟨n + 1, by omega, .step hs run⟩)

/-! ## Fetch from the linked image -/

theorem readWordOff_ofWords (base : BitVec 64) (words : List (BitVec 32))
    (symbols : List (String × BitVec 64)) (svc : State → State) (i : Nat) (hi : i < words.length) :
    (Program.ofWords base words symbols svc).readWordOff (4 * i) = some words[i] := by
  have core : ∀ (ws : List (BitVec 32)) (j : Nat) (hj : j < ws.length),
      ∃ rest, (ws.flatMap Program.wordToBytesLE).drop (4 * j) =
        Program.wordToBytesLE ws[j] ++ rest := by
    intro ws
    induction ws with
    | nil => intro j hj; simp at hj
    | cons w ws ih =>
      intro j hj
      cases j with
      | zero => exact ⟨ws.flatMap Program.wordToBytesLE, by simp⟩
      | succ j =>
        obtain ⟨rest, h⟩ := ih j (by simp at hj; omega)
        refine ⟨rest, ?_⟩
        have len : (Program.wordToBytesLE w).length = 4 := rfl
        rw [List.flatMap_cons, show 4 * (j + 1) = 4 + 4 * j by omega, ← List.drop_drop,
          List.drop_left' len]
        simpa using h
  obtain ⟨rest, h⟩ := core words i hi
  simp only [Program.readWordOff, Program.ofWords, Nat.mul_mod_right, ne_eq, not_true_eq_false,
    ite_false, h]
  simp only [Program.wordToBytesLE, List.cons_append]
  exact congrArg some (join_word_bytes _)

theorem textWords_size : textWords.size = 2932 := by decide

/-- Fetch of a plain instruction: the linked word is the object word. -/
theorem fetch_plain (base sha : BitVec 64) (o : Nat) (aligned : o % 4 = 0) (inText : o < textBytes)
    (plain : relocations.any (·.offset == o) = false) :
    (program base sha).fetch (base + BitVec.ofNat 64 o) = instrAt o := by
  have ts : textBytes = 11728 := rfl
  have small : o < 2 ^ 64 := by omega
  have index : o / 4 < textWords.size := by rw [textWords_size]; omega
  have off : 4 * (o / 4) = o := by omega
  have pbase : (program base sha).base = base := rfl
  have hook := program_hookless base sha (base + BitVec.ofNat 64 o)
  simp only [Program.fetch, hook, pbase, Option.isSome_none, Bool.false_eq_true,
    ite_false, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have word := readWordOff_ofWords base (linkedWords base sha)
    (functions.map fun f => (f.name, base + BitVec.ofNat 64 f.offset)) noSyscalls (o / 4)
    (by rw [linkedWords_length]; exact index)
  rw [off] at word
  change (program base sha).readWordOff o = _ at word
  rw [word, linkedWords_plain base sha (o / 4) index (by rw [off]; exact plain)]
  rfl

/-- Fetch at a relocation: the linked BL reaches `crypto_sha256`. -/
theorem fetch_call (base sha : BitVec 64) (o : Nat) (aligned : o % 4 = 0) (inText : o < textBytes)
    (call : relocations.any (·.offset == o) = true)
    (reach : CallReach (base + BitVec.ofNat 64 o) sha) :
    (program base sha).fetch (base + BitVec.ofNat 64 o) = some (.bl (sha - (base + BitVec.ofNat 64 o))) := by
  have ts : textBytes = 11728 := rfl
  have small : o < 2 ^ 64 := by omega
  have index : o / 4 < textWords.size := by rw [textWords_size]; omega
  have off : 4 * (o / 4) = o := by omega
  have pbase : (program base sha).base = base := rfl
  have hook := program_hookless base sha (base + BitVec.ofNat 64 o)
  simp only [Program.fetch, hook, pbase, Option.isSome_none, Bool.false_eq_true,
    ite_false, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have word := readWordOff_ofWords base (linkedWords base sha)
    (functions.map fun f => (f.name, base + BitVec.ofNat 64 f.offset)) noSyscalls (o / 4)
    (by rw [linkedWords_length]; exact index)
  rw [off] at word
  change (program base sha).readWordOff o = _ at word
  rw [word, linkedWords_call base sha (o / 4) index (by rw [off]; exact call), off]
  exact decode_call _ _ reach

/-- One step at a plain instruction of the loaded image. -/
theorem step_plain {base sha : BitVec 64} {s : State} {o : Nat} {i : Instr}
    (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 o) (aligned : o % 4 = 0) (inText : o < textBytes)
    (plain : relocations.any (·.offset == o) = false) (decoded : instrAt o = some i) :
    Step (program base sha) s ((program base sha).evalInst i s) := by
  apply Step.exec running
  rw [pc]
  exact loaded_fetch_of_fetch linked.library ((fetch_plain base sha o aligned inText plain).trans decoded)

/-- The call step at a relocation enters `crypto_sha256` with the link register set. -/
theorem step_call {base sha : BitVec 64} {s : State} {o : Nat}
    (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 o) (aligned : o % 4 = 0) (inText : o < textBytes)
    (call : relocations.any (·.offset == o) = true) (reach : CallReach (base + BitVec.ofNat 64 o) sha) :
    Step (program base sha) s ((program base sha).evalInst (.bl (sha - s.pc)) s) := by
  apply Step.exec running
  rw [pc]
  exact loaded_fetch_of_fetch linked.library (fetch_call base sha o aligned inText call reach)

end Ssz.ARM64
