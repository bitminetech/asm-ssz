import SszProofs.X86_64.ssz_encode_value.PubTwoCopy

/-! Public trace of the variable size elements (label 70), two runs: infrastructure.

`TwoN e₁ e₂ s₁ t₁ s₂ t₂ n` is `Two` with the length `n` of both pieces visible. `twoN_one`,
`pathN_two`, `twoN_jcc`, `two_jmpN` are `two_one`, `path_two`, `two_jcc`, `two_jmp` with the length.
`TwoN.of_piece`: a piece of known length in each run (from a one-run lemma) has the same end
state as the explicit path, so the facts of the one-run lemma hold at the end of the `TwoN`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

theorem Pr.hR {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Pr e₁ e₂ m₁ m₂ a) : R e₂ = R e₁ := by
  unfold R; rw [P.E.rsp]

section
variable {e₁ e₂ : Env}

theorem TwoN.cast {s₁ t₁ s₂ t₂ : Cpu} {n k : Nat} (T : TwoN e₁ e₂ s₁ t₁ s₂ t₂ n) (h : n = k) :
    TwoN e₁ e₂ s₁ t₁ s₂ t₂ k := h ▸ T

/-- The end states of a `TwoN` are those of any run of the same length in each run. -/
theorem TwoN.of_rp {s₁ x₁ s₂ x₂ t₁ t₂ : Cpu} {n : Nat} (T : TwoN e₁ e₂ s₁ x₁ s₂ x₂ n)
    {tr₁ tr₂ : List (Val × Instr)} (p₁ : RP e₁ s₁ t₁ tr₁ n) (p₂ : RP e₂ s₂ t₂ tr₂ n) :
    Two e₁ e₂ s₁ t₁ s₂ t₂ := by
  obtain ⟨y₁, y₂, R₁, R₂, S⟩ := T
  obtain ⟨-, q₁⟩ := run_unique' p₁.run R₁.run (by rw [p₁.len, R₁.len])
  obtain ⟨-, q₂⟩ := run_unique' p₂.run R₂.run (by rw [p₂.len, R₂.len])
  subst q₁ q₂
  exact ⟨_, _, _, R₁, R₂, S⟩

theorem TwoN.of_piece {m₁ m₂ : Bytes} {a : Args} {s₁ x₁ s₂ x₂ t₁ t₂ : Cpu} {n : Nat}
    (T : TwoN e₁ e₂ s₁ x₁ s₂ x₂ n) {tr₁ tr₂ : List (Val × Instr)}
    (p₁ : Piece e₁ m₁ a s₁ t₁ tr₁ n) (p₂ : Piece e₂ m₂ a s₂ t₂ tr₂ n) : Two e₁ e₂ s₁ t₁ s₂ t₂ :=
  T.of_rp p₁.rp p₂.rp

/-- A jump in both runs, with its length. -/
theorem two_jmpN (E : SameEnv e₁ e₂) (j : Nat) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    TwoN e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link T} s₂ {s₂ with rip := pcAt e₂.link T} 1 := by
  have h := twoN_one E j ⟨.jmp (.rel d), len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jmp])
  rwa [step_jmp e₁.link j d len T hT target v₁ s₁ pc₁ l₁, step_jmp e₂.link j d len T hT target v₂ s₂ pc₂ l₂] at h

end

end Ssz.X86_64.ssz_encode_value
