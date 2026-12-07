import SszProofs.X86_64.ssz_build_proof.PubAgree

/-! Label 70 of `ssz_build_proof` for two runs: `Pr.seg1` (`Seg70OnePair`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- `cmpq $0, 56(%rsp)` in both runs. -/
theorem Pr.pass_cmp_two {j P : Nat} (hP : P ≤ 1)
    (l : listed bp j [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩] = true)
    {u₁ u₂ : Cpu} (hu₁ : At e₁ j u₁) (hu₂ : At e₂ j u₂) (p₁ : u₁.mem.readSize .q (SP e₁ + 0x38) = nv P)
    (p₂ : u₂.mem.readSize .q (SP e₂ + 0x38) = nv P) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧
      (At e₁ (j + 6) g₁ ∧ g₁.regs = u₁.regs ∧ g₁.mem = u₁.mem ∧ Cc.e.eval g₁.flags = decide (P = 0) ∧
        Cc.ne.eval g₁.flags = !decide (P = 0)) ∧
      (At e₂ (j + 6) g₂ ∧ g₂.regs = u₂.regs ∧ g₂.mem = u₂.mem ∧ Cc.e.eval g₂.flags = decide (P = 0) ∧
        Cc.ne.eval g₂.flags = !decide (P = 0)) := by
  obtain ⟨t₁, g₁, q₁, a₁, r₁, m₁', c₁⟩ := pr.h₁.pass_cmp hP l hu₁ p₁
  obtain ⟨t₂, g₂, q₂, a₂, r₂, m₂', c₂⟩ := pr.h₂.pass_cmp hP l hu₂ p₂
  refine ⟨g₁, g₂, BTwo.one pr.E q₁ q₂ l hu₁.rip hu₂.rip hu₁.live hu₂.live hu₁.text hu₂.text rfl ?_,
    ⟨a₁, r₁, m₁', c₁⟩, ⟨a₂, r₂, m₂', c₂⟩⟩
  simp only [accessOf_cmpMem]
  rw [hu₁.rsp, hu₂.rsp, pr.sp_eq]

/-- One `jcc` in both runs. -/
theorem Pr.jcc_two {j t len : Nat} {c : Cc} {d : Val} (l : listed bp j [⟨.jcc c d, len⟩] = true)
    (tgt₁ : pcAt e₁.link j + BitVec.ofNat 64 len + d = pcAt e₁.link t)
    (tgt₂ : pcAt e₂.link j + BitVec.ofNat 64 len + d = pcAt e₂.link t) (ht : t < 830) {u₁ u₂ : Cpu}
    (hu₁ : At e₁ j u₁) (hu₂ : At e₂ j u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧
      (g₁.ms = none ∧ g₁.rip = pcAt e₁.link (if c.eval u₁.flags = true then t else j + len) ∧ g₁.regs = u₁.regs ∧
        g₁.mem = u₁.mem ∧ g₁.flags = u₁.flags) ∧
      (g₂.ms = none ∧ g₂.rip = pcAt e₂.link (if c.eval u₂.flags = true then t else j + len) ∧ g₂.regs = u₂.regs ∧
        g₂.mem = u₂.mem ∧ g₂.flags = u₂.flags) := by
  obtain ⟨t₁, g₁, q₁, l₁, p₁, r₁, m₁', f₁⟩ := pr.h₁.jcc_piece l tgt₁ ht hu₁
  obtain ⟨t₂, g₂, q₂, l₂, p₂, r₂, m₂', f₂⟩ := pr.h₂.jcc_piece l tgt₂ ht hu₂
  exact ⟨g₁, g₂, BTwo.one pr.E q₁ q₂ l hu₁.rip hu₂.rip hu₁.live hu₂.live hu₁.text hu₂.text rfl
    (by simp [accessOf_jcc]), ⟨l₁, p₁, r₁, m₁', f₁⟩, ⟨l₂, p₂, r₂, m₂', f₂⟩⟩

/-- **`Seg70OnePair`**: pass 1 at label 70 goes to the `SSZ_OK` label. -/
theorem Pr.seg1 : Seg70OnePair e₁ e₂ m₁ m₂ a := by
  intro acc₁ acc₂ u₁ u₂ hu₁ hu₂
  have f₁ := pr.h₁.at70_frm hu₁
  have f₂ := pr.h₂.at70_frm hu₂
  obtain ⟨g₁, g₂, T1, ⟨a₁, rg₁, mm₁, -, n₁⟩, ⟨a₂, rg₂, mm₂, -, n₂⟩⟩ :=
    pr.pass_cmp_two (le_refl 1) l_endT f₁ f₂ hu₁.pass hu₂.pass
  obtain ⟨h₁, h₂, T2, ⟨l₁, pc₁, rh₁, mh₁, fh₁⟩, ⟨l₂, pc₂, rh₂, mh₂, fh₂⟩⟩ :=
    pr.jcc_two l_jne79 (jne79_target e₁.link) (jne79_target e₂.link) (by decide) a₁ a₂
  rw [n₁, show decide ((1 : Nat) = 0) = false from rfl, Bool.not_false, if_pos rfl] at pc₁
  rw [n₂, show decide ((1 : Nat) = 0) = false from rfl, Bool.not_false, if_pos rfl] at pc₂
  exact ⟨h₁, h₂, T1.append T2, pr.h₁.at_of a₁ l₁ pc₁ (by rw [rh₁]) mh₁ (by rw [fh₁]),
    pr.h₂.at_of a₂ l₂ pc₂ (by rw [rh₂]) mh₂ (by rw [fh₂])⟩

end

end Ssz.X86_64.ssz_build_proof
