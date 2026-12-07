import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_deserialize.PubInputs
import SszProofs.X86_64.ssz_deserialize.Chk2
import SszProofs.X86_64.MerkleRecPub

/-! The fixed-size checks use only registers. The public kind and encoded count determine
where the comparisons stop and, when they fail, which status is returned. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (fixChk jcc8 cmpRI cmpRR movImmD jcc32 jmp32)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec

private theorem chk_observations (link : Link) (s : Cpu) (kind count size : Nat) :
    accessList (observe s (chkInstr kind count size)) = [] ∧
      Machine.calls link (observe s (chkInstr kind count size)) = [] := by
  by_cases k9 : kind = 9 <;> by_cases k7 : kind = 7 <;> by_cases k3 : kind = 3 <;>
    by_cases eq : count = size <;>
    simp [chkInstr, chkErrInstr, k9, k7, k3, eq, observe, accessList, Machine.calls, callName,
      cmpRI, cmpRR, movImmD, jcc8, jcc32, jmp32, accessOf_binRegImm, accessOf_binRegReg,
      accessOf_movImmD, accessOf_jcc, accessOf_jmp]

theorem chk_same {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {o wr v : Nat} {X₁ X₂ : Address → Prop} {u₁ u₂ : Cpu}
    (S : ChkSite r o) (hu₁ : TOut r e₁ m₁ a wr X₁ v (0xbf + o) u₁) (hu₂ : TOut r e₂ m₂ a wr X₂ v (0xbf + o) u₂) :
    ∃ tr₁ w₁ tr₂ w₂ n, SPiece e₁ m₁ a u₁ w₁ tr₁ n ∧ SPiece e₂ m₂ a u₂ w₂ tr₂ n ∧
      (Setup.FixPass m₁ a → TOut r e₁ m₁ a wr X₁ v (0xe9 + o) w₁ ∧ TOut r e₂ m₂ a wr X₂ v (0xe9 + o) w₂) ∧
      (¬Setup.FixPass m₁ a →
        ErrSt r e₁ m₁ a wr X₁ (0x173 + o) (Setup.FixCode m₁ a) w₁ ∧
        ErrSt r e₂ m₂ a wr X₂ (0x173 + o) (Setup.FixCode m₁ a) w₂) ∧
      SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, w₁, n₁, _, p₁, y₁, no₁, i₁⟩ := h₁.chk_piece S hu₁
  obtain ⟨tr₂, w₂, n₂, _, p₂, y₂, no₂, i₂⟩ := h₂.chk_piece S hu₂
  have node := A.rootNode h₁.desc_valid
  rw [node, A.count] at i₂
  have nEq : n₁ = n₂ := by
    rw [← p₁.len, ← p₂.len, ← List.length_map (f := Prod.snd) (as := tr₁),
      ← List.length_map (f := Prod.snd) (as := tr₂), i₁, i₂]
  have pass : Setup.FixPass m₂ a ↔ Setup.FixPass m₁ a := by unfold Setup.FixPass; rw [node, A.count]
  have code : Setup.FixCode m₂ a = Setup.FixCode m₁ a := by unfold Setup.FixCode; rw [node]
  obtain ⟨a₁, c₁⟩ := chk_observations e₁.link u₁ (rootNode m₁ a.type).kind (countOf m₁ a) (rootNode m₁ a.type).sszSize
  obtain ⟨a₂, c₂⟩ := chk_observations e₂.link u₂ (rootNode m₁ a.type).kind (countOf m₁ a) (rootNode m₁ a.type).sszSize
  refine ⟨_, _, _, _, n₁, p₁, nEq.symm ▸ p₂,
    fun yes => ⟨y₁ yes, y₂ (pass.mpr yes)⟩,
    fun no => ⟨no₁ no, code ▸ no₂ (fun y => no (pass.mp y))⟩, SameObs.of_access E ?_ ?_⟩
  · rw [i₁, i₂, a₁, a₂]
  · rw [i₁, i₂, c₁, c₂]

end Ssz.X86_64.ssz_deserialize
