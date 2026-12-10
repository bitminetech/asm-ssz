import SszProofs.X86_64.ssz_build_proof.PubLoop

/-! The end of a pass for both runs: the status test after `ssz_child_level` (`Pr.status`), the tree part
of a level (`Pr.tree_out38`), the spine (`Pr.spine_run`), the data part (`Pr.data_out`) and the level
step (`Pr.level_step`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 858 to 861/867 as an exact piece. -/
theorem status_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat}
    {u f : Cpu} (c : AtC e m a P lv w i s used acc q u) (hf : AfterC e m a P lv w i s used acc q 858 u.mem f) :
    ∃ tr v, BPiece e m a f v tr 2 ∧ PT e f v tr 2 [] [] ∧
      ((childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = true ∧ At e 1291 v ∧
          (v.regs.get .rax).toNat = Status.PATH_INTO_GAP ∧ Inv e m a v.mem) ∨
       (childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = false ∧
          AfterC e m a P lv w i s used acc q 867 u.mem v)) := by
  obtain ⟨tr, v, p, k⟩ := h.seg_status hb c hf
  have q1 := pt_one e 858 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ l_next0 f hf.rip hf.live hf.text rfl rfl
  have e1 := testRR_step f hf.live .rax 3
  have l2 : (X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f).ms = none := by rw [e1]; exact hf.live
  have pc2 : (X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f).rip = pcAt e.link 861 := by
    rw [e1]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have m2 : (X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f).mem = f.mem := by rw [e1]
  have q3 := pt_one e 861 j861 l_j861 (X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f) pc2 l2
    (by rw [m2]; exact hf.text) rfl rfl
  have qq : PT e f _ _ 2 [] [] :=
    (q1.append q3).congr rfl rfl (by simp [j861, accessOf_binRegReg, accessOf_jcc]) (by simp)
  exact ⟨tr, v, p, p.pt qq, k⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The status test after the child call, in both runs. -/
theorem Pr.status (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used q : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ f₁ f₂ : Cpu} (lvb : LvB lv u₁ u₂)
    (c₁ : AtC e₁ m₁ a P lv w i s used acc₁ q u₁) (c₂ : AtC e₂ m₂ a P lv w i s used acc₂ q u₂)
    (hf₁ : AfterC e₁ m₁ a P lv w i s used acc₁ q 858 u₁.mem f₁)
    (hf₂ : AfterC e₂ m₂ a P lv w i s used acc₂ q 858 u₂.mem f₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a f₁ v₁ f₂ v₂ ∧
      ((childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read p) lv) q = true ∧
          At e₁ 1291 v₁ ∧ (v₁.regs.get .rax).toNat = Status.PATH_INTO_GAP ∧ Inv e₁ m₁ a v₁.mem ∧
          At e₂ 1291 v₂ ∧ (v₂.regs.get .rax).toNat = Status.PATH_INTO_GAP ∧ Inv e₂ m₂ a v₂.mem) ∨
       (childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read p) lv) q = false ∧
          AfterC e₁ m₁ a P lv w i s used acc₁ q 867 u₁.mem v₁ ∧
          AfterC e₂ m₂ a P lv w i s used acc₂ q 867 u₂.mem v₂)) := by
  obtain ⟨t₁, v₁, p₁, X₁, k₁⟩ := pr.h₁.status_pt hb₁ c₁ hf₁
  obtain ⟨t₂, v₂, p₂, X₂, k₂⟩ := pr.h₂.status_pt hb₂ c₂ hf₂
  have lvl : levelAt (fun p => u₂.mem.read p) lv = levelAt (fun p => u₁.mem.read p) lv :=
    Frame.levelAt_same (fun j hj => lvb j hj)
  have cg : childGap (descriptorAt m₂ a.type) (levelAt (fun p => u₂.mem.read p) lv) q =
      childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read p) lv) q := by
    rw [lvl]; exact Frame.childGap_same pr.descSame _ _
  rw [cg] at k₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, ?_⟩
  rcases k₁ with ⟨g₁, a₁, r₁, i₁⟩ | ⟨g₁, a₁⟩ <;> rcases k₂ with ⟨g₂, a₂, r₂, i₂⟩ | ⟨g₂, a₂⟩
  · exact Or.inl ⟨g₁, a₁, r₁, i₁, a₂, r₂, i₂⟩
  · rw [g₁] at g₂; cases g₂
  · rw [g₁] at g₂; cases g₂
  · exact Or.inr ⟨g₁, a₁, a₂⟩

end

end Ssz.X86_64.ssz_build_proof
