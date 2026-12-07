import SszProofs.X86_64.ssz_encode_value.PubNarrowDef

/-! `TraceN` from the induction step `PubStepN`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue
open Ssz.X86_64.MerkleRec (shrink admissible_shrink stack_shrink)
set_option maxHeartbeats 1000000

/-- `TraceN` from the induction step (the lift of `MerkleRec.pub_lift`, with agreement on `pubRead`). -/
theorem traceN_of_step (H : PubStepN) : TraceN := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same ag ex₁ ex₂
  have pub := pubAtN_all H (lv m₁ a + 1) m₁ a ent₁ (Nat.lt_succ_self _)
  have lvle : lv m₁ a ≤ 12 := ent₁.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbL : boundL m₁ a ≤ 1728 := by unfold boundL; omega
  obtain ⟨A₁, hb₁⟩ := adm₁
  obtain ⟨A₂, hb₂⟩ := adm₂
  have c₂ : spec.stackBound .x86_64 m₂ a = spec.stackBound .x86_64 m₁ a := rfl
  have le₁ : boundL m₁ a ≤ e₁.bound := by rw [hb₁]; exact hbL
  have le₂ : boundL m₁ a ≤ e₂.bound := by rw [hb₂, c₂]; exact hbL
  have hbe : boundL m₂ a = boundL m₁ a := by unfold boundL; rw [levelsOf_agreeN ent₁ ag]
  obtain ⟨B, hB⟩ : ∃ B, B = boundL m₁ a := ⟨_, rfl⟩
  rw [← hB] at le₁ le₂ hbe
  obtain ⟨t₁, rfl, x₁⟩ := MerkleRec.exec_shrink B ex₁
  obtain ⟨t₂, rfl, x₂⟩ := MerkleRec.exec_shrink B ex₂
  have S := pub (shrink e₁ B) (shrink e₂ B) m₂ f₁ f₂ _ _ ent₂
    ⟨admissible_shrink le₁ A₁, hB⟩
    ⟨admissible_shrink le₂ A₂, hbe.symm⟩
    ⟨same.link, same.rsp, rfl⟩ ag x₁ x₂
  obtain ⟨hR, hW, hC, hS⟩ := S
  have st₁ : ∀ p, stack (shrink e₁ B) p → stack e₁ p :=
    stack_shrink le₁ (by have := A₁.stackFits; omega) A₁.stackFits.2
  have st₂ : ∀ p, stack (shrink e₂ B) p → stack e₂ p :=
    stack_shrink le₂ (by have := A₂.stackFits; omega) A₂.stackFits.2
  have E : MerkleRec.SameEnv e₁ e₂ := same
  have db : ∀ w, dataBytes e₁ w (observe e₁.cpu (t₁.map Prod.snd)) =
      dataBytes e₂ w (observe e₂.cpu (t₂.map Prod.snd)) := by
    intro w
    rw [MerkleRec.dataBytes_sub (e := e₁) (ce := shrink e₁ B) rfl st₁ w,
      MerkleRec.dataBytes_sub (e := e₂) (ce := shrink e₂ B) rfl st₂ w]
    have hd : dataBytes (shrink e₁ B) w (observe (shrink e₁ B).cpu (t₁.map Prod.snd)) =
        dataBytes (shrink e₂ B) w (observe (shrink e₂ B).cpu (t₂.map Prod.snd)) := by
      cases w
      · exact hR
      · exact hW
    have o₁ : (shrink e₁ B).cpu = e₁.cpu := rfl
    have o₂ : (shrink e₂ B).cpu = e₂.cpu := rfl
    rw [o₁, o₂] at hd
    rw [hd]
    apply List.filter_congr
    intro p _
    simp only [decide_eq_decide.mpr (E.stack p)]
  exact ⟨db false, db true, hC, hS⟩

end Ssz.X86_64.ssz_encode_value
