import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsHead

/-! The first pass reads the same field record and makes the same fixed/variable decision. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF (FSt)

private theorem field_of_list_eq {xs ys : List TypeField} (eq : ys = xs) (k : Nat)
    (hx : k < xs.length) (hy : k < ys.length) : ys.get ⟨k, hy⟩ = xs.get ⟨k, hx⟩ := by
  subst ys
  rfl

set_option maxHeartbeats 1500000 in
theorem InputsAgree.fieldRecord {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) (kind : (nd m₁ a).kind = kindContainer) {k : Nat}
    (h₁ : k < (PF.fsl m₁ a).length) (h₂ : k < (PF.fsl m₂ a).length) :
    (PF.fsl m₂ a).get ⟨k, h₂⟩ = (PF.fsl m₁ a).get ⟨k, h₁⟩ :=
  @field_of_list_eq (PF.fsl m₁ a) (PF.fsl m₂ a) (A.fieldList h kind) k h₁ h₂

structure FirstChecked (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val)
    (field : Nat) (s : DState) : Prop where
  fs : FSt e m a u V s
  pc : u.rip = pcOf dv e.link 919
  address : u.regs.get .rcx = nv (PF.fa m a field)

set_option maxHeartbeats 3500000 in
theorem first_field_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {v k : Nat} {s₁ s₂ p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : P41 e₁ m₁ a u₁ V₁ v p₁ k s₁) (L₂ : P41 e₂ m₂ a u₂ V₂ v p₂ k s₂)
    (lt₁ : k < (PF.fsl m₁ a).length) (lt₂ : k < (PF.fsl m₂ a).length) :
    ∃ t₁ w₁ t₂ w₂, DPiece e₁ m₁ a u₁ w₁ t₁ 4 ∧ DPiece e₂ m₂ a u₂ w₂ t₂ 4 ∧
      FirstChecked e₁ m₁ a w₁ V₁ k s₁ ∧ FirstChecked e₂ m₂ a w₂ V₂ k s₂ ∧
      (∀ g, g ≠ .rcx → w₁.regs.get g = u₁.regs.get g) ∧ (∀ g, g ≠ .rcx → w₂.regs.get g = u₂.regs.get g) ∧
      Cc.e.eval w₁.flags = decide ((PF.fsl m₁ a)[k].flags % 2 = 0) ∧
      Cc.e.eval w₂.flags = decide ((PF.fsl m₁ a)[k].flags % 2 = 0) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, w₁, P₁, C₁, ip₁, addr₁, regs₁, flag₁, I₁, O₁⟩ :=
    @Setup.pf_f41_head_observed e₁ m₁ a h₁ L₁.hF.1 u₁ V₁ v p₁ s₁ k L₁ lt₁
  obtain ⟨t₂, w₂, P₂, C₂, ip₂, addr₂, regs₂, flag₂, I₂, O₂⟩ :=
    @Setup.pf_f41_head_observed e₂ m₂ a h₂ L₂.hF.1 u₂ V₂ v p₂ s₂ k L₂ lt₂
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry L₁.hF.1 k lt₁ lt₂
  simp only [List.get_eq_getElem, Fin.val_mk] at recEq
  rw [recEq] at flag₂
  refine ⟨_, _, _, _, P₁, P₂, ⟨C₁, ip₁, addr₁⟩, ⟨C₂, ip₂, addr₂⟩, regs₁, regs₂, flag₁, flag₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at O₁
    rw [I₂] at O₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [O₁, O₂, sp, A.fieldAddr h₁.entry]

end Ssz.X86_64.ssz_decode_value.DecodePub
