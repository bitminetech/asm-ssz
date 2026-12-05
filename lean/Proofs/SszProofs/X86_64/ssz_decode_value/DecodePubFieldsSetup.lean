import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsFirst
import SszProofs.X86_64.ssz_decode_value.PathF8

/-! In pass one, both executions of the fixed-field preparation reach the same child arguments. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF (FSt fa)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

structure FixedFieldChildAt (e : Env) (m : Bytes) (a : Args) (u v : Cpu)
    (V : Nat → Val) (k base : Nat) (f : TypeField) (s : DState) : Prop where
  call : CallAt e m a v 1014 f.node ⟨base + f.memOffset, base, formPlace⟩ (nodeRec (D m a) f.node).sszSize s
  fs : FSt e m a v V s
  baseReg : v.regs.get .r14 = u.regs.get .r14
  scopeReg : v.regs.get .rbp = u.regs.get .rbp

set_option maxHeartbeats 4000000 in
theorem fixed_field_setup_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {s₁ s₂ : DState} {k base : Nat} {f : TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : FirstChecked e₁ m₁ a u₁ V₁ k s₁) (L₂ : FirstChecked e₂ m₂ a u₂ V₂ k s₂)
    (g₁ : Cc.e.eval u₁.flags = true) (g₂ : Cc.e.eval u₂.flags = true)
    (hk₁ : (nd m₁ a).kind = kindContainer) (hk₂ : (nd m₂ a).kind = kindContainer)
    (f₁ : f = fieldAt m₁ (fa m₁ a k)) (f₂ : f = fieldAt m₂ (fa m₂ a k))
    (len₁ : k < (nd m₁ a).length) (len₂ : k < (nd m₂ a).length)
    (j₁ : f.node < (D m₁ a).nodesCount) (j₂ : f.node < (D m₂ a).nodesCount)
    (b₁ : u₁.regs.get .r14 = nv base) (b₂ : u₂.regs.get .r14 = nv base)
    (top₁ : TopCall m₁ a f.node ⟨base + f.memOffset, base, formPlace⟩ (nodeRec (D m₁ a) f.node).sszSize s₁)
    (top₂ : TopCall m₂ a f.node ⟨base + f.memOffset, base, formPlace⟩ (nodeRec (D m₂ a) f.node).sszSize s₂) :
    ∃ t₁ v₁ W₁ t₂ v₂ W₂, DPiece e₁ m₁ a u₁ v₁ t₁ 15 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 15 ∧
      FixedFieldChildAt e₁ m₁ a u₁ v₁ W₁ k base f s₁ ∧ FixedFieldChildAt e₂ m₂ a u₂ v₂ W₂ k base f s₂ ∧
      (∀ off ∈ [0x48, 0x58, 0x60, 0x68], W₁ off = V₁ off ∧ W₂ off = V₂ off) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨p₁, w₁, P₁, F₁, ip₁, R₁, _, _⟩ :=
    h₁.pf_jt L₁.fs (j := 919) (T := 958) i919_l (by decide) (by rw [offset_eq]; rfl) L₁.pc g₁
  obtain ⟨p₂, w₂, P₂, F₂, ip₂, R₂, _, _⟩ :=
    h₂.pf_jt L₂.fs (j := 919) (T := 958) i919_l (by decide) (by rw [offset_eq]; rfl) L₂.pc g₂
  have rcx₁ : w₁.regs.get .rcx = nv (fa m₁ a k) := by rw [R₁, L₁.address]
  have rcx₂ : w₂.regs.get .rcx = nv (fa m₂ a k) := by rw [R₂, L₂.address]
  have base₁ : w₁.regs.get .r14 = nv base := by rw [R₁, b₁]
  have base₂ : w₂.regs.get .r14 = nv base := by rw [R₂, b₂]
  have fit₁ := (Ssz.Proofs.Reference.DecodeRequests2.top_fit m₁ a h₁.entry top₁).1
  have fit₂ := (Ssz.Proofs.Reference.DecodeRequests2.top_fit m₂ a h₂.entry top₂).1
  obtain ⟨q₁, v₁, W₁, Q₁, C₁, G₁, a₁, b₁', c₁, d₁, rr₁, code₁, acc₁⟩ :=
    h₁.pf_f42_setup_observed h₁.regionOffStack hk₁ f₁ len₁ j₁ F₁ ip₁ rcx₁ base₁ top₁ fit₁
  obtain ⟨q₂, v₂, W₂, Q₂, C₂, G₂, a₂, b₂', c₂, d₂, rr₂, code₂, acc₂⟩ :=
    h₂.pf_f42_setup_observed h₂.regionOffStack hk₂ f₂ len₂ j₂ F₂ ip₂ rcx₂ base₂ top₂ fit₂
  have B₁ := PF.mapped_piece P₁ L₁.fs.core L₁.pc i919_l
  have B₂ := PF.mapped_piece P₂ L₂.fs.core L₂.pc i919_l
  have A₁ : accessList (observe u₁ (p₁.map Prod.snd)) = [] := by simp [B₁, observe, accessList, accessOf_jcc]
  have A₂ : accessList (observe u₂ (p₂.map Prod.snd)) = [] := by simp [B₂, observe, accessList, accessOf_jcc]
  have S : SameObs e₁ e₂ (observe u₁ (p₁.map Prod.snd)) (observe u₂ (p₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E B₁ B₂
    · intro i hi
      have : i = i919 := List.mem_singleton.mp hi
      subst i
      rfl
    · rw [B₁] at A₁
      rw [B₂] at A₂
      rw [A₁, A₂]
  have T : SameObs e₁ e₂ (observe w₁ (q₁.map Prod.snd)) (observe w₂ (q₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E code₁ code₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [code₁] at acc₁
      rw [code₂] at acc₂
      have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      have node : (D m₂ a).nodeAddr f.node = (D m₁ a).nodeAddr f.node :=
        Ssz.Proofs.Reference.Frame.nodeAddr_same
          (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) _
      rw [acc₁, acc₂, A.fieldAddr h₁.entry, node, sp]
  have reg₁ (r : GPR) (a₁ : r ≠ .r8) (a₂ : r ≠ .rsi) (a₃ : r ≠ .r9) (a₄ : r ≠ .rdi)
      (a₅ : r ≠ .rdx) (a₆ : r ≠ .rcx) : v₁.regs.get r = u₁.regs.get r := by
    rw [rr₁ _ a₁ a₂ a₃ a₄ a₅ a₆, R₁]
  have reg₂ (r : GPR) (a₁ : r ≠ .r8) (a₂ : r ≠ .rsi) (a₃ : r ≠ .r9) (a₄ : r ≠ .rdi)
      (a₅ : r ≠ .rdx) (a₆ : r ≠ .rcx) : v₂.regs.get r = u₂.regs.get r := by
    rw [rr₂ _ a₁ a₂ a₃ a₄ a₅ a₆, R₂]
  refine ⟨_, _, _, _, _, _, P₁.append Q₁, P₂.append Q₂,
    ⟨C₁, G₁, reg₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      reg₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨C₂, G₂, reg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      reg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ?_, SameObs.run_app P₁.run P₂.run S T⟩
  intro off q
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q
  rcases q with rfl | rfl | rfl | rfl
  · exact ⟨a₁, a₂⟩
  · exact ⟨b₁', b₂'⟩
  · exact ⟨c₁, c₂⟩
  · exact ⟨d₁, d₂⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
