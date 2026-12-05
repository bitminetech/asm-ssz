import SszProofs.X86_64.ssz_decode_value.DecodePubRemaining
import SszProofs.X86_64.ssz_decode_value.PathF5

/-! Both measurement runs initialize the same field table and pass-one bounds. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.Frame (descSame_of_agree fieldAddr_same u64_in)

theorem InputsAgree.fieldAddr {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) (k : Nat) : PF.fa m₂ a k = PF.fa m₁ a k := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h
  unfold PF.fa
  rw [node]
  exact fieldAddr_same (descSame_of_agree h.1.1 A.descriptor) _

theorem InputsAgree.fieldList {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) (kind : (nd m₁ a).kind = kindContainer) : PF.fsl m₂ a = PF.fsl m₁ a := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h
  have desc : Ssz.Proofs.Reference.Frame.DescSame (D m₁ a) (D m₂ a) :=
    descSame_of_agree h.1.1 A.descriptor
  have fits := PF.fcount h kind
  unfold PF.fsl fieldRecs
  rw [node]
  apply List.map_congr_left
  intro k hk
  have lt₁ : (nd m₁ a).element + k < (D m₁ a).fieldsCount := by have := List.mem_range.mp hk; omega
  have lt₂ : (nd m₁ a).element + k < (D m₂ a).fieldsCount := by rw [desc.fieldsCount]; exact lt₁
  have field := desc.field ((nd m₁ a).element + k)
  unfold Descriptor.field? at field
  rw [if_pos lt₂, if_pos lt₁] at field
  exact Option.some.inj field

private theorem initial_fields {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {v : Nat} {s : DState} (L : FieldsState e m a u v s) :
    ∃ t w V, DPiece e m a u w t 11 ∧ P41 e m a w V v s 0 s ∧
      t.map Prod.snd = [i842, i847, i851, i855, i860, i865, i869, i872, i877, i881, i886] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.node + 0x10#64, 8⟩, ⟨false, nv a.ctx + 0x8#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩,
          ⟨false, nv a.node + 0x8#64, 8⟩, ⟨true, SP e + 0x68#64, 8⟩, ⟨false, nv a.cursor + 0#64, 8⟩,
          ⟨true, SP e + 0x58#64, 8⟩, ⟨true, SP e + 0x60#64, 8⟩] := by
  obtain ⟨t, w, V, P, F, ip, addr, last, startPos, zero, regs, I, O⟩ :=
    h.pf_head_observed h.regionOffStack L.atFields.1 L.core L.cursor L.pc
  have sPos : s.pos = pos m a := by
    rcases L.atFields.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have within : s.pos ≤ endAddr m a := by rw [sPos]; exact pe_of_entry h.entry
  exact ⟨_, _, _, P, ⟨F, ip, L.atFields, Nat.zero_le _, by simp [decFixedPass, pure, Except.pure], by simp, within,
    by rw [regs _ (by decide) (by decide), L.dest], by rw [regs _ (by decide) (by decide), L.scope],
    addr, startPos, by rw [zero]; rfl, last⟩, I, O⟩

theorem fields_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {v : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : FieldsState e₁ m₁ a u₁ v s₁) (L₂ : FieldsState e₂ m₂ a u₂ v s₂) :
    ∃ t₁ w₁ V₁ t₂ w₂ V₂, DPiece e₁ m₁ a u₁ w₁ t₁ 11 ∧ DPiece e₂ m₂ a u₂ w₂ t₂ 11 ∧
      P41 e₁ m₁ a w₁ V₁ v s₁ 0 s₁ ∧ P41 e₂ m₂ a w₂ V₂ v s₂ 0 s₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, w₁, V₁, P₁, C₁, I₁, O₁⟩ := initial_fields h₁ L₁
  obtain ⟨t₂, w₂, V₂, P₂, C₂, I₂, O₂⟩ := initial_fields h₂ L₂
  refine ⟨_, _, _, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at O₁
    rw [I₂] at O₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [O₁, O₂, sp]

end Ssz.X86_64.ssz_decode_value.DecodePub
