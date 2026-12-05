import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_deserialize.PubTop
import SszProofs.X86_64.ssz_deserialize.PreCall2

/-! The fixed- and variable-size blocks that prepare the decoder arguments have public access lists. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (fixB varB fixB_straight varB_straight fixB_plain varB_plain fixB_access varB_access rebuild_block piece_trace_eq)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

theorem fix_pre_x (S : PreSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0xe9 + o) w)
    (hb : Big m a) (hs : (rootNode m a.type).sszSize ≠ 0) :
    ∃ tr f, SPiece e m a w f tr 8 ∧ AtCall r e m a wr X v (0x10d + o) 0 f ∧ tr.map Prod.snd = fixB := by
  have rm := h.room
  have text := h.mm_text hu.mm
  obtain ⟨tr, f, p, aCall⟩ := h.fix_pre S hu hb hs
  obtain ⟨t, R, I⟩ := rebuild_block r S.member e.link (0xe9 + o) fixB S.l_fixB w hu.rip
    (fixB_straight w hu.live e.link text (fun k hk => by
      have k8 : k ≤ 0x28 := by simp at hk; omega
      rw [hu.rsp, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) from rfl, nv_nv]
      exact h.textApart_stack _ (by omega) (by omega)))
  obtain rfl := piece_trace_eq p R (by rw [← List.length_map (f := Prod.snd) (as := t), I]; rfl)
  exact ⟨_, f, p, aCall, I⟩

theorem var_pre_x (S : PreSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0x123 + o) w)
    (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0) :
    ∃ tr f, SPiece e m a w f tr 5 ∧ AtCall r e m a wr X v (0x13a + o) 2 f ∧ tr.map Prod.snd = varB := by
  have rm := h.room
  have text := h.mm_text hu.mm
  obtain ⟨tr, f, p, aCall⟩ := h.var_pre S hu hb hs
  obtain ⟨t, R, I⟩ := rebuild_block r S.member e.link (0x123 + o) varB S.l_varB w hu.rip
    (varB_straight w hu.live e.link text (fun k hk => by
      have k8 : k ≤ 0x10 := by simp at hk; omega
      rw [hu.rsp, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) from rfl, nv_nv]
      exact h.textApart_stack _ (by omega) (by omega)))
  obtain rfl := piece_trace_eq p R (by rw [← List.length_map (f := Prod.snd) (as := t), I]; rfl)
  exact ⟨_, f, p, aCall, I⟩

end Setup

section
variable {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {o wr v : Nat} {X₁ X₂ : Address → Prop}

theorem fix_pre_same (S : PreSite r o) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hs : (rootNode m₁ a.type).sszSize ≠ 0) {w₁ w₂ : Cpu}
    (hu₁ : TOut r e₁ m₁ a wr X₁ v (0xe9 + o) w₁) (hu₂ : TOut r e₂ m₂ a wr X₂ v (0xe9 + o) w₂) :
    ∃ tr₁ f₁ tr₂ f₂, SPiece e₁ m₁ a w₁ f₁ tr₁ 8 ∧ SPiece e₂ m₂ a w₂ f₂ tr₂ 8 ∧
      AtCall r e₁ m₁ a wr X₁ v (0x10d + o) 0 f₁ ∧ AtCall r e₂ m₂ a wr X₂ v (0x10d + o) 0 f₂ ∧
      SameObs e₁ e₂ (observe w₁ (tr₁.map Prod.snd)) (observe w₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, f₁, p₁, c₁, i₁⟩ := h₁.fix_pre_x S hu₁ hb₁ hs
  obtain ⟨tr₂, f₂, p₂, c₂, i₂⟩ := h₂.fix_pre_x S hu₂ hb₂ (by rwa [A.rootNode h₁.desc_valid])
  refine ⟨_, _, _, _, p₁, p₂, c₁, c₂, ssz_subtree_root.sameObs_block E i₁ i₂ (fun i hi => (fixB_plain i hi).2) ?_⟩
  rw [fixB_access w₁ hu₁.live, fixB_access w₂ hu₂.live, hu₁.r12, hu₂.r12, A.rootAddr h₁.desc_valid, hu₁.rsp, hu₂.rsp]
  unfold SP
  rw [E.rsp]

theorem var_pre_same (S : PreSite r o) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hs : (rootNode m₁ a.type).sszSize = 0) {w₁ w₂ : Cpu}
    (hu₁ : TOut r e₁ m₁ a wr X₁ v (0x123 + o) w₁) (hu₂ : TOut r e₂ m₂ a wr X₂ v (0x123 + o) w₂) :
    ∃ tr₁ f₁ tr₂ f₂, SPiece e₁ m₁ a w₁ f₁ tr₁ 5 ∧ SPiece e₂ m₂ a w₂ f₂ tr₂ 5 ∧
      AtCall r e₁ m₁ a wr X₁ v (0x13a + o) 2 f₁ ∧ AtCall r e₂ m₂ a wr X₂ v (0x13a + o) 2 f₂ ∧
      SameObs e₁ e₂ (observe w₁ (tr₁.map Prod.snd)) (observe w₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, f₁, p₁, c₁, i₁⟩ := h₁.var_pre_x S hu₁ hb₁ hs
  obtain ⟨tr₂, f₂, p₂, c₂, i₂⟩ := h₂.var_pre_x S hu₂ hb₂ (by rwa [A.rootNode h₁.desc_valid])
  refine ⟨_, _, _, _, p₁, p₂, c₁, c₂, ssz_subtree_root.sameObs_block E i₁ i₂ (fun i hi => (varB_plain i hi).2) ?_⟩
  rw [varB_access w₁ hu₁.live, varB_access w₂ hu₂.live, hu₁.rsp, hu₂.rsp]
  unfold SP
  rw [E.rsp]

end

end Ssz.X86_64.ssz_deserialize
