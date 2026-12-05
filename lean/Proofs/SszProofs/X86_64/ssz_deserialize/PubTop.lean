import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_deserialize.PubHead
import SszProofs.X86_64.ssz_deserialize.Top4

/-! Observations of the first DE_TOP block, through the branch on the root's fixed size. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (zeroR15 topT jcc8 topT_straight topT_facts topT_access topT_plain rebuild_block piece_trace_eq)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem zero_x {r : Routine} (hm : r ∈ routines) (l : listed r 0x88 [zeroR15] = true)
    {u : Cpu} (hu : AtC r e m a u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 1 ∧ TIn r e m a 0 0 (CtxBytes a) 0 w ∧ tr.map Prod.snd = [zeroR15] := by
  obtain ⟨tr, w, p, out⟩ := h.zero_piece hm l hu hb
  have text := h.mm_text (h.atc_mm hu hb)
  obtain rfl := piece_trace_eq p (one_run r hm e.link 0x88 zeroR15 l u hu.rip hu.live text) rfl
  exact ⟨_, w, p, out, rfl⟩

theorem top_x {r : Routine} {o wr v : Nat} {X : Address → Prop} {u : Cpu}
    (S : TopSite r o) (hu : TIn r e m a o wr X v u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 13 ∧
      ((rootNode m a.type).sszSize ≠ 0 → TOut r e m a wr X v (0xbf + o) w) ∧
      ((rootNode m a.type).sszSize = 0 → TOut r e m a wr X v (0x123 + o) w) ∧
      tr.map Prod.snd = topT ++ [jcc8 .e 0x64] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have text := h.mm_text hu.mm
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have straight := topT_straight u hu.live e.link text
    (fun k hk => by
      simp only [List.mem_singleton] at hk
      subst k
      rw [hu.rbx, nv_nv]
      exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega)))
    (fun k hk => by
      have k8 : k ≤ 0x20 := by simp at hk; omega
      rw [hu.rsp, spv, nv_nv]
      exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨tr, w, p, hf, hv⟩ := h.top_piece S hu hb
  obtain ⟨t, R, instrs⟩ := rebuild_block r S.member e.link (0x8b + o) topT S.l_top u hu.rip straight
  obtain ⟨live, rip, mem, _, _, _, _, _, _, _⟩ := topT_facts u hu.live
  have pc : (runBlock topT u).rip = pcOf r e.link (0xbd + o) := by
    rw [rip, hu.rip, pcOf_next]
    exact congrArg (pcOf r e.link) (by omega)
  have text' : TextLoaded e.link (runBlock topT u).mem := by
    rw [mem]
    exact h.mm_text (h.topM_mm hu hb).1
  have br := one_run r S.member e.link (0xbd + o) (jcc8 .e 0x64) S.l_je _ pc live text'
  obtain rfl := piece_trace_eq p (R.append br) (by
    simp only [List.length_append, List.length_singleton]
    rw [← List.length_map (f := Prod.snd) (as := t), instrs]
    rfl)
  exact ⟨_, w, p, hf, hv, by simp only [List.map_append, instrs, List.map_cons, List.map_nil]⟩

end Setup

theorem zero_same {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (hm : r ∈ routines) (l : listed r 0x88 [zeroR15] = true)
    {u₁ u₂ : Cpu} (hu₁ : AtC r e₁ m₁ a u₁) (hu₂ : AtC r e₂ m₂ a u₂)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) :
    ∃ tr₁ w₁ tr₂ w₂, SPiece e₁ m₁ a u₁ w₁ tr₁ 1 ∧ SPiece e₂ m₂ a u₂ w₂ tr₂ 1 ∧
      TIn r e₁ m₁ a 0 0 (CtxBytes a) 0 w₁ ∧ TIn r e₂ m₂ a 0 0 (CtxBytes a) 0 w₂ ∧
      SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, w₁, p₁, in₁, i₁⟩ := h₁.zero_x hm l hu₁ hb₁
  obtain ⟨tr₂, w₂, p₂, in₂, i₂⟩ := h₂.zero_x hm l hu₂ hb₂
  exact ⟨_, _, _, _, p₁, p₂, in₁, in₂, ssz_subtree_root.sameObs_block E i₁ i₂
    (fun i hi => by simp only [List.mem_singleton] at hi; subst i; rfl)
    (by simp [observe, accessList, zeroR15, accessOf_binRegReg])⟩

theorem top_same {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {o wr v : Nat} {X₁ X₂ : Address → Prop} {u₁ u₂ : Cpu}
    (S : TopSite r o) (hu₁ : TIn r e₁ m₁ a o wr X₁ v u₁) (hu₂ : TIn r e₂ m₂ a o wr X₂ v u₂)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) :
    ∃ tr₁ w₁ tr₂ w₂, SPiece e₁ m₁ a u₁ w₁ tr₁ 13 ∧ SPiece e₂ m₂ a u₂ w₂ tr₂ 13 ∧
      ((rootNode m₁ a.type).sszSize ≠ 0 →
        TOut r e₁ m₁ a wr X₁ v (0xbf + o) w₁ ∧ TOut r e₂ m₂ a wr X₂ v (0xbf + o) w₂) ∧
      ((rootNode m₁ a.type).sszSize = 0 →
        TOut r e₁ m₁ a wr X₁ v (0x123 + o) w₁ ∧ TOut r e₂ m₂ a wr X₂ v (0x123 + o) w₂) ∧
      SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, w₁, p₁, f₁, v₁, i₁⟩ := h₁.top_x S hu₁ hb₁
  obtain ⟨tr₂, w₂, p₂, f₂, v₂, i₂⟩ := h₂.top_x S hu₂ hb₂
  have node := A.rootNode h₁.desc_valid
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, p₁, p₂, fun n => ⟨f₁ n, f₂ (by rwa [node])⟩,
    fun z => ⟨v₁ z, v₂ (by rwa [node])⟩, ssz_subtree_root.sameObs_block E i₁ i₂ ?_ ?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (topT_plain i hi).2
    · simp only [List.mem_singleton] at hi
      subst i
      rfl
  · rw [observe_append, observe_append, accessList_append, accessList_append, topT_access u₁ hu₁.live,
      topT_access u₂ hu₂.live, hu₁.r13, hu₂.r13, hu₁.rbx, hu₂.rbx, hu₁.rsp, hu₂.rsp,
      hu₁.r12, hu₂.r12, A.rootAddr h₁.desc_valid, sp]
    simp [observe, accessList, jcc8, accessOf_jcc]

end Ssz.X86_64.ssz_deserialize
