import SszProofs.X86_64.ssz_deserialize.PubWrite
import SszProofs.X86_64.ssz_deserialize.CallD

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup topArgs top_nums deSlot deState)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_hash_tree_root (u64_of_read)
open Ssz.X86_64.DeSer (DecSite mcD cenvD slN curN callI decodePublicBytes DecodeMeasureTrace bmachine)

theorem callee_args_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    cargs m₂ a e₂ = cargs m₁ a e₁ := by
  have nd := A.rootAddr hv
  unfold rootAddr at nd
  unfold cargs topArgs slN curN
  rw [← E.rsp, nd]

set_option maxHeartbeats 3000000 in
set_option linter.constructorNameAsVariable false in
/-- The top measure walk's status and final cursor values depend on the public input. -/
theorem mwalk_same {e : Env} {m₁ m₂ : Bytes} {a : Args} (h : Setup e m₁ a)
    (A : InputsAgree m₁ m₂ a) : Ssz.Proofs.Reference.Frame.SameRun (mwalk m₁ a) (mwalk m₂ a) := by
  have valid := h.desc_valid
  obtain ⟨_, _, _, _, _, _, _, root, _, _, wf, _, _⟩ := valid
  have hD := descSame_of_agree h.desc_valid A.descriptor
  have nr := nodeRec_same hD root
  have slot : deSlot (descriptorAt m₂ a.type) 0 = deSlot (descriptorAt m₁ a.type) 0 := by
    unfold deSlot
    rw [hD.root, nr]
  have state : deState (descriptorAt m₂ a.type) 0 (startOf m₁ a) =
      deState (descriptorAt m₁ a.type) 0 (startOf m₁ a) := by
    unfold deState
    rw [hD.root, nr]
  have bytes : SameBytes m₁ m₂ (startOf m₁ a) (startOf m₁ a + countOf m₁ a - startOf m₁ a) := by
    rw [Nat.add_sub_cancel_left]
    exact A.serialized
  have form : (deSlot (descriptorAt m₁ a.type) 0).form = formPlace ∨
      ((nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize = 0 ∧
        ((deSlot (descriptorAt m₁ a.type) 0).form = formNested ∨
         (deSlot (descriptorAt m₁ a.type) 0).form = formTop)) := by
    unfold deSlot
    split
    · exact Or.inl rfl
    · rename_i hz
      exact Or.inr ⟨by by_contra n; exact hz n, Or.inr rfl⟩
  have part : (deSlot (descriptorAt m₁ a.type) 0).form = formPlace →
      (nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize = 0 →
      (deSlot (descriptorAt m₁ a.type) 0).p + 16 ≤ (deState (descriptorAt m₁ a.type) 0 (startOf m₁ a)).next := by
    intro place zero
    unfold deSlot at place
    rw [if_neg (by simp [zero])] at place
    exact absurd place (by decide)
  unfold mwalk
  rw [A.start, A.count, hD.root, slot, state]
  exact decWalk_frame h.desc_valid A.descriptor bytes root (by omega) form wf part

set_option maxHeartbeats 3000000 in
/-- If the measured decoder has a public trace, a pair of caller measurement calls has
the same observations, including the caller's call instruction. -/
theorem measure_pair_trace {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (D : DecodeMeasureTrace) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {X₁ X₂ : Address → Prop} {j form : Nat} (S : DecSite r j)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {w₁ w₂ f₁ f₂ : Cpu}
    (c₁ : AtCall r e₁ m₁ a 0 X₁ 0 j form w₁) (c₂ : AtCall r e₂ m₂ a 0 X₂ 0 j form w₂)
    (hform : form = (deSlot (descriptorAt m₁ a.type) 0).form)
    {tr₁ tr₂ : List (Val × Instr)}
    (M₁ : MeasureCall e₁ m₁ a S.dc w₁ f₁ tr₁) (M₂ : MeasureCall e₂ m₂ a S.dc w₂ f₂ tr₂) :
    SameObs e₁ e₂ (observe w₁ (tr₁.map Prod.snd)) (observe w₂ (tr₂.map Prod.snd)) ∧
      tr₁.length = tr₂.length := by
  have dm := descSame_of_agree h₁.desc_valid A.descriptor
  have rn := nodeRec_same dm h₁.desc_valid.2.2.2.2.2.2.2.1
  have form₂ : form = (deSlot (descriptorAt m₂ a.type) 0).form := by
    unfold deSlot
    rw [dm.root, rn]
    exact hform
  have T₁ := h₁.topSetup S hb₁ w₁ c₁ (Or.inl rfl) (by decide) hform (fun _ => by
    rw [Nat.zero_add, h₁.rootNode_eq]
    exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m₁ (rootAddr m₁ a + 32))
  have T₂ := h₂.topSetup S hb₂ w₂ c₂ (Or.inl rfl) (by decide) form₂ (fun _ => by
    rw [Nat.zero_add, h₂.rootNode_eq]
    exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m₂ (rootAddr m₂ a + 32))
  have word₁ := (h₁.mc_ctx S hb₁ w₁ c₁).write
  have word₂ := (h₂.mc_ctx S hb₂ w₂ c₂).write
  obtain ⟨min₁, fit₁, _⟩ := h₁.scr_big hb₁
  obtain ⟨min₂, fit₂, _⟩ := h₂.scr_big hb₂
  have wr₁ : ctxWrite (mcD S.dc w₁) (a.scratch + 96) = 0 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact word₁)
  have wr₂ : ctxWrite (mcD S.dc w₂) (a.scratch + 96) = 0 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact word₂)
  obtain ⟨B₁, ext₁, rfl, b₁, en₁, ad₁, ex₁⟩ := M₁
  obtain ⟨B₂, ext₂, rfl, b₂, en₂, ad₂, ex₂⟩ := M₂
  have sl : slN e₂ = slN e₁ := by unfold slN; rw [E.rsp]
  have cur : curN e₂ = curN e₁ := by unfold curN; rw [E.rsp]
  have bsame : B₁ = B₂ := by
    have a₁ : B₁ = ssz_decode_value.boundW (mcD S.dc w₁) (cargs m₁ a e₁) := ad₁.2
    have a₂ : B₂ = ssz_decode_value.boundW (mcD S.dc w₂) (cargs m₂ a e₂) := ad₂.2
    rw [a₁, a₂]
    unfold cargs
    rw [sl, cur]
    rw [sl, cur] at T₂
    exact top_bound_same (room := 0) T₁ T₂ A.descriptor
  have cenv : SameEnv (cenvD e₁ S.dc w₁ B₁) (cenvD e₂ S.dc w₂ B₂) :=
    ⟨E.link, by rw [h₁.cenv_rsp S w₁ c₁, h₂.cenv_rsp S w₂ c₂, E.rsp], bsame⟩
  have ea := callee_args_same E A h₁.desc_valid
  have t := D _ _ _ _ (cargs m₁ a e₁) _ _ _ _ en₁ (ea ▸ en₂) ad₁ (ea ▸ ad₂)
    wr₁ wr₂ cenv (topCallsAgree (room := 0) h₁ h₂ E A hp S hb₁ hb₂ c₁ c₂ T₁ T₂) ex₁ ex₂
  have cs := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callI S.dc) (i₂ := callI S.dc)
    t cenv E rfl rfl (h₁.cstack_sub S w₁ c₁ b₁) (h₂.cstack_sub S w₂ c₂ b₂)
    (by simp only [callI, accessOf_call, c₁.rsp, c₂.rsp]; unfold SP; rw [E.rsp])
    (by simp only [callI, callName]; rw [c₁.rip, c₂.rip, E.link])
  exact ⟨cs.1, congrArg Nat.succ cs.2⟩

end Ssz.X86_64.ssz_deserialize
