import SszProofs.X86_64.ssz_deserialize.WriteCall
import SszProofs.X86_64.ssz_deserialize.PubCall

/-! The native writing call as a paired observation of the decoder. -/
namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup topArgs top_nums topRoom deSlot)
open Ssz.X86_64.DeSer (DecSite mcD cenvD slN curN callI decodePublicBytes)
open Ssz.X86_64.ssz_decode_value (machineW)

private abbrev DecodeArgs := Ssz.Contract.DecodeValue.Args

/-- The public trace for an admissible writing decoder on initialized public inputs. -/
def DecodeWriteTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : DecodeArgs) (f₁ f₂ : Cpu)
    (r₁ r₂ : Ssz.Contract.Run),
    Ssz.Contract.DecodeValue.entry m₁ a → Ssz.Contract.DecodeValue.entry m₂ a →
    machineW.admissible e₁ m₁ a → machineW.admissible e₂ m₂ a →
    Ssz.Contract.DecodeValue.writes m₁ a = true → Ssz.Contract.DecodeValue.writes m₂ a = true →
    SameEnv e₁ e₂ → (∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p) →
    Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → MerkleRec.SameRun r₁ r₂

private theorem topRoomSame {m₁ m₂ : Bytes} {d size : Nat}
    (hd : DescriptorValid m₁ d) (A : AgreeOn (descriptorBytes m₁ d) m₁ m₂) :
    topRoom (descriptorAt m₂ d) size = topRoom (descriptorAt m₁ d) size := by
  have desc := descSame_of_agree hd A
  have nr := nodeRec_same desc hd.2.2.2.2.2.2.2.1
  unfold topRoom
  rw [desc.root, nr]

private theorem writerArgsSame {m₁ m₂ : Bytes} {a : Args} {e₁ e₂ : Env} {size : Nat}
    (A : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) (E : SameEnv e₁ e₂) :
    writeArgs m₂ a e₂ size = writeArgs m₁ a e₁ size := by
  have nd := A.rootAddr hv
  unfold rootAddr at nd
  unfold writeArgs topArgs slN curN
  rw [← E.rsp, nd, topRoomSame hv A.descriptor]

section
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

theorem top_bound_same {m₁ m₂ mc₁ mc₂ : Bytes} {d ctx sl c start₁ start₂ count₁ count₂ v nx₁ nx₂ room : Nat}
    (T₁ : TopSetup m₁ mc₁ d ctx sl c start₁ count₁ v nx₁)
    (T₂ : TopSetup m₂ mc₂ d ctx sl c start₂ count₂ v nx₂)
    (desc : AgreeOn (descriptorBytes m₁ d) m₁ m₂) :
    ssz_decode_value.boundW mc₁ (topArgs m₁ d ctx sl c room) =
      ssz_decode_value.boundW mc₂ (topArgs m₂ d ctx sl c room) := by
  have hD := descSame_of_agree T₁.valid desc
  obtain ⟨D₁, i₁, s₁, _⟩ := top_nums (room := room) T₁
  obtain ⟨D₂, i₂, s₂, _⟩ := top_nums (room := room) T₂
  have mcD := D₁.symm.trans (hD.trans D₂)
  have root := T₁.valid.2.2.2.2.2.2.2.1
  have nr := nodeRec_same hD root
  have fit : (descriptorAt m₁ d).root < (descriptorAt mc₁ d).nodesCount := by
    rw [D₁.nodesCount]
    exact root
  have slot : deSlot (descriptorAt m₂ d) v = deSlot (descriptorAt m₁ d) v := by
    unfold deSlot
    rw [hD.root, nr]
  unfold ssz_decode_value.boundW
  rw [i₁, i₂, s₁, s₂, hD.root, slot]
  unfold Ssz.Contract.DecodeValue.D topArgs levelsOf Ssz.Contract.DecodeValue.extra
  rw [fuel_same mcD, info_same mcD, nodeRec_same mcD fit]

end



/-- Relate the caller observations for the native write call using the writing decoder trace. -/
theorem writePairTrace {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (D : DecodeWriteTrace) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {X₁ X₂ : Address → Prop} {j form size : Nat} (S : DecSite r j)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {w₁ w₂ f₁ f₂ : Cpu}
    (c₁ : AtCall r e₁ m₁ a 1 X₁ a.value j form w₁) (c₂ : AtCall r e₂ m₂ a 1 X₂ a.value j form w₂)
    {st₁ st₂ : DState}
    (R₁ : WriteReturned r e₁ m₁ a X₁ j size S.dc w₁ f₁ st₁)
    (R₂ : WriteReturned r e₂ m₂ a X₂ j size S.dc w₂ f₂ st₂)
    {tr₁ tr₂ : List (Val × Instr)}
    (M₁ : WriteCallObserved e₁ m₁ a size S.dc w₁ f₁ tr₁)
    (M₂ : WriteCallObserved e₂ m₂ a size S.dc w₂ f₂ tr₂) :
    SameObs e₁ e₂ (observe w₁ (tr₁.map Prod.snd)) (observe w₂ (tr₂.map Prod.snd)) ∧
      tr₁.length = tr₂.length := by
  obtain ⟨B₁, ext₁, rfl, b₁, ad₁, ex₁⟩ := M₁
  obtain ⟨B₂, ext₂, rfl, b₂, ad₂, ex₂⟩ := M₂
  have T₁ := R₁.top
  have T₂ := R₂.top
  have sl : slN e₂ = slN e₁ := by unfold slN; rw [E.rsp]
  have cur : curN e₂ = curN e₁ := by unfold curN; rw [E.rsp]
  have room : topRoom (descriptorAt m₂ a.type) size = topRoom (descriptorAt m₁ a.type) size :=
    topRoomSame h₁.desc_valid A.descriptor
  have bsame : B₁ = B₂ := by
    have a₁ : B₁ = ssz_decode_value.boundW (mcD S.dc w₁) (writeArgs m₁ a e₁ size) := ad₁.2
    have a₂ : B₂ = ssz_decode_value.boundW (mcD S.dc w₂) (writeArgs m₂ a e₂ size) := ad₂.2
    rw [a₁, a₂]
    unfold writeArgs
    rw [sl, cur, room]
    rw [sl, cur] at T₂
    exact top_bound_same T₁ T₂ A.descriptor
  have cenv : SameEnv (cenvD e₁ S.dc w₁ B₁) (cenvD e₂ S.dc w₂ B₂) :=
    ⟨E.link, by rw [h₁.cenv_rsp S w₁ c₁, h₂.cenv_rsp S w₂ c₂, E.rsp], bsame⟩
  have ea := writerArgsSame (size := size) A h₁.desc_valid E
  have t := D _ _ _ _ (writeArgs m₁ a e₁ size) _ _ _ _ R₁.entry (ea ▸ R₂.entry) ad₁ (ea ▸ ad₂)
    R₁.mode (ea ▸ R₂.mode) cenv (topCallsAgree h₁ h₂ E A hp S hb₁ hb₂ c₁ c₂ R₁.top R₂.top) ex₁ ex₂
  have cs := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callI S.dc) (i₂ := callI S.dc)
    t cenv E rfl rfl (h₁.cstack_sub S w₁ c₁ b₁) (h₂.cstack_sub S w₂ c₂ b₂)
    (by simp only [callI, accessOf_call, c₁.rsp, c₂.rsp]; unfold SP; rw [E.rsp])
    (by simp only [callI, callName]; rw [c₁.rip, c₂.rip, E.link])
  exact ⟨cs.1, congrArg Nat.succ cs.2⟩

end Ssz.X86_64.ssz_deserialize
