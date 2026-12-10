import SszProofs.ARM64.ssz_serialize_size.PubOk
import SszProofs.ARM64.ssz_serialize_size.Equal

/-!
`Ssz.ARM64.ssz_serialize_size.public_trace_of_enc`: two runs on the shared machine at offset
5856 from entries with the same placement and stack pointer and memories that agree on the
caller's readable bytes have the same events, hence the same reads, writes, calls and step
count. Both runs take the same branches (the scratch check and the verdict of the measure
pass depend on public bytes only); the local blocks have equal events (`Two`); the call of
`ssz_encode_value` by `EncPubN` (`enc_agree1`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite
open Ssz.Contract.SerializeSize

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {o0 t v sc x3 : Nat} {R₁ W₁ R₂ W₂ : Address → Prop} {e₁ e₂ : Env} {m₁ m₂ : Bytes}

/-- The reference's verdict of the measure pass is the same in two runs. -/
theorem verdict_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    Ssz.Reference.encodeWalkC (descriptorAt m₂ t) m₂ (descriptorAt m₂ t).root
        (Ssz.Reference.topSlot (descriptorAt m₂ t) v) =
      Ssz.Reference.encodeWalkC (descriptorAt m₁ t) m₁ (descriptorAt m₁ t).root
        (Ssz.Reference.topSlot (descriptorAt m₁ t) v) := by
  obtain ⟨x, hx⟩ := L.tv.2
  have hA := Frame.topAgree L.tv.1 hx (hda_two L ag) (hva_two L ag)
  have hS := hA.same
  have hr₁ : (descriptorAt m₁ t).root < (descriptorAt m₁ t).nodesCount := L.tv.1.2.2.2.2.2.2.2.1
  have hr₂ : (descriptorAt m₂ t).root < (descriptorAt m₂ t).nodesCount := by
    rw [hS.root, hS.nodesCount]; exact hr₁
  rw [EncodeTop.topSlot_eq m₁ t v hr₁, EncodeTop.topSlot_eq m₂ t v hr₂,
    Frame.topSlot_frame L.tv.1 (hda_two L ag), hS.root]
  exact Frame.encodeWalkC_frame hA

/-- The walk of the caller's value is the same in two runs. -/
theorem walk_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    Ssz.Reference.encodeWalk (descriptorAt m₂ t) m₂ (descriptorAt m₂ t).root
        (Ssz.Reference.topSlot (descriptorAt m₂ t) v) =
      Ssz.Reference.encodeWalk (descriptorAt m₁ t) m₁ (descriptorAt m₁ t).root
        (Ssz.Reference.topSlot (descriptorAt m₁ t) v) := by
  obtain ⟨x, hx⟩ := L.tv.2
  have hA := Frame.topAgree L.tv.1 hx (hda_two L ag) (hva_two L ag)
  have hS := hA.same
  have hr₁ : (descriptorAt m₁ t).root < (descriptorAt m₁ t).nodesCount := L.tv.1.2.2.2.2.2.2.2.1
  have hr₂ : (descriptorAt m₂ t).root < (descriptorAt m₂ t).nodesCount := by
    rw [hS.root, hS.nodesCount]; exact hr₁
  rw [EncodeTop.topSlot_eq m₁ t v hr₁, EncodeTop.topSlot_eq m₂ t v hr₂,
    Frame.topSlot_frame L.tv.1 (hda_two L ag), hS.root]
  exact Frame.encodeWalk_frame hA

theorem ok_two {ok₁ ok₂ : Bool} {b₁ b₂ : ByteArray}
    (h : Ssz.Proofs.Reference.EncodeComposes.verdict ok₂ b₂ = Ssz.Proofs.Reference.EncodeComposes.verdict ok₁ b₁) :
    ok₂ = ok₁ := by
  cases ok₁ <;> cases ok₂ <;> first | rfl | (exfalso; revert h; simp [Ssz.Proofs.Reference.EncodeComposes.verdict])

theorem headTr_two {T : Two e₁ e₂ m₁ m₂ t sc} (hb : e₂.base = e₁.base) :
    headTr o0 e₁.base e₁.state = headTr o0 e₂.base e₂.state := by
  unfold headTr; rw [hb, T.hS0, T.hrT, T.hrS, T.hnodeA]

theorem setTr_two {T : Two e₁ e₂ m₁ m₂ t sc} (hb : e₂.base = e₁.base) :
    setTr o0 e₁.base e₁.state = setTr o0 e₂.base e₂.state := by
  simp only [setTr, cA, hA, hb, T.hS0, T.hrT, T.hrS, T.hnodeA]

theorem encA_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) (T : Two e₁ e₂ m₁ m₂ t sc) :
    encA m₂ t sc e₂ = encA m₁ t sc e₁ := by
  have hn := nodeN_two L ag
  unfold nodeN at hn
  simp only [encA, EncodeTop.encArgs, slotN, curN, T.hS0, hn]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem pair (hEnc : EncEqual) (hPub : EncPubN) (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (A₁ : Adm 5856 a.type a.value a.scratch a.size (readable m₁ a) (writable m₁ a) e₁ m₁)
    (A₂ : Adm 5856 a.type a.value a.scratch a.size (readable m₂ a) (writable m₂ a) e₂ m₂)
    (hb₀ : e₁.base = e₂.base) (hs₀ : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ := by
  have hb : e₂.base = e₁.base := hb₀.symm
  have hs : e₂.sha = e₁.sha := hs₀.symm
  have L₁ := sIn he₁
  have L₂ := sIn he₂
  have T := two_of L₁ L₂ A₁ A₂ ag hsp
  have h : Off 5856 := Or.inl rfl
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head_all h L₁ A₁ (ret := ret e₁)
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head_all h L₂ A₂ (ret := ret e₂)
  have eH : enterTrace e₁.base 5856 e₁.state.sp 144 ++ headTr 5856 e₁.base e₁.state =
      enterTrace e₂.base 5856 e₂.state.sp 144 ++ headTr 5856 e₂.base e₂.state := by
    rw [headTr_two (T := T) hb, hb, hsp]
  have eP : ∀ o, pev e₁.base o (S0 e₁.state) = pev e₂.base o (S0 e₂.state) := by
    intro o; rw [hb, T.hS0]
  by_cases sm : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · have sm₂ : scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [T.hsz, T.hneed]; exact sm
    obtain ⟨fn₁, W₁⟩ := small_x h A₁ L₁ sm c0₁ ho₁
    obtain ⟨fn₂, W₂⟩ := small_x h A₂ L₂ sm₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    simp only [leaveTrace, eP, hb, T.hS0, hsp] at eH ⊢
    rw [eH]
  · have big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [T.hsz, T.hneed]; exact sm
    obtain ⟨ok₁, bytes₁, u2₁, f₁', evsC₁, so₁, hwc₁, co₁, fn₁, W₁⟩ := ok_x hEnc he₁ A₁ sm c0₁ ho₁
    obtain ⟨ok₂, bytes₂, u2₂, f₂', evsC₂, so₂, hwc₂, co₂, fn₂, W₂⟩ := ok_x hEnc he₂ A₂ big₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    have hok : ok₂ = ok₁ := ok_two (by rw [← hwc₂, verdict_two L₁ ag, hwc₁])
    subst hok
    -- the call of `ssz_encode_value`
    have hargs := encA_two L₁ ag T
    have ent₂ := co₂.ent
    have adm₂ := co₂.adm
    rw [hargs] at ent₂ adm₂
    have evC : evsC₁ = evsC₂ :=
      hPub _ _ (mB e₁) (mB e₂) (encA m₁ a.type a.scratch e₁) f₁' f₂' evsC₁ evsC₂ co₁.ent ent₂ co₁.adm adm₂ hb₀ hs₀
        (by rw [callee_sp, callee_sp, so₁.sp, so₂.sp, T.hS0])
        (enc_agree1 L₁ L₂ A₁ A₂ sm big₂ ag hb hs T) co₁.walk co₂.walk
    have ne : u2₁.pc + blO 5856 ≠ e₁.sha := by
      have : u2₁.pc + blO 5856 = e₁.base + BitVec.ofNat 64 4880 := by
        rw [so₁.pc, BitVec.add_assoc, bl_tgt h]
      rw [this]; exact local_ne_sha (by decide) A₁.placed
    have eBl : mkEvent e₁.sha (.bl (blO 5856)) u2₁ = mkEvent e₂.sha (.bl (blO 5856)) u2₂ := by
      rw [hs]
      exact mkEvent_bl_congr (by rw [so₁.pc, so₂.pc, hb]) (by rw [so₁.sp, so₂.sp, T.hS0]) ne
    have eT : tailX e₁.base e₁.state a.size ok₂ = tailX e₂.base e₂.state a.size ok₂ := by
      cases ok₂ <;> simp only [tailX, leaveTrace, hb, T.hS0, hsp]
    rw [eH, setTr_two (T := T) hb, eP, evC, eBl, eT]

end

/-- **`ssz_serialize_size` on ARM64: public trace**, from `ssz_encode_value`'s: two runs from
entries with the same placement and stack pointer and memories that agree on the readable bytes
have the same reads, writes, calls and step count. -/
theorem public_trace_of_enc (hEnc : EncEqual) (hPub : EncPubN) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := pair hEnc hPub he₁ he₂ (sAdm adm₁) (sAdm adm₂) pub.1 pub.2.1 pub.2.2.2.2.1
    (fun p hp => agree p hp (fun h => h)) w₁ w₂
  subst h
  exact project_same pub (SameEv.refl _ _)

end Ssz.ARM64.ssz_serialize_size
