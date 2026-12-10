import SszProofs.ARM64.ssz_serialize.PubAgree2
import SszProofs.ARM64.ssz_serialize.Equal

/-!
`Ssz.ARM64.ssz_serialize.public_trace_of_enc`: two runs on the shared machine at offset 6128
from entries with the same placement and stack pointer and memories that agree on the
caller's readable bytes have the same events, hence the same reads, writes, calls and step
count. Both runs take the same branches (the scratch check, the verdict of the measure pass
and the size check on `serialized.size` depend on public bytes only); the local blocks have
equal events (`Two`); the two calls of `ssz_encode_value` by `EncPubN` (`enc_agree1`,
`enc_agree2`).
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem out_two (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : outSize m₂ a = outSize m₁ a := by
  have ho := out_fit he
  have h8 := out_ge he
  unfold outSize byteListSize
  exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inr hp)))).symm) (by omega))

theorem cmpTr_two {T : Two e₁ e₂ m₁ m₂ a.type a.scratch} (hb : e₂.base = e₁.base) :
    cmpTr e₁.base e₁.state = cmpTr e₂.base e₂.state := by
  simp only [cmpTr, hb, T.hS0, T.hrX]

theorem setTr2_two {T : Two e₁ e₂ m₁ m₂ a.type a.scratch} (hb : e₂.base = e₁.base) :
    setTr2 e₁.base e₁.state = setTr2 e₂.base e₂.state := by
  simp only [setTr2, cA, hb, T.hS0, T.hrX, T.hrS]

theorem pair (hEnc : EncEqual) (hPub : EncPubN) (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (A₁ : SAdm e₁ m₁ a) (A₂ : SAdm e₂ m₂ a)
    (hb₀ : e₁.base = e₂.base) (hs₀ : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ := by
  have hb : e₂.base = e₁.base := hb₀.symm
  have hs : e₂.sha = e₁.sha := hs₀.symm
  have L₁ := sIn he₁
  have L₂ := sIn he₂
  have T := two_of L₁ L₂ A₁ A₂ ag hsp
  have h : Off 6128 := Or.inr rfl
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head_all h L₁ A₁ (ret := ret e₁)
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head_all h L₂ A₂ (ret := ret e₂)
  have eH : enterTrace e₁.base 6128 e₁.state.sp 144 ++ headTr 6128 e₁.base e₁.state =
      enterTrace e₂.base 6128 e₂.state.sp 144 ++ headTr 6128 e₂.base e₂.state := by
    rw [headTr_two (T := T) hb, hb, hsp]
  by_cases sm : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · have sm₂ : scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [T.hsz, T.hneed]; exact sm
    obtain ⟨fn₁, W₁⟩ := small_x h A₁ L₁ sm c0₁ ho₁
    obtain ⟨fn₂, W₂⟩ := small_x h A₂ L₂ sm₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    rw [eH]
    simp only [leaveTrace, hb, T.hS0, hsp]
  · have big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [T.hsz, T.hneed]; exact sm
    obtain ⟨ok₁, bytes₁, u2₁, f₁', evsC₁, so₁, hwc₁, hwk₁, co₁, kept₁, hR₁, hT₁⟩ := ok_x hEnc he₁ A₁ sm c0₁ ho₁
    obtain ⟨ok₂, bytes₂, u2₂, f₂', evsC₂, so₂, hwc₂, hwk₂, co₂, kept₂, hR₂, hT₂⟩ := ok_x hEnc he₂ A₂ big₂ c0₂ ho₂
    have hok : ok₂ = ok₁ := ok_two (by rw [← hwc₂, verdict_two L₁ ag, hwc₁])
    subst hok
    have hbytes : bytes₂ = bytes₁ := by rw [← hwk₂, walk_two L₁ ag, hwk₁]
    subst hbytes
    have hargs := encA_two L₁ ag T
    have ent₂ := co₂.ent
    have adm₂ := co₂.adm
    rw [hargs] at ent₂ adm₂
    have evC : evsC₁ = evsC₂ :=
      hPub _ _ (mB e₁) (mB e₂) (encA m₁ a.type a.scratch e₁) f₁' f₂' evsC₁ evsC₂ co₁.ent ent₂ co₁.adm adm₂ hb₀ hs₀
        (by rw [callee_sp, callee_sp, so₁.sp, so₂.sp, T.hS0])
        (enc_agree1 L₁ L₂ A₁ A₂ sm big₂ ag hb hs T) co₁.walk co₂.walk
    have ne : u2₁.pc + blO 6128 ≠ e₁.sha := by
      have : u2₁.pc + blO 6128 = e₁.base + BitVec.ofNat 64 4880 := by
        rw [so₁.pc, BitVec.add_assoc, bl_tgt h]
      rw [this]; exact local_ne_sha (by decide) A₁.placed
    have eBl : mkEvent e₁.sha (.bl (blO 6128)) u2₁ = mkEvent e₂.sha (.bl (blO 6128)) u2₂ := by
      rw [hs]
      exact mkEvent_bl_congr (by rw [so₁.pc, so₂.pc, hb]) (by rw [so₁.sp, so₂.sp, T.hS0]) ne
    have hout := out_two he₁ ag
    cases ok₂
    · obtain ⟨fn₁, W₁⟩ := hR₁ rfl
      obtain ⟨fn₂, W₂⟩ := hR₂ rfl
      obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
      obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
      rw [eH, setTr_two (T := T) hb, evC, eBl]
      simp only [leaveTrace, hb, T.hS0, hsp]
    · by_cases sm2 : outSize m₁ a < 24 + bytes₂.size
      · obtain ⟨fn₁, W₁⟩ := (hT₁ rfl).1 sm2
        obtain ⟨fn₂, W₂⟩ := (hT₂ rfl).1 (by rw [hout]; exact sm2)
        obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
        obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
        rw [eH, setTr_two (T := T) hb, evC, eBl, cmpTr_two (T := T) hb]
        simp only [leaveTrace, hb, T.hS0, hsp]
      · obtain ⟨t₁, f2₁, evs2₁, so2₁, co2₁, fn₁, W₁⟩ := (hT₁ rfl).2 sm2
        obtain ⟨t₂, f2₂, evs2₂, so2₂, co2₂, fn₂, W₂⟩ := (hT₂ rfl).2 (by rw [hout]; exact sm2)
        obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
        obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
        have ent2 := co2₂.ent
        have adm2 := co2₂.adm
        rw [hargs] at ent2 adm2
        have hs24₁ : 24 ≤ outSize m₁ a := by omega
        have hs24₂ : 24 ≤ outSize m₂ a := by rw [hout]; exact hs24₁
        have evC2 : evs2₁ = evs2₂ :=
          hPub _ _ (mW2 e₁ f₁'.mem bytes₂.size) (mW2 e₂ f₂'.mem bytes₂.size) (encA m₁ a.type a.scratch e₁) f2₁ f2₂ evs2₁
            evs2₂ co2₁.ent ent2 co2₁.adm adm2 hb₀ hs₀
            (by rw [callee_sp, callee_sp, so2₁.sp, so2₂.sp, T.hS0])
            (enc_agree2 he₁ he₂ A₁ A₂ sm big₂ ag hb hs hsp.symm T hs24₁ hs24₂ kept₁ kept₂) co2₁.walk co2₂.walk
        have eBl2 : mkEvent e₁.sha (.bl 0xfffffffffffffa10#64) t₁ = mkEvent e₂.sha (.bl 0xfffffffffffffa10#64) t₂ := by
          have ne2 : t₁.pc + 0xfffffffffffffa10#64 ≠ e₁.sha := by
            have : t₁.pc + 0xfffffffffffffa10#64 = e₁.base + BitVec.ofNat 64 4880 := by
              rw [so2₁.pc, BitVec.add_assoc]; rfl
            rw [this]; exact local_ne_sha (by decide) A₁.placed
          rw [hs]
          exact mkEvent_bl_congr (by rw [so2₁.pc, so2₂.pc, hb]) (by rw [so2₁.sp, so2₂.sp, T.hS0]) ne2
        rw [eH, setTr_two (T := T) hb, evC, eBl, cmpTr_two (T := T) hb, setTr2_two (T := T) hb, evC2, eBl2]
        simp only [leaveTrace, hb, T.hS0, hsp]

end

/-- **`ssz_serialize` on ARM64: public trace**, from `ssz_encode_value`'s: two runs from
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

end Ssz.ARM64.ssz_serialize
