import SszProofs.X86_64.ssz_deserialize.PubTail
import SszProofs.X86_64.ssz_deserialize.PubPre
import SszProofs.X86_64.ssz_deserialize.PubChk
import SszProofs.X86_64.ssz_deserialize.WritePass

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference MerkleRec
open Ssz.X86_64.DeSer (dsr)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deSlot_fixed deSlot_var)

set_option maxHeartbeats 2600000 in
theorem writePassSame {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (D : DecodeWriteTrace) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {st₁ st₂ : DState} {size : Nat}
    (ok₁ : measureWalk m₁ a = .ok (st₁, size)) (ok₂ : measureWalk m₂ a = .ok (st₂, size))
    (room₁ : (root m₁ a).sszSize = 0 → size ≤ u64At m₁ a.value)
    (room₂ : (root m₂ a).sszSize = 0 → size ≤ u64At m₂ a.value)
    {s0 : Nat} (start : s0 = (if (root m₁ a).sszSize = 0 then a.value + 8 else a.value))
    {u₁ u₂ : Cpu} (hu₁ : ZE e₁ m₁ a (CtxBytes a) s0 size u₁) (hu₂ : ZE e₂ m₂ a (CtxBytes a) s0 size u₂) :
    ∃ tr₁ g₁ tr₂ g₂, PairPiece e₁ e₂ m₁ m₂ a u₁ u₂ g₁ g₂ tr₁ tr₂ ∧ Exit e₁ 0x2c1 g₁ ∧ Exit e₂ 0x2c1 g₂ := by
  obtain ⟨extent₁, leSize⟩ := measuredSize_fits h₁.entry ok₁ room₁
  obtain ⟨extent₂, _⟩ := measuredSize_fits h₂.entry ok₂ room₂
  obtain ⟨_, stw₁, _, hw₁⟩ := measureToWrite h₁.entry ok₁
  obtain ⟨_, stw₂, _, hw₂⟩ := measureToWrite h₂.entry ok₂
  have fit : a.value + size < 2 ^ 64 := by
    have := h₁.entry.2.2.2.2.2.1
    omega
  have hs0lo : a.value ≤ s0 := by rw [start]; split <;> omega
  have hs0hi : s0 ≤ a.value + size := by
    rw [start]
    split
    next hz => have := h₁.measuredSize_min h₁ hz ok₁; omega
    next => omega
  let X := fun p => CtxBytes a p ∨ Within a.value size p
  have w₁ : ∀ p, X p → writable m₁ a p := by
    intro p hp
    exact hp.elim (hu₁.mm.xw p) (fun q => Or.inl (extent₁.symm ▸ q))
  have w₂ : ∀ p, X p → writable m₂ a p := by
    intro p hp
    exact hp.elim (hu₂.mm.xw p) (fun q => Or.inl (extent₂.symm ▸ q))
  have inc : ∀ p, CtxBytes a p → X p := fun _ hp => Or.inl hp
  have inFill : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → Within a.value size p :=
    fun p lo hi => ⟨Nat.le_trans hs0lo lo, hi⟩
  have incl : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → X p :=
    fun p lo hi => Or.inr (inFill p lo hi)
  have no : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → ¬CtxBytes a p :=
    fun p lo hi => h₁.outputNotCtx hb₁ extent₁ (inFill p lo hi)
  obtain ⟨_, b₁, _, b₂, fill, fill₁, fill₂⟩ :=
    fillSame h₁ h₂ E hb₁ hb₂ hu₁ hu₂ fit hs0hi inc inc w₁ w₂ incl incl no
  obtain ⟨_, d₁, _, d₂, head, head₁, head₂⟩ := writeHeadSame h₁ h₂ E hb₁ hb₂ fill₁ fill₂ no
  obtain ⟨_, t₁, _, t₂, top₁, top₂, fixed, variableRoot, topObs⟩ :=
    top_same h₁ h₂ E A topSite2 head₁ head₂ hb₁ hb₂
  have pre := (fill.append head).append (q := ⟨13, top₁, top₂, topObs⟩)
  have node := A.rootNode h₁.desc_valid
  have mem₁ : (rootNode m₁ a.type).sszSize ≠ 0 → size = (rootNode m₁ a.type).memSize := by
    intro hv
    rw [← extent₁]
    unfold writtenExtent root
    rw [if_neg hv]
  have mem₂ : (rootNode m₂ a.type).sszSize ≠ 0 → size = (rootNode m₂ a.type).memSize := by
    intro hv
    rw [← extent₂]
    unfold writtenExtent root
    rw [if_neg hv]
  by_cases hv₁ : (rootNode m₁ a.type).sszSize = 0
  · have hv₂ : (rootNode m₂ a.type).sszSize = 0 := by rwa [node]
    obtain ⟨_, v₁, _, v₂, cv₁, cv₂, c₁, c₂, cvObs⟩ :=
      var_pre_same preSite2 h₁ h₂ E A hb₁ hb₂ hv₁ (variableRoot hv₁).1 (variableRoot hv₁).2
    have pre := pre.append (q := ⟨5, cv₁, cv₂, cvObs⟩)
    have form₁ : 2 = (deSlot (descriptorAt m₁ a.type) a.value).form := by
      rw [(deSlot_var _ _ (startOf m₁ a) (by rw [h₁.nodeRec_root]; exact hv₁)).1]; rfl
    have form₂ : 2 = (deSlot (descriptorAt m₂ a.type) a.value).form := by
      rw [(deSlot_var _ _ (startOf m₂ a) (by rw [h₂.nodeRec_root]; exact hv₂)).1]; rfl
    obtain ⟨_, r₁, _, _, P₁, R₁, O₁⟩ := h₁.write_call_observed writeVariableSite hb₁ v₁ c₁ form₁ extent₁
      (fun _ hp => Or.inr hp) fit mem₁ hw₁
    obtain ⟨_, r₂, _, _, P₂, R₂, O₂⟩ := h₂.write_call_observed writeVariableSite hb₂ v₂ c₂ form₂ extent₂
      (fun _ hp => Or.inr hp) fit mem₂ hw₂
    obtain ⟨obs, len⟩ := writePairTrace D h₁ h₂ E A hp writeVariableSite hb₁ hb₂ c₁ c₂ R₁ R₂ O₁ O₂
    have pre := pre.append (PairPiece.of_same P₁ P₂ obs len)
    have end₁ (h : (rootNode m₁ a.type).kind ≠ kindByteList ∧ (rootNode m₁ a.type).kind ≠ kindBitList) :
        stw₁.pos = startOf m₁ a + countOf m₁ a :=
      topPosition hw₁ (Or.inr (by rwa [h₁.nodeRec_root]))
    have end₂ (h : (rootNode m₂ a.type).kind ≠ kindByteList ∧ (rootNode m₂ a.type).kind ≠ kindBitList) :
        stw₂.pos = startOf m₂ a + countOf m₂ a :=
      topPosition hw₂ (Or.inr (by rwa [h₂.nodeRec_root]))
    obtain ⟨_, g₁, _, g₂, tail, exit₁, exit₂⟩ :=
      writeVariableSame h₁ h₂ E A hb₁ hb₂ hv₁ hv₂ c₁ c₂ R₁ R₂ end₁ end₂
    exact ⟨_, g₁, _, g₂, pre.append tail, exit₁, exit₂⟩
  · have hv₂ : (rootNode m₂ a.type).sszSize ≠ 0 := by rwa [node]
    have pass := h₁.rootPass ok₁ hv₁
    obtain ⟨_, b₁, _, b₂, n, q₁, q₂, yes, _, chkObs⟩ := chk_same h₁ h₂ E A checkSite2 (fixed hv₁).1 (fixed hv₁).2
    have pre := pre.append (q := ⟨n, q₁, q₂, chkObs⟩)
    obtain ⟨_, v₁, _, v₂, cv₁, cv₂, c₁, c₂, cvObs⟩ :=
      fix_pre_same preSite2 h₁ h₂ E A hb₁ hb₂ hv₁ (yes pass).1 (yes pass).2
    have pre := pre.append (q := ⟨8, cv₁, cv₂, cvObs⟩)
    have form₁ : 0 = (deSlot (descriptorAt m₁ a.type) a.value).form := by
      rw [(deSlot_fixed _ _ (startOf m₁ a) (by rw [h₁.nodeRec_root]; exact hv₁)).1]; rfl
    have form₂ : 0 = (deSlot (descriptorAt m₂ a.type) a.value).form := by
      rw [(deSlot_fixed _ _ (startOf m₂ a) (by rw [h₂.nodeRec_root]; exact hv₂)).1]; rfl
    obtain ⟨_, r₁, _, _, P₁, R₁, O₁⟩ := h₁.write_call_observed writeFixedSite hb₁ v₁ c₁ form₁ extent₁
      (fun _ hp => Or.inr hp) fit mem₁ hw₁
    obtain ⟨_, r₂, _, _, P₂, R₂, O₂⟩ := h₂.write_call_observed writeFixedSite hb₂ v₂ c₂ form₂ extent₂
      (fun _ hp => Or.inr hp) fit mem₂ hw₂
    obtain ⟨obs, len⟩ := writePairTrace D h₁ h₂ E A hp writeFixedSite hb₁ hb₂ c₁ c₂ R₁ R₂ O₁ O₂
    have pre := pre.append (PairPiece.of_same P₁ P₂ obs len)
    have end₁ := topPosition hw₁ (Or.inl (by rw [h₁.nodeRec_root]; exact hv₁))
    have end₂ := topPosition hw₂ (Or.inl (by rw [h₂.nodeRec_root]; exact hv₂))
    obtain ⟨_, g₁, _, g₂, tail, exit₁, exit₂⟩ :=
      writeFixedSame h₁ h₂ E A hb₁ hb₂ hv₁ hv₂ c₁ c₂ R₁ R₂ end₁ end₂
    exact ⟨_, g₁, _, g₂, pre.append tail, exit₁, exit₂⟩

end Ssz.X86_64.ssz_deserialize
