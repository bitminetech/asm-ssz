import SszProofs.X86_64.ssz_encode_value.PubTwoDef

/-! Pair recursive encoder calls using their actual callee executions. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameEnv SameObs SameRun levelsOf_same)
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.EncodeCall (ChildSetup childArgs)
open Ssz.Proofs.Reference.CallSite.EncodeChild (child_slot call_len_pos)

set_option maxHeartbeats 8000000

private theorem word_agree {m m' : Bytes} {a : Nat} (word : u64At m a = u64At m' a)
    {p : Address} (hp : Within a 8 p) : m p = m' p := by
  change a ≤ p.toNat ∧ p.toNat < a + 8 at hp
  have eq : p = nv (a + (p.toNat - a)) := by
    rw [Nat.add_sub_of_le hp.1]
    simp [nv]
  rw [eq]
  exact byte_of_u64eq' word _ (by omega)

private theorem slot_agree {m m' : Bytes} {a : Nat} (slot : slotAt m a = slotAt m' a)
    {p : Address} (hp : Within a 24 p) : m p = m' p := by
  change a ≤ p.toNat ∧ p.toNat < a + 24 at hp
  by_cases h0 : p.toNat < a + 8
  · exact word_agree (congrArg SlotRef.p slot) ⟨hp.1, h0⟩
  by_cases h8 : p.toNat < a + 16
  · exact word_agree (congrArg SlotRef.b slot) ⟨by omega, by omega⟩
  · exact word_agree (congrArg SlotRef.form slot) ⟨by omega, by omega⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private theorem child_agree (P : Pr e₁ e₂ m₁ m₂ a) {M₁ M₂ : Bytes} {j s k : Nat} {t : SlotRef}
    (valid : SlotValid (D m₁ a) m₁ j t)
    (sub : ∀ p, slotSpan (D m₁ a) m₁ j t p → slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) p)
    (S₁ : ChildSetup m₁ M₁ a j t s k) (S₂ : ChildSetup m₂ M₂ a j t s k) :
    ∀ p, pubRead M₁ (childArgs m₁ a j s) p → M₁ p = M₂ p := by
  have H : SlotAgree m₁ M₁ a.desc (nodeIndex m₁ a) (slotRef m₁ a) :=
    ⟨P.h₁.dv, P.h₁.slotValid, fun p hp => S₁.shared p (Or.inl hp), S₁.span⟩
  have C := H.sub j t valid sub
  have SZ := H.same.size
  have NI : nodeIndex M₁ (childArgs m₁ a j s) = j := by
    change (descriptorAt M₁ a.desc).nodeIndex ((D m₁ a).nodeAddr j) = j
    rw [nodeIndex_same H.same]
    exact Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr (D m₁ a) j
  have NS : slotRef M₁ (childArgs m₁ a j s) = t := S₁.slot
  intro p hp
  change Within a.desc (descriptorAt M₁ a.desc).size p ∨ Within a.ctx 24 p ∨ Within s 24 p ∨
    Within a.cursor 8 p ∨ slotSpan (descriptorAt M₁ a.desc) M₁ (nodeIndex M₁ (childArgs m₁ a j s))
      (slotRef M₁ (childArgs m₁ a j s)) p at hp
  rcases hp with hd | hx | hs | hc | hv
  · rw [SZ] at hd
    have hd₂ : descriptorBytes m₂ a.desc p := by show Within a.desc (D m₂ a).size p; rw [P.desc.size]; exact hd
    rw [S₁.shared p (Or.inl hd), S₂.shared p (Or.inl hd₂), P.ag p (Or.inl hd)]
  · have hx' : Within a.ctx 64 p := by unfold Within at *; omega
    rw [S₁.shared p (Or.inr (Or.inl hx')), S₂.shared p (Or.inr (Or.inl hx')), P.ag p (Or.inr (Or.inl hx))]
  · exact slot_agree (S₁.slot.trans S₂.slot.symm) hs
  · have right := S₂.cur.2
    change u64At M₂ a.cursor = out m₂ a + k at right
    rw [P.outEq] at right
    exact word_agree (S₁.cur.2.trans right.symm) hc
  · rw [NI, NS, C.slotSame.span] at hv
    have hv₁ := sub p hv
    have hv₂ : slotSpan (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) p := by rw [P.span]; exact hv₁
    rw [S₁.span p hv₁, S₂.span p hv₂, P.ag p (Or.inr (Or.inr (Or.inr (Or.inr hv₁))))]

/-- The same child call in both runs. Its actual observations follow by smaller-level induction. -/
theorem two_call : TwoCall := by
  intro e₁ e₂ m₁ m₂ a P ih u₁ u₂ J j t pre holes hJ c₁ c₂ hc₁ hc₂
  have r : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have argsEq : cargs e₂ m₂ a j = cargs e₁ m₁ a j := by
    change (⟨a.ctx, (D m₂ a).nodeAddr j, R e₂ - 136, a.cursor, a.desc⟩ : Args) =
      ⟨a.ctx, (D m₁ a).nodeAddr j, R e₁ - 136, a.cursor, a.desc⟩
    rw [P.nodeAddrEq j, r]
  have hpos₁ := call_len_pos P.h₁.entry hc₁
  have hpos₂ := call_len_pos P.h₂.entry hc₂
  obtain ⟨room₁, _, _, _, _, _, _, _, _, _⟩ := P.h₁.call_ref c₁ hc₁
  obtain ⟨room₂, _, _, _, _, _, _, _, _, _⟩ := P.h₂.call_ref c₂ hc₂
  have S₁ := P.h₁.child_setup room₁ hpos₁ c₁
  have S₂ := P.h₂.child_setup room₂ hpos₂ c₂
  rw [r] at S₂
  obtain ⟨valid, sub⟩ := child_slot P.h₁.entry hc₁
  have ag := child_agree P valid sub S₁ S₂
  obtain ⟨tr₁, f₁, bytes₁, ok₁, piece₁, _, child₁, writes₁, fixed₁, walk₁, fit₁, level₁, len₁,
    after₁, done₁, refusal₁, ent₁, adm₁, ex₁, stack₁⟩ := P.h₁.call_ret_observed (ihOne m₁ a) hJ c₁ hc₁
  obtain ⟨tr₂, f₂, bytes₂, ok₂, piece₂, _, child₂, writes₂, fixed₂, walk₂, fit₂, level₂, len₂,
    after₂, done₂, refusal₂, ent₂, adm₂, ex₂, stack₂⟩ := P.h₂.call_ret_observed (ihOne m₂ a) hJ c₂ hc₂
  have hbytes : bytes₂ = bytes₁ := by
    rw [← child₂.2.2.2, ← child₁.2.2.2]
    exact encodeWalk_frame (P.slotAgree.sub j t valid sub)
  subst bytes₂
  have childAgreement := P.slotAgree.sub j t valid sub
  have verdict : encodeValue (D m₂ a) m₂ j t = encodeValue (D m₁ a) m₁ j t :=
     encodeValue_frame_at P.h₁.dv childAgreement.desc valid childAgreement.span
  rw [child₁.1, child₂.1] at verdict
  have hok : ok₂ = ok₁ := by
    cases ok₁ <;> cases ok₂ <;> first | rfl | (simp only [Ssz.Proofs.Reference.EncodeComposes.verdict,
      Bool.false_eq_true, if_false, if_true] at verdict; cases verdict)
  subst ok₂
  have ce : SameEnv (cenvL e₁ m₁ a u₁ J j) (cenvL e₂ m₂ a u₂ J j) := by
    refine ⟨P.E.link, ?_, ?_⟩
    · change (X86.step (callI J) u₁).regs.get .rsp = (X86.step (callI J) u₂).regs.get .rsp
      rw [P.h₁.cstep hJ c₁.base c₁.rip room₁, P.h₂.cstep hJ c₂.base c₂.rip room₂, r]
      simp only [Regs.get_set_same]
    · change 144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m₁ a) j = 144 *
        Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m₂ a) j
      rw [levelsOf_same P.desc j]
  have runEq := (ih _ _ ent₁ (by omega)) (cenvL e₁ m₁ a u₁ J j) (cenvL e₂ m₂ a u₂ J j)
    (mcall e₂ u₂ J).read f₁ f₂ _ _ (argsEq ▸ ent₂) adm₁ (argsEq ▸ adm₂) ce ag ex₁ ex₂
  have spEq : u₁.regs.get .rsp = u₂.regs.get .rsp := by
    rw [c₁.base.rsp, c₂.base.rsp]
    unfold SP
    rw [r]
  have accessEq : accessOf (callI J) u₁ = accessOf (callI J) u₂ := by rw [callI, accessOf_call, accessOf_call, spEq]
  have nameEq : callName e₁.link u₁ (callI J) = callName e₂.link u₂ (callI J) := by
    simp only [callName, callI, c₁.rip, c₂.rip, P.E.link]
  have same := SameObs.call P.E ce rfl rfl stack₁ stack₂ accessEq nameEq runEq
  have lenEq : tr₂.length = tr₁.length := runEq.2.2.2.symm
  refine ⟨f₁, f₂, bytes₁, ok₁, ⟨_, _, _, piece₁.rp, piece₂.rp.congr_len' (by rw [lenEq]), same⟩, ?_, ?_⟩
  · exact ⟨child₁, writes₁, fixed₁, walk₁, fit₁, level₁, len₁, after₁, done₁, refusal₁⟩
  · exact ⟨child₂, writes₂, fixed₂, walk₂, fit₂, level₂, len₂, after₂, done₂, refusal₂⟩

end

end Ssz.X86_64.ssz_encode_value
