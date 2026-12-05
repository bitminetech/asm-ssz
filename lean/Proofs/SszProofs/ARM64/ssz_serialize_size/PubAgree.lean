import SszProofs.ARM64.ssz_serialize_size.PubTwo

/-!
The two first call memories of `ssz_serialize_size` and `ssz_serialize` agree on `EncRdN`
(`enc_agree1`): the descriptor, the value and the loaded text agree after ENTER, and the
words that SETUP_CTX, the slot and the cursor write are equal.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {o0 t v sc x3 : Nat} {R₁ W₁ R₂ W₂ : Address → Prop} {e₁ e₂ : Env} {m₁ m₂ : Bytes}

theorem fwS {R W : Address → Prop} {e : Env} {m : Bytes} (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) {p : BitVec 64} (h : Ssz.Layout.Within (sc + k) 8 p) :
    Ssz.ARM64.Within (rS e.state + BitVec.ofNat 64 k) 8 p := by
  have := (scr_fit L).1
  have := big_size L big
  rw [rS_add A, within_nat_iff (by omega)]; exact h

theorem fwF {R W : Address → Prop} {e : Env} {m : Bytes} (A : Adm o0 t v sc x3 R W e m) {c : Nat}
    (hc : c + 8 ≤ 144) {p : BitVec 64}
    (h : (S0 e.state).toNat + c ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat + c + 8) :
    Ssz.ARM64.Within (S0 e.state + BitVec.ofNat 64 c) 8 p := (within_S0 A (c := c) (n := 8) hc p).mpr h

/-- Bytes that agree after ENTER: the descriptor, the value and the text. -/
theorem hG_two (L₁ : L2In m₁ t v sc R₁ W₁) (L₂ : L2In m₂ t v sc R₂ W₂)
    (A₁ : Adm o0 t v sc x3 R₁ W₁ e₁ m₁) (A₂ : Adm o0 t v sc x3 R₂ W₂ e₂ m₂)
    (ag : ∀ p, R₁ p → m₁ p = m₂ p) (hb : e₂.base = e₁.base) (hs : e₂.sha = e₁.sha) :
    ∀ p, (descriptorBytes m₁ t p ∨ valueBytes m₁ t v p ∨ Ssz.Layout.Within e₁.base.toNat textBytes p) →
      (m0 e₁.state).read8 p = (m0 e₂.state).read8 p := by
  have hdb := hdb_two L₁ ag
  have hvb := vb_two L₁ ag
  have l₂ : Linked e₁.base e₁.sha e₂.state.mem := by have := A₂.linked; rwa [hb, hs] at this
  intro p hp
  have ns₁ : ¬stack e₁ p := by
    rcases hp with h | h | h
    · exact notStack A₁ (Or.inl (L₁.rD p h))
    · exact notStack A₁ (Or.inl (L₁.rV p h))
    · exact fun hs' => (A₁.stackApart p hs').1 (Or.inl h)
  have ns₂ : ¬stack e₂ p := by
    rcases hp with h | h | h
    · exact notStack A₂ (Or.inl (L₂.rD p (by rw [hdb]; exact h)))
    · exact notStack A₂ (Or.inl (L₂.rV p (by rw [hvb]; exact h)))
    · exact fun hs' => (A₂.stackApart p hs').1 (Or.inl (by rw [hb]; exact h))
  show (s0 e₁.state).mem.read8 p = (s0 e₂.state).mem.read8 p
  rw [m0_byte A₁ ns₁, m0_byte A₂ ns₂]
  rcases hp with h | h | h
  · exact ag p (L₁.rD p h)
  · exact ag p (L₁.rV p h)
  · rw [← A₁.memory p, ← A₂.memory p]
    exact linked_text_same A₁.linked l₂ h A₁.placed.1

/-- The narrow set as plain ranges of one run. -/
def NSet (m : Bytes) (t v sc : Nat) (e : Env) (p : Address) : Prop :=
  descriptorBytes m t p ∨ Ssz.Layout.Within (sc + 96) 48 p ∨ Ssz.Layout.Within (sc + 8) 24 p ∨
    Ssz.Layout.Within (e.base.toNat + 8400) (65 * 32) p ∨ Ssz.Layout.Within (slotN e.state) 24 p ∨
    Ssz.Layout.Within (curN e.state) 8 p ∨ valueBytes m t v p

/-- `EncRdN` of a call memory with the facts of the setup is the plain narrow set. -/
theorem ns_of_enc {M : Bytes} {m : Bytes} {t v sc : Nat} {e : Env}
    (hd : descriptorBytes M t = descriptorBytes m t) (hsha : ctxSha M (sc + 96) = sc + 8)
    (hz : ctxZero M (sc + 96) = e.base.toNat + 8400)
    (hsp : Ssz.Contract.L0.slotSpan (EncodeValue.D M (encA m t sc e)) M (EncodeValue.nodeIndex M (encA m t sc e))
      (EncodeValue.slotRef M (encA m t sc e)) = valueBytes m t v) {p : Address}
    (h : EncRdN M (encA m t sc e) p) : NSet m t v sc e p := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (by have h' : descriptorBytes M t p := h; rw [hd] at h'; exact h')
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ?_))
    have h' : Ssz.Layout.Within (ctxSha M (sc + 96)) 24 p := h
    rw [hsha] at h'; exact h'
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have h' : Ssz.Layout.Within (ctxZero M (sc + 96)) (65 * 32) p := h
    rw [hz] at h'; exact h'
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Eq.mp (congrFun hsp p) h))))))

/-- The first call memories of two runs agree on the plain narrow set. -/
theorem ns_agree1 (L₁ : L2In m₁ t v sc R₁ W₁) (L₂ : L2In m₂ t v sc R₂ W₂)
    (A₁ : Adm o0 t v sc x3 R₁ W₁ e₁ m₁) (A₂ : Adm o0 t v sc x3 R₂ W₂ e₂ m₂)
    (big₁ : ¬scratchSize m₁ sc < (rootNode m₁ t).scratch) (big₂ : ¬scratchSize m₂ sc < (rootNode m₂ t).scratch)
    (ag : ∀ p, R₁ p → m₁ p = m₂ p) (hb : e₂.base = e₁.base) (hs : e₂.sha = e₁.sha)
    (T : Two e₁ e₂ m₁ m₂ t sc) :
    ∀ p, NSet m₁ t v sc e₁ p → mB e₁ p = mB e₂ p := by
  have hG := hG_two L₁ L₂ A₁ A₂ ag hb hs
  have mf : ∀ p, ((m0 e₁.state).read8 p = (m0 e₂.state).read8 p ∨ FWg (rS e₁.state) (S0 e₁.state) p) →
      mB e₁ p = mB e₂ p := by
    intro p h
    show (memF e₁.base e₁.state).read8 p = (memF e₂.base e₂.state).read8 p
    rw [hb]
    exact memF_agr' T.hS0 T.hrS T.hrT T.hnOff T.hfOff T.hrV T.hform h
  have hf := (scr_fit L₁).1
  have b := big_size L₁ big₁
  have sN := slot_eq L₁ A₁ big₁
  have cN := cur_eq L₁ A₁ big₁
  have r := room A₁
  have S0N := S0_toNat r.1
  have tb : textBytes = 10480 := rfl
  intro p hp
  rcases hp with h | h | h | h | h | h | h
  · exact mf p (Or.inl (hG p (Or.inl h)))
  · have h' : Ssz.Layout.Within (sc + 96) 48 p := h
    have : Ssz.Layout.Within (sc + 96) 8 p ∨ Ssz.Layout.Within (sc + 104) 8 p ∨ Ssz.Layout.Within (sc + 112) 8 p ∨
        Ssz.Layout.Within (sc + 120) 8 p ∨ Ssz.Layout.Within (sc + 128) 8 p ∨ Ssz.Layout.Within (sc + 136) 8 p := by
      unfold Ssz.Layout.Within at h' ⊢; omega
    refine mf p (Or.inr ?_)
    unfold FWg
    rcases this with h | h | h | h | h | h <;> (have hw := fwS L₁ A₁ big₁ (by omega) h; simp only [hw, true_or, or_true])
  · have : Ssz.Layout.Within (sc + 8) 8 p ∨ Ssz.Layout.Within (sc + 16) 8 p ∨ Ssz.Layout.Within (sc + 24) 8 p := by
      unfold Ssz.Layout.Within at h ⊢; omega
    refine mf p (Or.inr ?_)
    unfold FWg
    rcases this with h | h | h <;> (have hw := fwS L₁ A₁ big₁ (by omega) h; simp only [hw, true_or, or_true])
  · have pl := A₁.placed.1
    exact mf p (Or.inl (hG p (Or.inr (Or.inr (by unfold Ssz.Layout.Within at h ⊢; omega)))))
  · have h' : Ssz.Layout.Within (slotN e₁.state) 24 p := h
    have : (S0 e₁.state).toNat + 96 ≤ p.toNat ∧ p.toNat < (S0 e₁.state).toNat + 96 + 8 ∨
        (S0 e₁.state).toNat + 104 ≤ p.toNat ∧ p.toNat < (S0 e₁.state).toNat + 104 + 8 ∨
        (S0 e₁.state).toNat + 112 ≤ p.toNat ∧ p.toNat < (S0 e₁.state).toNat + 112 + 8 := by
      unfold Ssz.Layout.Within at h'; omega
    refine mf p (Or.inr ?_)
    unfold FWg
    rcases this with h | h | h <;> (have hw := fwF A₁ (by omega) h; simp only [hw, true_or, or_true])
  · have h' : Ssz.Layout.Within (curN e₁.state) 8 p := h
    have : (S0 e₁.state).toNat + 128 ≤ p.toNat ∧ p.toNat < (S0 e₁.state).toNat + 128 + 8 := by
      unfold Ssz.Layout.Within at h'; omega
    refine mf p (Or.inr ?_)
    unfold FWg
    have hw := fwF A₁ (by omega) this
    simp only [hw, true_or, or_true]
  · exact mf p (Or.inl (hG p (Or.inr (Or.inl h))))

/-- The first call memories of two runs agree on the narrow set. -/
theorem enc_agree1 (L₁ : L2In m₁ t v sc R₁ W₁) (L₂ : L2In m₂ t v sc R₂ W₂)
    (A₁ : Adm o0 t v sc x3 R₁ W₁ e₁ m₁) (A₂ : Adm o0 t v sc x3 R₂ W₂ e₂ m₂)
    (big₁ : ¬scratchSize m₁ sc < (rootNode m₁ t).scratch) (big₂ : ¬scratchSize m₂ sc < (rootNode m₂ t).scratch)
    (ag : ∀ p, R₁ p → m₁ p = m₂ p) (hb : e₂.base = e₁.base) (hs : e₂.sha = e₁.sha)
    (T : Two e₁ e₂ m₁ m₂ t sc) :
    ∀ p, EncRdN (mB e₁) (encA m₁ t sc e₁) p → mB e₁ p = mB e₂ p := fun p h =>
  ns_agree1 L₁ L₂ A₁ A₂ big₁ big₂ ag hb hs T p
    (ns_of_enc (Frame.descriptorBytes_frame L₁.tv.1 (fun q hq => mB_desc L₁ A₁ big₁ hq)) (ctxSha_b L₁ A₁ big₁)
      (ctxZero_b L₁ A₁ big₁)
      (span_gen (M := mB e₁) (sl := slotN e₁.state) (c := curN e₁.state) (sc := sc) L₁
        (fun q hq => mB_desc L₁ A₁ big₁ hq) (fun q hq => mB_val L₁ A₁ big₁ hq) (slot_b L₁ A₁ big₁)) h)

end

end Ssz.ARM64.ssz_serialize_size
