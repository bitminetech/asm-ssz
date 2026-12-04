import SszProofs.RISCV64.ssz_serialize.Main
import SszProofs.RISCV64.ssz_serialize_size.PubRead

/-! For the public trace of `ssz_serialize`: two entries with the same public values and
the same readable bytes have the same public values, the same encoding, and call memories
that agree on the bytes that fix each callee's trace. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.EncodeTop (topCall_of topSlot_eq)
open Ssz.RISCV64.ssz_serialize_size (pubRead_top word_bytes)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A readable word holds the same number in two memories that agree on readable bytes. -/
theorem u64_agree {m₁ m₂ : Bytes} {a : Args} {x : Nat} (h : ReadOk m₁ a x)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : u64At m₂ x = u64At m₁ x := by
  apply Ssz.Proofs.Reference.Frame.u64At_same
  apply Ssz.Proofs.Reference.Frame.sameBytes_of_agree _ h.fit
  intro p hp
  unfold Within at hp
  have hpe : p = ofN (x + (p.toNat - x)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_of (by omega)]; omega
  rw [hpe]
  exact (agree _ (h.rd _ (by omega))).symm

/-- The public values of two entries that agree on the readable bytes are equal. -/
theorem pub_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    pubOf e₂ m₂ a = pubOf e₁ m₁ a := by
  have r8 := u64_agree (rd_desc ent₁ (k := 8) (by decide) (by decide)) agree
  have r40 := u64_agree (rd_desc ent₁ (k := 40) (by decide) (by decide)) agree
  have r24 := u64_agree (rd_desc ent₁ (k := 24) (by decide) (by decide)) agree
  have rs := u64_agree (rd_scr ent₁) agree
  have hnd : nd m₂ a = nd m₁ a := by unfold nd nOff rootI; rw [r8, r40]
  have n64 := u64_agree (rd_node ent₁ (k := 64) (by decide) (by decide)) agree
  have n24 := u64_agree (rd_node ent₁ (k := 24) (by decide) (by decide)) agree
  unfold pubOf nOff rootI fOff scr nScr nSsz
  rw [hsp, r8, r40, r24, rs, hnd, n64, n24]

/-- `serialized.size` is the same in the two memories. -/
theorem out_same {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    outSize m₂ a = outSize m₁ a := by
  obtain ⟨-, -, -, zA, o8, oF, -⟩ := ent₁
  exact u64_agree ⟨zA, by omega, fun i hi => Or.inr (Or.inr (Or.inr (by
    unfold Within; rw [toNat_of (by omega)]; omega)))⟩ agree

/-- The encoding of the caller's value is the same in the two memories. -/
theorem enc_same {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Ssz.Reference.encodeValue (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
        (Ssz.Reference.topSlot (descriptorAt m₂ a.type) a.value) =
      Ssz.Reference.encodeValue (descriptorAt m₁ a.type) m₁ (descriptorAt m₁ a.type).root
        (Ssz.Reference.topSlot (descriptorAt m₁ a.type) a.value) := by
  obtain ⟨⟨hv, x, hx⟩, -⟩ := ent₁
  have hda : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (agree p (Or.inl hp)).symm
  have hva : AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (agree p (Or.inr (Or.inl hp))).symm
  have hr : (descriptorAt m₁ a.type).root < (descriptorAt m₁ a.type).nodesCount := hv.2.2.2.2.2.2.2.1
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hda
  have hA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  rw [hS.root, topSlot_eq m₂ a.type a.value (by rw [hS.root, hS.nodesCount]; exact hr),
    Ssz.Proofs.Reference.Frame.topSlot_frame hv hda, topSlot_eq m₁ a.type a.value hr]
  exact Ssz.Proofs.Reference.Frame.encodeValue_frame_at hA.valid hA.desc hA.slot hA.span

/-- The callee's arguments in the public values. -/
theorem calleeA_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (W : WordFacts e m a P) : calleeA m a P = ⟨a.scratch + scrCtx, ndP a P, slN P, slN P + 32, a.type⟩ := by
  unfold calleeA Ssz.Proofs.Reference.CallSite.EncodeTop.encArgs; rw [nodeAddr_eq g W]

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
  (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
  (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
include g₁ g₂ hp agree

/-- A readable byte outside the scratch words holds the same value in the two first-call memories. -/
theorem keep_both {p : Crypto.Baseline.Address} (hr : readable m₁ a p)
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) :
    mcOf base e₂ a P p = mcOf base e₁ a P p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have ns₁ := notStack g₁.adm hr
  have ns₂ : ¬Machine.stack bound e₂ p := by
    rw [stk_iff g₂ W₂]; rw [stk_iff g₁ W₁] at ns₁; exact ns₁
  rw [mc_eq g₂ W₂ p ns₂ hc, mc_eq g₁ W₁ p ns₁ hc]
  exact (agree p hr).symm

theorem topCall1 : Ssz.Proofs.Reference.CallSite.EncodeTop.TopCall m₁ (mcOf base e₁ a P) a.type a.value a.scratch
    (slN P) (slN P + 32) :=
  topCall_of g₁.ent.1.1 g₁.ent.1.2 g₁.ent.2.2.1.1 (big_of g₁ (wordFacts g₁ hp) hp) (setup g₁ (wordFacts g₁ hp) hp)

/-- The two first-call memories agree on the bytes that fix the callee's trace. -/
theorem call_agree1 : ∀ p, ssz_encode_value.pubRead (mcOf base e₁ a P) (calleeA m₁ a P) p →
    mcOf base e₂ a P p = mcOf base e₁ a P p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have T := topCall1 g₁ g₂ hp agree
  have sF := W₁.C.sF; have sb := W₁.C.big; unfold scr at sF sb
  have sl := slN_eq g₁ W₁
  have bigS := spBig W₁
  obtain ⟨-, -, -, -, -, -, -, -, ⟨apD, apV⟩, -⟩ := g₁.ent
  intro p hp'
  rcases pubRead_top T p hp' with h | h | h | h | h
  · refine keep_both g₁ g₂ hp agree (Or.inl h) ?_
    unfold descriptorBytes Within at h; unfold Apart scratchSize at apD; omega
  · unfold scrCtx at h
    have nO := no_lt g₁ W₁
    have fO := fo_lt g₁ W₁
    by_cases h1 : p.toNat < a.scratch + 104
    · exact word_bytes (by omega) (w_nodes W₂ nO) (w_nodes W₁ nO) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < a.scratch + 112
      · exact word_bytes (by omega) (w_fields W₂ fO) (w_fields W₁ fO) p (by unfold Within at *; omega)
      · exact word_bytes (by omega) (w_write W₂) (w_write W₁) p (by unfold Within at *; omega)
  · have e8 : (P.sp - ofN 136).toNat = slN P + 8 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    have e16 : (P.sp - ofN 128).toNat = slN P + 16 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    by_cases h1 : p.toNat < slN P + 8
    · exact word_bytes (x := slN P) (by rw [sl]; omega) (w_p W₂) (w_p W₁) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < slN P + 16
      · exact word_bytes (x := (P.sp - ofN 136).toNat) (by rw [e8, sl]; omega) (w_b W₂) (w_b W₁) p
          (by unfold Within at *; rw [e8]; omega)
      · exact word_bytes (x := (P.sp - ofN 128).toNat) (by rw [e16, sl]; omega) (w_form W₂) (w_form W₁) p
          (by unfold Within at *; rw [e16]; omega)
  · have e32 : (P.sp - ofN 112).toNat = slN P + 32 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    exact word_bytes (x := (P.sp - ofN 112).toNat) (by rw [e32, sl]; omega) (w_cur W₂) (w_cur W₁) p
      (by rw [e32]; exact h)
  · refine keep_both g₁ g₂ hp agree (Or.inr (Or.inl h)) ?_
    intro hc; apply apV p h; unfold Within scratchSize; omega

end

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
  (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
  (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) {c₁ c₂ : CPU} {len : Nat}
  (K₁ : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c₁.mem.read8 p = mcOf base e₁ a P p)
  (K₂ : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c₂.mem.read8 p = mcOf base e₂ a P p)
  (h24 : 24 ≤ outSize m₁ a) (h24' : 24 ≤ outSize m₂ a)
include g₁ g₂ hp agree K₁ K₂ h24 h24'

/-- A readable byte outside `serialized` and the scratch words holds the same value in the two
second-call memories. -/
theorem keep2_both {p : Crypto.Baseline.Address} (hr : readable m₁ a p) (ho : ¬Within a.serialized (outSize m₁ a) p)
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) :
    mc2 c₂ a P len p = mc2 c₁ a P len p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have ns₁ := notStack g₁.adm hr
  have ns₂ : ¬Machine.stack bound e₂ p := by
    rw [stk_iff g₂ W₂]; rw [stk_iff g₁ W₁] at ns₁; exact ns₁
  have hw : ¬Within (a.scratch + 112) 8 p := fun h => hc (by unfold Within at h; omega)
  rw [mc2_keep g₂ W₂ K₂ h24' p ns₂ (by rw [out_same g₁.ent agree]; exact ho) hw, mc2_keep g₁ W₁ K₁ h24 p ns₁ ho hw]
  exact keep_both g₁ g₂ hp agree hr hc

/-- The two second-call memories agree on the bytes that fix the callee's trace. -/
theorem call_agree2 : ∀ p, ssz_encode_value.pubRead (mc2 c₁ a P len) (calleeA m₁ a P) p →
    mc2 c₂ a P len p = mc2 c₁ a P len p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have T := topCall_of g₁.ent.1.1 g₁.ent.1.2 g₁.ent.2.2.1.1 (big_of g₁ W₁ hp) (setup2 g₁ W₁ hp K₁ h24 (len := len))
  have sF := W₁.C.sF; have sb := W₁.C.big; unfold scr at sF sb
  have sl := slN_eq g₁ W₁
  have bigS := spBig W₁
  have F := facts g₁.ent g₁.adm
  obtain ⟨-, -, -, -, -, -, -, ⟨apOD, apOV⟩, ⟨apD, apV⟩, -⟩ := g₁.ent
  intro p hp'
  rcases pubRead_top T p hp' with h | h | h | h | h
  · refine keep2_both g₁ g₂ hp agree K₁ K₂ h24 h24' (Or.inl h) ?_ ?_
    · unfold descriptorBytes Within at h; unfold Apart at apOD; unfold Within; omega
    · unfold descriptorBytes Within at h; unfold Apart scratchSize at apD; omega
  · unfold scrCtx at h
    have nO := no_lt g₁ W₁
    have fO := fo_lt g₁ W₁
    by_cases h1 : p.toNat < a.scratch + 104
    · exact word_bytes (by omega)
        ((mc2_scr g₂ W₂ hp K₂ h24' (j := 96) (by omega) (by omega)).trans (w_nodes W₂ nO))
        ((mc2_scr g₁ W₁ hp K₁ h24 (j := 96) (by omega) (by omega)).trans (w_nodes W₁ nO)) p
        (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < a.scratch + 112
      · exact word_bytes (by omega)
          ((mc2_scr g₂ W₂ hp K₂ h24' (j := 104) (by omega) (by omega)).trans (w_fields W₂ fO))
          ((mc2_scr g₁ W₁ hp K₁ h24 (j := 104) (by omega) (by omega)).trans (w_fields W₁ fO)) p
          (by unfold Within at *; omega)
      · have w₁ := w2_write g₁ W₁ hp K₁ h24 (len := len)
        have w₂ := w2_write g₂ W₂ hp K₂ h24' (len := len)
        unfold ctxWrite scrCtx at w₁ w₂
        rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega] at w₁ w₂
        exact word_bytes (by omega) w₂ w₁ p (by unfold Within at *; omega)
  · by_cases h1 : p.toNat < slN P + 8
    · have s₁ := mc2_slot g₁ W₁ hp K₁ h24 (len := len) (j := 0) (by omega)
      have s₂ := mc2_slot g₂ W₂ hp K₂ h24' (len := len) (j := 0) (by omega)
      rw [Nat.add_zero] at s₁ s₂
      exact word_bytes (by rw [sl]; omega) (s₂.trans (w_p W₂)) (s₁.trans (w_p W₁)) p
        (by unfold Within at *; omega)
    · have e8 : (P.sp - ofN 136).toNat = slN P + 8 := by rw [sl]; generalize P.sp = sp at *; bv_omega
      have e16 : (P.sp - ofN 128).toNat = slN P + 16 := by rw [sl]; generalize P.sp = sp at *; bv_omega
      by_cases h2 : p.toNat < slN P + 16
      · have s₁ := mc2_slot g₁ W₁ hp K₁ h24 (len := len) (j := 8) (by omega)
        have s₂ := mc2_slot g₂ W₂ hp K₂ h24' (len := len) (j := 8) (by omega)
        have b₁ := w_b (base := base) W₁; have b₂ := w_b (base := base) W₂
        rw [e8] at b₁ b₂
        exact word_bytes (by rw [sl]; omega) (s₂.trans b₂) (s₁.trans b₁) p (by unfold Within at *; omega)
      · have s₁ := mc2_slot g₁ W₁ hp K₁ h24 (len := len) (j := 16) (by omega)
        have s₂ := mc2_slot g₂ W₂ hp K₂ h24' (len := len) (j := 16) (by omega)
        have b₁ := w_form (base := base) W₁; have b₂ := w_form (base := base) W₂
        rw [e16] at b₁ b₂
        exact word_bytes (by rw [sl]; omega) (s₂.trans b₂) (s₁.trans b₁) p (by unfold Within at *; omega)
  · exact word_bytes (by rw [sl]; omega) (w2_cur g₂ W₂ hp K₂ h24' (len := len))
      (w2_cur g₁ W₁ hp K₁ h24 (len := len)) p h
  · refine keep2_both g₁ g₂ hp agree K₁ K₂ h24 h24' (Or.inr (Or.inl h)) (apOV p h) ?_
    intro hc; apply apV p h; unfold Within scratchSize; omega

end

end Ssz.RISCV64.ssz_serialize
