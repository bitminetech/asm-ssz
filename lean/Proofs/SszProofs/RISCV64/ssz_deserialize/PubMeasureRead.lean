import SszProofs.RISCV64.ssz_deserialize.MeasureSetup
import SszProofs.RISCV64.ssz_deserialize_size.PubDef

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64.ssz_deserialize_size (pubReadT word_bytes)
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot top_nums)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
  (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
  (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
include g₁ g₂ hp agree

/-- The two wrapper calls agree on the callee's public read set for the chosen slot form. -/
theorem measureTopAgree {x : List (Addr × Addr)} (hx : XN P x)
    (forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P x) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (next : ∀ e m, Good base e m a P →
      (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P x) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize) :
    ∀ p, pubReadT (mcOf base e₁ a P x) (calleeA m₁ a P) p →
      mcOf base e₂ a P x p = mcOf base e₁ a P x p := by
  have C₁ := callFacts g₁ hp
  have C₂ := callFacts g₂ hp
  have F₁ := setup g₁ C₁ hx (forms e₁ m₁ g₁) (next e₁ m₁ g₁)
  have F₂ := setup g₂ C₂ hx (forms e₂ m₂ g₂) (next e₂ m₂ g₂)
  have sl := slN_eq g₁ C₁
  have big := spBig C₁
  have sc := scF C₁
  have eo : startOf m₂ a = startOf m₁ a := (st_eq g₂ C₂).symm.trans (st_eq g₁ C₁)
  have ec : countOf m₂ a = countOf m₁ a := (cnt_eq g₂ C₂).symm.trans (cnt_eq g₁ C₁)
  obtain ⟨desc, -, slot, _, pos, _, ending⟩ := top_nums (room := 0) F₁
  have descAgree := Ssz.Proofs.Reference.Frame.descSame_of_agree F₁.valid
    (m' := m₂) (fun p h => (agree p (Or.inl h)).symm)
  have nodeSame : nodeRec (descriptorAt m₂ a.type) (descriptorAt m₂ a.type).root =
      nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root := by
    rw [descAgree.root]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same descAgree F₁.valid.2.2.2.2.2.2.2.1
  have wForm : u64At (mcOf base e₂ a P x) (slN P + 16) =
      (deSlot (descriptorAt m₁ a.type) 0).form := by
    rw [forms e₂ m₂ g₂]
    unfold deSlot
    rw [nodeSame]
  have wNext : (Ssz.Contract.DecodeValue.slotRef (mcOf base e₁ a P x) (calleeA m₁ a P)).form = formPlace →
      u64At (mcOf base e₂ a P x) (slN P + 40) =
        u64At (mcOf base e₁ a P x) (slN P + 40) := by
    intro hs
    have hn : (nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize ≠ 0 := by
      intro h0
      unfold calleeA at hs
      rw [slot] at hs
      unfold deSlot at hs
      simp [h0, formTop, formPlace] at hs
    have hn₂ : (nodeRec (descriptorAt m₂ a.type) (descriptorAt m₂ a.type).root).sszSize ≠ 0 := by
      rw [nodeSame]; exact hn
    rw [next e₂ m₂ g₂ hn₂, next e₁ m₁ g₁ hn, nodeSame]
  have e152 : (P.sp - ofN 152).toNat = slN P + 8 := by rw [sl]; bv_omega
  have e136 : (P.sp - ofN 136).toNat = slN P + 24 := by rw [sl]; bv_omega
  have e128 : (P.sp - ofN 128).toNat = slN P + 32 := by rw [sl]; bv_omega
  have end64 : stP a P + cntP P < 2 ^ 64 := by
    rw [st_eq g₁ C₁, cnt_eq g₁ C₁]
    have := F₁.end56
    omega
  have cnt64 : cntP P < 2 ^ 64 := by rw [cnt_eq g₁ C₁]; exact F₁.count64
  intro p h
  rcases h with h | h | h | h | h | h
  · have hb : descriptorBytes m₁ a.type p := by
      change Within a.type (descriptorAt (mcOf base e₁ a P x) a.type).size p at h
      unfold descriptorBytes
      rw [desc.size] at h
      exact h
    have hb₂ : descriptorBytes m₂ a.type p := by unfold descriptorBytes; rw [descAgree.size]; exact hb
    exact (F₂.desc p hb₂).trans ((agree p (Or.inl hb)).symm.trans (F₁.desc p hb).symm)
  · change Within (a.scratch + 96) 32 p at h
    by_cases h1 : p.toNat < a.scratch + 104
    · exact word_bytes (by omega) (w_nodes C₂ hx (no_lt g₂ C₂)) (w_nodes C₁ hx (no_lt g₁ C₁)) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < a.scratch + 112
      · exact word_bytes (by omega) (w_fields C₂ hx (fo_lt g₂ C₂)) (w_fields C₁ hx (fo_lt g₁ C₁)) p (by unfold Within at *; omega)
      · by_cases h3 : p.toNat < a.scratch + 120
        · exact word_bytes (by omega) (w_write C₂ hx) (w_write C₁ hx) p (by unfold Within at *; omega)
        · exact word_bytes (by omega) (w_end C₂ hx end64) (w_end C₁ hx end64) p (by unfold Within at *; omega)
  · change Within (slN P) 32 p at h
    by_cases h1 : p.toNat < slN P + 8
    · exact word_bytes (x := slN P) (by omega) (w_p C₂ hx) (w_p C₁ hx) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < slN P + 16
      · exact word_bytes (x := (P.sp - ofN 152).toNat) (by omega) (w_b C₂ hx) (w_b C₁ hx) p (by unfold Within at *; omega)
      · by_cases h3 : p.toNat < slN P + 24
        · exact word_bytes (x := slN P + 16) (by omega) wForm (forms e₁ m₁ g₁) p (by unfold Within at *; omega)
        · exact word_bytes (x := (P.sp - ofN 136).toNat) (by omega) (w_scope C₂ hx cnt64)
            (w_scope C₁ hx cnt64) p (by unfold Within at *; omega)
  · change Within (slN P + 32) 8 p at h
    exact word_bytes (x := (P.sp - ofN 128).toNat) (by omega) (w_pos C₂ hx (by omega))
      (w_pos C₁ hx (by omega)) p (by rw [e128]; exact h)
  · exact word_bytes (x := slN P + 40) (by omega) (wNext h.1) rfl p h.2
  · unfold calleeA at h
    rw [pos, ending, Nat.add_sub_cancel_left] at h
    have h₂ : Within (startOf m₂ a) (countOf m₂ a) p := by rw [eo, ec]; exact h
    exact (F₂.enc p h₂).trans ((agree p (Or.inr (Or.inr (Or.inl h)))).symm.trans (F₁.enc p h).symm)

end

end Ssz.RISCV64.ssz_deserialize
