import SszProofs.RISCV64.ssz_deserialize.PubMeasureCall
import SszProofs.RISCV64.ssz_deserialize.PubEarly

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState deSlot_fixed deSlot_var)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem rawMeasure_same {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : rawMeasure m₂ a = rawMeasure m₁ a := by
  have C₁ := callFacts g₁ hp
  have C₂ := callFacts g₂ hp
  have hstart := (st_eq g₂ C₂).symm.trans (st_eq g₁ C₁)
  have hcount := (cnt_eq g₂ C₂).symm.trans (cnt_eq g₁ C₁)
  have hd := Ssz.Proofs.Reference.Frame.descSame_of_agree g₁.ent.1
    (m' := m₂) (fun p h => (agree p (Or.inl h)).symm)
  have hn := Ssz.Proofs.Reference.Frame.nodeRec_same hd g₁.ent.1.2.2.2.2.2.2.2.1
  have hF : valueFuel (descriptorAt m₂ a.type) = valueFuel (descriptorAt m₁ a.type) := by
    unfold valueFuel
    rw [hd.nodesCount]
  have enc : ∀ p, Within (startOf m₁ a) (startOf m₁ a + countOf m₁ a - startOf m₁ a) p →
      m₂ p = m₁ p := by
    intro p h
    rw [Nat.add_sub_cancel_left] at h
    exact (agree p (Or.inr (Or.inr (Or.inl h)))).symm
  have c64 : countOf m₁ a < 2 ^ 64 := Ssz.RISCV64.ssz_child_level.u64_lt _ _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, end56, -⟩ := g₁.ent
  have ok := Ssz.Proofs.Reference.DecodeEntry2.top_callOk m₁ a.type 0 (startOf m₁ a) (countOf m₁ a) g₁.ent.1 c64 end56
  have H := Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid g₁.ent.1
    (m' := m₂) (fun p h => (agree p (Or.inl h)).symm) enc ok
  unfold rawMeasure deSlot deState
  rw [hstart, hcount, hF, hd.root, hn]
  exact H

def MeasurePair (base : Addr) (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (P : Pub)
    (xn : List (Addr × Addr)) (J : Nat) : Prop :=
  ∃ c₁ c₂ out₁ out₂ tr₁ tr₂ A n cs,
    Seg base e₁.cpu.mem e₁.cpu 0 out₁ 0 A n cs ∧
    Seg base e₂.cpu.mem e₂.cpu 0 out₂ 0 A n cs ∧
    Out base e₁ m₁ a P xn J out₁ tr₁ c₁ ∧ Out base e₂ m₂ a P xn J out₂ tr₂ c₂

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

theorem measurePairFixed (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) : MeasurePair base e₁ e₂ m₁ m₂ a P (fixN P) 0x1f1e := by
  have forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P (fixN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    intro e m g
    have C := callFacts g hp
    have big := spBig C
    have hs : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
      rw [nrZ g]
      exact h0
    rw [(deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs).1]
    change _ = formPlace
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [slN_eq g C]; bv_omega]
    exact w_formF C
  have next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (fixN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
    intro e m g _
    have C := callFacts g hp
    have big := spBig C
    rw [show slN P + 40 = (P.sp - ofN 120).toNat by rw [slN_eq g C]; bv_omega,
      w_nextF C, nrM g, Nat.mod_eq_of_lt (pub_lt g).2.2.2]
  exact measurePrefixPair g₁ g₂ hp agree (fixW_eq P) (xn_fix P) forms next
    (J := 0x1f1e) (rel := 0xfffffffffffff622) at_de (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) (by decide) (fixRun base a P hp h0 hg)

theorem measurePairVariable (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) : MeasurePair base e₁ e₂ m₁ m₂ a P (varN P) 0x1f36 := by
  have forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P (varN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    intro e m g
    have C := callFacts g hp
    have big := spBig C
    have hs : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
      rw [nrZ g]
      exact h0
    rw [(deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs).1]
    change _ = formTop
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [slN_eq g C]; bv_omega]
    exact w_formV C
  have next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (varN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
    intro e m g h
    rw [nrZ g] at h
    exact absurd h (fun h => h h0)
  exact measurePrefixPair g₁ g₂ hp agree (varW_eq P) (xn_var P) forms next
    (J := 0x1f36) (rel := 0xfffffffffffff60a) at_f6 (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) (by decide) (varRun base a P hp h0)

end

end Ssz.RISCV64.ssz_deserialize
