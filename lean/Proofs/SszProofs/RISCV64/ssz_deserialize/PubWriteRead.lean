import SszProofs.RISCV64.ssz_deserialize.PubMeasurePair
import SszProofs.RISCV64.ssz_deserialize.WriteFacts

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_deserialize_size (pubReadT word_bytes)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame (descSame_of_agree nodeRec_same)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem writeTopAgree {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {u₁ u₂ : Memory} {nx₁ nx₂ size : Nat}
    (s₁ : TopSetup m₁ (fun p => u₁.read8 p) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m₁ a) (countOf m₁ a) a.value nx₁)
    (s₂ : TopSetup m₂ (fun p => u₂.read8 p) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m₂ a) (countOf m₂ a) a.value nx₂)
    (mode₁ : ctxWrite (fun p => u₁.read8 p) (a.scratch + 96) = 1)
    (mode₂ : ctxWrite (fun p => u₂.read8 p) (a.scratch + 96) = 1) :
    writeCallee m₂ a P size = writeCallee m₁ a P size ∧
      ∀ p, pubReadT (fun q => u₁.read8 q) (writeCallee m₁ a P size) p → u₂.read8 p = u₁.read8 p := by
  let b₁ : Bytes := fun p => u₁.read8 p
  let b₂ : Bytes := fun p => u₂.read8 p
  have C₁ := callFacts g₁ hp
  have C₂ := callFacts g₂ hp
  have hstart := (st_eq g₂ C₂).symm.trans (st_eq g₁ C₁)
  have hcount := (cnt_eq g₂ C₂).symm.trans (cnt_eq g₁ C₁)
  have hd := descSame_of_agree s₁.valid (m' := m₂) fun p h => (agree p (Or.inl h)).symm
  have hn : nodeRec (descriptorAt m₂ a.type) (descriptorAt m₂ a.type).root =
      nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root := by
    rw [hd.root]
    exact nodeRec_same hd s₁.valid.2.2.2.2.2.2.2.1
  have ds₁ := descSame_of_agree s₁.valid s₁.desc
  have ds₂ := descSame_of_agree s₂.valid s₂.desc
  obtain ⟨_, _, slot, _, pos, _, ending⟩ := top_nums
    (room := topRoom (descriptorAt m₁ a.type) size) s₁
  have sameSlot : slotAt b₂ (slN P) = slotAt b₁ (slN P) := by
    rw [s₂.slot, s₁.slot]
    unfold deSlot
    rw [hn]
  have sameWord {x : Nat} (hf : x + 8 ≤ 2 ^ 64) (hw : u64At b₂ x = u64At b₁ x) :
      ∀ p, Within x 8 p → u₂.read8 p = u₁.read8 p :=
    word_bytes hf hw rfl
  have hctx : a.scratch + 96 + 64 ≤ 2 ^ 64 := s₁.ctxOk.2.1
  have hslot : slN P + 32 ≤ 2 ^ 64 := s₁.slFits
  have hcur : slN P + 32 + 16 ≤ 2 ^ 64 := s₁.cFits
  constructor
  · unfold writeCallee topArgs topRoom Descriptor.nodeAddr
    rw [hn, hd.root, hd.nodesOffset, hd.base]
  · intro p h
    rcases h with h | h | h | h | h | h
    · change Within a.type (descriptorAt b₁ a.type).size p at h
      rw [ds₁.size] at h
      have h₂ : descriptorBytes m₂ a.type p := by unfold descriptorBytes; rwa [hd.size]
      exact (s₂.desc p h₂).trans ((agree p (Or.inl h)).symm.trans (s₁.desc p h).symm)
    · change Within (a.scratch + 96) 32 p at h
      unfold Within at h
      by_cases h8 : p.toNat < a.scratch + 96 + 8
      · apply sameWord (x := a.scratch + 96) (by omega) _ p (by unfold Within; omega)
        show ctxNodes b₂ (a.scratch + 96) = ctxNodes b₁ (a.scratch + 96)
        rw [s₂.ctxOk.2.2.1, s₁.ctxOk.2.2.1, ds₁.nodesOffset, ds₂.nodesOffset, hd.nodesOffset]
      · by_cases h16 : p.toNat < a.scratch + 96 + 16
        · apply sameWord (x := a.scratch + 96 + 8) (by omega) _ p (by unfold Within; omega)
          show ctxFields b₂ (a.scratch + 96) = ctxFields b₁ (a.scratch + 96)
          rw [s₂.ctxOk.2.2.2.1, s₁.ctxOk.2.2.2.1, ds₁.fieldsOffset, ds₂.fieldsOffset, hd.fieldsOffset]
        · by_cases h24 : p.toNat < a.scratch + 96 + 24
          · exact sameWord (x := a.scratch + 96 + 16) (by omega) (mode₂.trans mode₁.symm)
              p (by unfold Within; omega)
          · apply sameWord (x := a.scratch + 96 + 24) (by omega) _ p (by unfold Within; omega)
            show ctxEnd b₂ (a.scratch + 96) = ctxEnd b₁ (a.scratch + 96)
            rw [s₂.ctxEnd, s₁.ctxEnd, hstart, hcount]
    · change Within (slN P) 32 p at h
      unfold Within at h
      by_cases h8 : p.toNat < slN P + 8
      · exact sameWord (x := slN P) (by omega) (congrArg SlotRef.p sameSlot) p (by unfold Within; omega)
      · by_cases h16 : p.toNat < slN P + 16
        · exact sameWord (x := slN P + 8) (by omega) (congrArg SlotRef.b sameSlot) p (by unfold Within; omega)
        · by_cases h24 : p.toNat < slN P + 24
          · exact sameWord (x := slN P + 16) (by omega) (congrArg SlotRef.form sameSlot)
              p (by unfold Within; omega)
          · exact sameWord (x := slN P + 24) (by omega) (s₂.slotSc.trans (hcount.trans s₁.slotSc.symm))
              p (by unfold Within; omega)
    · exact sameWord (by omega) (s₂.cpos.2.trans (hstart.trans s₁.cpos.2.symm)) p h
    · have form : (deSlot (descriptorAt m₁ a.type) a.value).form = formPlace := by
        have hf := h.1
        rw [slot] at hf
        exact hf
      have fixed : (nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize ≠ 0 := by
        intro h
        unfold deSlot at form
        simp [h, formTop, formPlace] at form
      have fixed₂ : (nodeRec (descriptorAt m₂ a.type) (descriptorAt m₂ a.type).root).sszSize ≠ 0 :=
        fun h => fixed (hn ▸ h)
      have nEq := (s₂.nxFix fixed₂).trans ((congrArg (fun n : TypeNode => a.value + n.memSize) hn).trans
        (s₁.nxFix fixed).symm)
      exact sameWord (by omega) (s₂.cnext.2.trans (nEq.trans s₁.cnext.2.symm)) p h.2
    · change Within (Ssz.Contract.DecodeValue.pos b₁ (writeCallee m₁ a P size))
        (Ssz.Contract.DecodeValue.endAddr b₁ (writeCallee m₁ a P size) -
          Ssz.Contract.DecodeValue.pos b₁ (writeCallee m₁ a P size)) p at h
      rw [pos, ending, Nat.add_sub_cancel_left] at h
      have h₂ : Within (startOf m₂ a) (countOf m₂ a) p := by rwa [hstart, hcount]
      exact (s₂.enc p h₂).trans ((agree p (Or.inr (Or.inr (Or.inl h)))).symm.trans (s₁.enc p h).symm)

end Ssz.RISCV64.ssz_deserialize
