import SszProofs.RISCV64.ssz_build_proof.PubChild

/-! `ssz_build_proof` public trace: the pair of two calls of `ssz_child_level` (`Pr.callC2`): the call
memories agree on the narrow set `RdCn`, so the callee's two runs have the same trace
(`ssz_child_level.pubN`). The child `Level` is written by the callee, so it needs no exit fact. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.Frame (SlotAgree)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (clArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Two calls of `ssz_child_level`** from two states with the same `Level` bytes: one access list. -/
theorem Pr.callC2 (hbig : ¬scr m₁ a < nScr m₁ a) {P lv w i : Nat} {s : SlotRef} {used q : Nat}
    {acc₁ acc₂ : List ByteArray} {v₁ v₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtC bound e₁ m₁ a P lv w i s used acc₁ q v₁) (h₂ : AtC bound e₂ m₂ a P lv w i s used acc₂ q v₂)
    (lvb : LvB lv v₁ v₂) :
    ∃ o₁ o₂ A n cs, SegP e₁ e₂ v₁ o₁ v₂ o₂ A n cs ∧ CallCOut bound e₁ m₁ a lv w q v₁ o₁ ∧
      CallCOut bound e₂ m₂ a lv w q v₂ o₂ := by
  have hb : 336 ≤ bound := by unfold bound; omega
  have hb' : 208 ≤ bound := by omega
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨o₁, ec₁, tr₁, heb₁, hsp₁, admc₁, E₁, run₁, g₁, opc₁, sv₁, osp₁, inv₁, au₁, pl₁, chg₁, hch₁, fw₁, gs₁, ok₁⟩ :=
    callCT pr.ent₁ pr.adm₁ hb hbig h₁
  obtain ⟨o₂, ec₂, tr₂, heb₂, hsp₂, admc₂, E₂, run₂, g₂, opc₂, sv₂, osp₂, inv₂, au₂, pl₂, chg₂, hch₂, fw₂, gs₂, ok₂⟩ :=
    callCT pr.ent₂ pr.adm₂ hb hbig₂ h₂
  have eA : clArgs a lv w ((sp1 e₂).toNat + 48) i s = clArgs a lv w ((sp1 e₁).toNat + 48) i s := by
    rw [pr.sp1_same]
  rw [eA] at admc₂ E₂
  obtain ⟨D, X, Z, S, hDB, hZ, hSp⟩ := pr.callMem hbig h₁.cr h₂.cr hag
  have big₁ : 208 ≤ (e₁.cpu.reg 2).toNat := by have := pr.adm₁.stackRAM; omega
  have big₂ : 208 ≤ (e₂.cpu.reg 2).toNat := by have := pr.adm₂.stackRAM; omega
  have hq₁ : u64At (fun p => v₁.mem.read8 p) ((sp1 e₁).toNat + 48) = q := by
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v₁.mem (fun _ => rfl), sp20 big₁ (by omega)]
    show (v₁.mem.read64 (sp1 e₁ + 0x30)).toNat = q
    rw [h₁.qW, toNat_of h₁.q64]
  have hq₂ : u64At (fun p => v₂.mem.read8 p) ((sp1 e₁).toNat + 48) = q := by
    rw [← pr.sp1_same, Ssz.RISCV64.ContractBridge.u64At_read64 _ v₂.mem (fun _ => rfl), sp20 big₂ (by omega)]
    show (v₂.mem.read64 (sp1 e₂ + 0x30)).toNat = q
    rw [h₂.qW, toNat_of h₂.q64]
  have rag : ∀ p, ssz_child_level.RdC (fun p => v₁.mem.read8 p) (clArgs a lv w ((sp1 e₁).toNat + 48) i s) p →
      v₁.mem.read8 p = v₂.mem.read8 p := by
    intro p hp
    rcases hp with hd | hc | hl | hi | hs
    · have hd' : descriptorBytes (fun p => v₁.mem.read8 p) a.type p := hd
      rw [hDB] at hd'; exact D p hd'
    · exact X p hc.1
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within lv 80 p from hl)
      exact lvb j hj
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within ((sp1 e₁).toNat + 48) 8 p from hi)
      exact byte_of_u64eq (A := (sp1 e₁).toNat + 48) (hq₁.trans hq₂.symm) j hj
    · have hs' : Ssz.Contract.L0.slotSpan (descriptorAt (fun p => v₁.mem.read8 p) a.type) (fun p => v₁.mem.read8 p) i s p :=
        hs
      rw [hSp] at hs'; exact S p hs'
  obtain ⟨A1, C1, L1⟩ := ssz_child_level.pubN E₁ E₂ admc₁ admc₂ (by rw [heb₁, heb₂, pr.base])
    (by rw [hsp₁, hsp₂, pr.sp1_same]) rag (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  rw [heb₁] at C1
  have pcs : v₂.pc = v₁.pc := by rw [h₁.pc, h₂.pc, pr.base]
  have P1 := SegP.mk'' g₁ g₂ (by rw [pcs, A1]) (by rw [L1]) (by rw [pr.base, C1])
  exact ⟨o₁, o₂, _, _, _, P1, ⟨opc₁, sv₁, osp₁, inv₁, au₁, pl₁, chg₁, hch₁, fw₁, gs₁, ok₁⟩,
    ⟨opc₂, sv₂, osp₂, inv₂, au₂, pl₂, chg₂, hch₂, fw₂, gs₂, ok₂⟩⟩

end

end Ssz.RISCV64.ssz_build_proof
