import SszProofs.RISCV64.ssz_build_proof.PubCallS
import SszProofs.Reference.FrameProof
import SszProofs.RISCV64.MerkleRecPubMain

/-! `ssz_build_proof` public trace: the two-run fact about `ssz_subtree_root` that the level loop needs
(`SubFin`) and the pair of two calls of it (`Pr.callS2`).

`SubFin`: two finished runs of `ssz_subtree_root` at the tight bound 6480 from admissible entries with
the same load base and `sp`, at memories that meet the entry and agree on the narrow set `RdSn`, have the
same trace (`PubSn`) AND end with the same 80 `Level` bytes (the walk fields at bytes 64 to 80 included).
The first half is `PubT.QPT`'s second part; the second half is the exit state of the two-run proof
(`LvEq` of `ssz_subtree_root/PubTwo`), which no theorem exports yet. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf stArgs)

local notation "ofN" => BitVec.ofNat 64

/-- **The callee fact**: `ssz_subtree_root` at the tight bound has the same trace and the same final
`Level` bytes in two runs whose entry memories agree on `RdS` (`MerkleRec.PubS`). -/
def SubFin : Prop :=
  ∀ (m₁ m₂ : Bytes) (ac : Ssz.Contract.SubtreeRoot.Args) (e₁ e₂ : Env),
    Ssz.Contract.SubtreeRoot.entry m₁ ac → Ssz.Contract.SubtreeRoot.entry m₂ ac → lvS m₁ ac ≤ 12 →
    Admissible Image.ssz_subtree_root (Sub.args ac) 6480 (Ssz.Contract.SubtreeRoot.spec.readable m₁ ac)
      (Ssz.Contract.SubtreeRoot.spec.writable m₁ ac) e₁ m₁ →
    Admissible Image.ssz_subtree_root (Sub.args ac) 6480 (Ssz.Contract.SubtreeRoot.spec.readable m₂ ac)
      (Ssz.Contract.SubtreeRoot.spec.writable m₂ ac) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, RdS m₁ ac p → m₁ p = m₂ p) →
    ∀ (n₁ n₂ : Nat) (o₁ o₂ : CPU) (t₁ t₂ : List Event),
      runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) → runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) →
      SameT e₁.base t₁ t₂ ∧ ∀ p, Within ac.level 80 p → o₁.mem.read8 p = o₂.mem.read8 p

/-- `SubFin`, from the joint two-run induction. -/
theorem subFin : SubFin := by
  intro m₁ m₂ ac e₁ e₂ ent₁ ent₂ hl adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂
  have P : PubS 6480 m₁ ac :=
    (qp_all Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
      Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep
      Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub (muS m₁ ac + 1)).2.2.1
      m₁ ac 6480 ent₁ (Nat.lt_succ_self _) (by unfold MerkleRec.tS; omega) (by
        show 6480 ≤ Ssz.Contract.L0.recursiveStack .riscv64
        have : Ssz.Contract.L0.recursiveStack .riscv64 = 6720 := by decide
        omega)
  exact P m₂ e₁ e₂ ent₂ adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {lo dp N : Nat} {v : CPU}

/-- The range words of a call state hold `lo` and `dp`. -/
theorem AtS.range (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtS b e m a lv w i s k acc lo dp N v) :
    u64At (fun p => v.mem.read8 p) ((sp1 e).toNat + 32) = lo ∧
      u64At (fun p => v.mem.read8 p) ((sp1 e).toNat + 32 + 8) = dp := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have dpl : (refL m a i s).depth < 2 ^ 64 := (refL_lt h.cr.st).1
  have hdp := h.dpLe
  constructor
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), sp20 big (by omega)]
    rw [show sp1 e + ofN 32 = sp1 e + 0x20 from rfl, h.loW, toNat_of h.lo64]
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), Nat.add_assoc, sp20 big (by omega)]
    rw [show sp1 e + ofN (32 + 8) = sp1 e + 0x28 from rfl, h.dpW, toNat_of (by omega)]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.nodeAt_same (k : Nat) : nodeAt m₂ a k = nodeAt m₁ a k := by unfold nodeAt; rw [pr.dD_same]

theorem Pr.sibR_same {i : Nat} {s : SlotRef} (hag : SlotAgree m₁ m₂ a.type i s) (lo dp : Nat) :
    sibR m₂ a i s lo dp = sibR m₁ a i s lo dp := by
  have hL : Ssz.Contract.L0.LevelOf (descriptorAt m₁ a.type) m₁ i s
      (Ssz.Reference.valueLevel (descriptorAt m₁ a.type) m₁ i s) := ⟨hag.slot, Or.inl rfl⟩
  have h1 := congrFun (congrFun (Ssz.Proofs.Reference.Frame.subtreeFun_frame hag hL) lo) dp
  have h2 : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  unfold sibR
  rw [h2]
  exact h1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Two calls of `ssz_subtree_root`** (pass 1) from two states with the same `Level` bytes: one access
list, and the same `Level` bytes after. -/
theorem Pr.callS2 (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {k lo dp N : Nat}
    {acc₁ acc₂ : List ByteArray} {v₁ v₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtS bound e₁ m₁ a lv w i s k acc₁ lo dp N v₁) (h₂ : AtS bound e₂ m₂ a lv w i s k acc₂ lo dp N v₂)
    (lvb : LvB lv v₁ v₂) {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_subtree_root.offset) :
    ∃ o₁ o₂ A n cs, SegP e₁ e₂ v₁ o₁ v₂ o₂ A n cs ∧ o₁.pc = v₁.pc + 4#64 ∧ o₂.pc = v₂.pc + 4#64 ∧
      Cr bound e₁ m₁ a 1 lv w i s (k + 1) (acc₁ ++ [sibR m₁ a i s lo dp]) o₁ ∧
      Cr bound e₂ m₂ a 1 lv w i s (k + 1) (acc₂ ++ [sibR m₁ a i s lo dp]) o₂ ∧ LvB lv o₁ o₂ ∧
      (∀ j, j + 8 ≤ 208 → o₁.mem.read64 (sp1 e₁ + ofN j) = v₁.mem.read64 (sp1 e₁ + ofN j)) ∧
      (∀ j, j + 8 ≤ 208 → o₂.mem.read64 (sp1 e₂ + ofN j) = v₂.mem.read64 (sp1 e₂ + ofN j)) := by
  have hb : 6688 ≤ bound := by unfold bound; omega
  have hb' : 208 ≤ bound := by omega
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨o₁, ec₁, tr₁, heb₁, hsp₁, admc₁, E₁, hl₁, run₁, g₁, opc₁, cr₁, fk₁⟩ :=
    callST pr.ent₁ pr.adm₁ hb hbig h₁ listed hN even target
  obtain ⟨o₂, ec₂, tr₂, heb₂, hsp₂, admc₂, E₂, hl₂, run₂, g₂, opc₂, cr₂, fk₂⟩ :=
    callST pr.ent₂ pr.adm₂ hb hbig₂ h₂ listed hN even target
  have eA : stArgs a lv w ((sp1 e₂).toNat + 32) (nodeAt m₂ a k) i s =
      stArgs a lv w ((sp1 e₁).toNat + 32) (nodeAt m₁ a k) i s := by rw [pr.sp1_same, pr.nodeAt_same]
  rw [eA] at admc₂ E₂
  obtain ⟨D, X, Z, S, hDB, hZ, hSp⟩ := pr.callMem hbig h₁.cr h₂.cr hag
  obtain ⟨r1, r2⟩ := h₁.range pr.adm₁ hb'
  obtain ⟨q1, q2⟩ := h₂.range pr.adm₂ hb'
  rw [pr.sp1_same] at q1 q2
  have rag : ∀ p, RdS (fun p => v₁.mem.read8 p) (stArgs a lv w ((sp1 e₁).toNat + 32) (nodeAt m₁ a k) i s) p →
      v₁.mem.read8 p = v₂.mem.read8 p := by
    intro p hp
    rcases hp with (hd | hc | hz) | hl | hr | hs
    · have hd' : descriptorBytes (fun p => v₁.mem.read8 p) a.type p := hd
      rw [hDB] at hd'; exact D p hd'
    · exact X p hc.1
    · have hz' : Within (ssz_hash_tree_root.zv e₁.base).toNat (65 * 32) p := by rw [← hZ]; exact hz
      exact Z p hz'
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within lv 80 p from hl)
      exact lvb j hj
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within ((sp1 e₁).toNat + 32) 16 p from hr)
      by_cases hj8 : j < 8
      · exact byte_of_u64eq (A := (sp1 e₁).toNat + 32) (r1.trans q1.symm) j hj8
      · have := byte_of_u64eq (A := (sp1 e₁).toNat + 32 + 8) (r2.trans q2.symm) (j - 8) (by omega)
        rwa [show (sp1 e₁).toNat + 32 + 8 + (j - 8) = (sp1 e₁).toNat + 32 + j by omega] at this
    · have hs' : Ssz.Contract.L0.slotSpan (descriptorAt (fun p => v₁.mem.read8 p) a.type) (fun p => v₁.mem.read8 p) i s p :=
        hs
      rw [hSp] at hs'; exact S p hs'
  obtain ⟨SA, LF⟩ := hsf _ _ _ ec₁ ec₂ E₁ E₂ hl₁ admc₁ admc₂ (by rw [heb₁, heb₂, pr.base])
    (by rw [hsp₁, hsp₂, pr.sp1_same]) rag _ _ _ _ _ _ (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  rw [heb₁] at SA
  obtain ⟨A1, C1, L1⟩ := SA
  have pcs : v₂.pc = v₁.pc := by rw [h₁.pc, h₂.pc, pr.base]
  have P1 := SegP.mk'' g₁ g₂ (by rw [pcs, A1]) (by rw [L1]) (by rw [pr.base, C1])
  rw [pr.sibR_same hag] at cr₂
  exact ⟨o₁, o₂, _, _, _, P1, opc₁, opc₂, cr₁, cr₂, fun j hj => LF _ (by
    obtain ⟨f1, f2, f3⟩ := st_fits pr.ent₁ h₁.cr.st
    have sF := (facts pr.ent₁ pr.adm₁).sF
    unfold Fits at sF
    unfold scr at sF
    unfold scratchSize at f3
    show Within lv 80 (addr (lv + j))
    unfold Within addr; rw [toNat_of (by omega)]; omega), fk₁, fk₂⟩

end

end Ssz.RISCV64.ssz_build_proof
