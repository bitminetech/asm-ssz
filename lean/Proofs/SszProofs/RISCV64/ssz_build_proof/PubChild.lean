import SszProofs.RISCV64.ssz_build_proof.PubCallC

/-! `ssz_build_proof` public trace: the facts after a call of `ssz_child_level` (`CallCOut`) and the block
after it, with its exact access list (`child_post`, from `child_step`): the child `Level` at `work + 8`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState nextState)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Reference (valueLevel childLevel)

local notation "ofN" => BitVec.ofNat 64

/-- What the call of `ssz_child_level` leaves (the one-run facts of `callC`). -/
structure CallCOut (b : Nat) (e : Env) (m : Bytes) (a : Args) (lv w q : Nat) (v out : CPU) : Prop where
  pc : out.pc = v.pc + 4#64
  saved : ∀ x ∈ calleeSaved, out.reg x = v.reg x
  sp : out.reg 2 = v.reg 2
  inv : Inv b e m a out.mem
  auth : Auth e.cpu.mem out.mem
  placed : Placed e.base out.mem
  chg : Chg b e (writable m a) m out.mem
  hch : ∀ p, out.mem.read8 p ≠ v.mem.read8 p → writable m a p → Within (w + 8) 96 p ∨ Within (lv + 64) 16 p
  fw : ∀ k, k + 8 ≤ 208 → out.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k)
  gapS : Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = true →
    out.reg 10 = ofN 0x1b
  okS : Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = false →
    out.reg 10 = 0 ∧ HoldsLevel (fun p => out.mem.read8 p) (w + 8)
      (childLevel (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).1

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {q : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The block after the call of `ssz_child_level`: the state at label 31 of the child level. -/
theorem child_post (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtC b e m a P lv w i s used acc q v) {out : CPU} (O : CallCOut b e m a lv w q v out)
    (hng : Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = false) :
    ∃ t, Seg e.base e.cpu.mem out 0 t 0 ([.fetch (e.base + ofN 0xd58) 4] ++ rNext_acc_A (e := e) (w := w)) (1 + 7) [] ∧ t.pc = e.base + ofN 0xbec ∧
      HoldsLevel (fun p => t.mem.read8 p) (w + 8)
        (childLevel (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).1 ∧
      Cr b e m a P (w + 8) (w + 104) (childSlot (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).1
        (childSlot (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).2 used acc t := by
  obtain ⟨opc, osaved, osp, inv1, au1, pl1, chg1, hch1, fw1, hgs, hok⟩ := O
  obtain ⟨h10, hold⟩ := hok hng
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := scr_facts ent adm hbig
  have C := h.cr
  obtain ⟨f1, f2, f3⟩ := st_fits ent C.st
  obtain ⟨d1, d2, -, -, -⟩ := lvF C.st
  have hmode : (levelAt (fun p => v.mem.read8 p) lv).mode ≠ modePacked := by
    show u64At _ lv ≠ 0; rw [d1]; exact h.hm
  have hq : q < (levelAt (fun p => v.mem.read8 p) lv).count := by
    show q < u64At _ (lv + 8); rw [d2]; exact h.hq
  have hwc := work_room ent C.st hmode hq
  have hwc2 := Ssz.Proofs.Reference.CallSite.BuildProofCall.work_child ent C.st hmode hq hng
  have hwE := C.st.wEnd
  obtain ⟨-, hcv, -⟩ := Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.type i s _ q ent.1.1 C.st.level hmode hq hng
  have n72 := need72 ent.1.1 hcv
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, hBS, -⟩ := id ent
  unfold Fits at sF bF
  -- bytes of the scratch outside the child level and the walk fields, and every branch byte, are kept
  have keepO : ∀ p, writable m a p → ¬Within (w + 8) 96 p → ¬Within (lv + 64) 16 p →
      out.mem.read8 p = v.mem.read8 p := fun p hw h1 h2 => by
    by_contra hne
    rcases hch1 p hne hw with h3 | h3
    · exact h1 h3
    · exact h2 h3
  have wsame : u64At (fun p => out.mem.read8 p) w = u64At (fun p => v.mem.read8 p) w :=
    Ssz.Proofs.Reference.Frame.u64At_same fun j hj => keepO _
      (Or.inr (by unfold scratchBytes Within addr; rw [toNat_of (by omega)]; omega))
      (by unfold Within addr; rw [toNat_of (by omega)]; omega)
      (by unfold Within addr; rw [toNat_of (by omega)]; omega)
  have ws : 104 ≤ u64At (fun p => out.mem.read8 p) w := by rw [wsame]; exact hwc
  obtain ⟨R2, hR⟩ := rNext_acc (lv := lv) (used := used) ent adm (by omega) au1 ⟨by omega, by omega⟩ C.st.w8 ws
  have RB := (q1 hfq (brF (base := e.base) (c0 := out) (R := Function.update (viewK m a e lv w used) 10 (some (ofN 0)))
    at_248 (by imgB) (by decide) rfl rfl (by decide))).trans
    (R2.strengthen (fun x v' hx => by
      by_cases hx10 : x = 10
      · subst hx10; exfalso; unfold viewK regsOf at hx; simp [List.lookup] at hx
      · rw [Function.update_of_ne hx10]; exact hx))
  obtain ⟨t, g2, st2⟩ := RB.1 pl1 out (stN h opc osaved osp (c := 0) (by rw [h10]; rfl))
  have hm : t.mem = writes out.mem (nextW w (u64At (fun p => out.mem.read8 p) w)) := st2.mem
  have K : ∀ x v', viewK m a e (w + 8) (w + 104) used x = some v' → t.reg x = v' :=
    fun x v' hx => st2.known x v' (hR x v' hx)
  have hin : ∀ y ∈ nextW w (u64At (fun p => out.mem.read8 p) w), ∀ j < 8, Within (w + 104) 8 (y.1 + ofN j) := by
    intro y hy j hj
    simp only [nextW, List.nil_append, List.mem_singleton] at hy
    subst hy
    unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have cw : ∀ y ∈ nextW w (u64At (fun p => out.mem.read8 p) w), ∀ j < 8, CallW m a (y.1 + ofN j) :=
    fun y hy j hj => callW_scr ent (by omega) (by omega) (hin y hy j hj)
  have keepT : ∀ p, ¬Within (w + 104) 8 p → t.mem.read8 p = out.mem.read8 p := fun p hp => by
    rw [hm]; exact writes_read8_keep fun y hy j hj he => hp (he ▸ hin y hy j hj)
  have keepB : ∀ p, Within a.branch (branchSize m a.branch) p → t.mem.read8 p = v.mem.read8 p := fun p hp => by
    have hpS : ¬Within a.scratch (scratchSize m a.scratch) p := fun h' => by
      unfold Within at h' hp; unfold Apart at hBS; omega
    rw [keepT p (fun h' => hpS (by unfold Within at h' ⊢; omega)),
      keepO p (Or.inl hp) (fun h' => hpS (by unfold Within at h' ⊢; omega))
        (fun h' => hpS (by unfold Within at h' ⊢; omega))]
  have chgT : Chg b e (writable m a) m t.mem := by
    rw [hm]; exact Chg.writesW chg1 fun y hy j hj => Or.inr (cw y hy j hj).1
  have authT : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans au1 st2.auth
  have hchild : HoldsLevel (fun p => t.mem.read8 p) (w + 8)
      (childLevel (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).1 := by
    rw [hm]
    refine holdsLevel_same hold (same_of_writes (by omega) fun y hy j hj h1 => ?_)
    have := hin y hy j hj
    unfold Within at this h1; omega
  have hwork : HoldsU64 (fun p => t.mem.read8 p) (w + 104) (workSize (fun p => v.mem.read8 p) w - 104) := by
    refine ⟨by have := u64_lt (fun p => v.mem.read8 p) w; unfold workSize; omega, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), hm,
      show ofN (w + 104) = ofN (w + 104) + 0x0 from (add0 _).symm]
    unfold nextW
    rw [snoc_hit, toNat_of (by have := u64_lt (fun p => out.mem.read8 p) w; omega), wsame]
    rfl
  refine ⟨t, Seg.lift au1 g2, st2.pc, hchild,
    ⟨K 2 _ rfl, K 9 _ rfl, K 18 _ rfl, K 19 _ rfl, K 20 _ rfl, K 21 _ rfl, K 22 _ rfl, K 23 _ rfl, K 24 _ rfl,
    K 25 _ rfl, K 26 _ rfl, by rw [st2.frame 8 rfl, osaved 8 (by decide), C.r8],
    by rw [st2.frame 27 rfl, osaved 27 (by decide), C.r27], ?_, ?_, C.p01, fun hP => ?_, authT,
    placed_of_chg adm authT chgT, chgT, nextState ent C.st hmode hq hng hchild hwork, C.usedLe, C.len, fun hP => ?_⟩⟩
  · rw [hm]; exact inv1.writes ent adm (by omega) (by omega) fun y hy j hj => Or.inr (cw y hy j hj)
  · have e1 : t.mem.read64 (sp1 e + 0x38) = out.mem.read64 (sp1 e + 0x38) := by
      apply Ssz.RISCV64.Bytes.read64_eq
      intro j hj
      apply keepT
      intro h'
      have hst : Machine.stack b e (sp1 e + 0x38 + ofN j) := fr_stack (e := e) (by omega) big (k := 56) (by omega) hj
      exact (adm.stackApart _ hst).2.2 (Or.inr (by unfold scratchBytes Within; unfold Within at h'; omega))
    rw [e1, show sp1 e + 0x38 = sp1 e + ofN 56 from rfl, fw1 56 (by omega)]; exact C.pass
  · obtain ⟨e1, e2, e3⟩ := C.head hP
    have hd : ∀ j, j + 8 ≤ 24 → u64At (fun p => t.mem.read8 p) (a.branch + j) =
        u64At (fun p => v.mem.read8 p) (a.branch + j) := fun j hj =>
      Ssz.Proofs.Reference.Frame.u64At_same fun c hc => keepB _ (by
        unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact ⟨(hd 8 (by omega)).trans e1, (hd 16 (by omega)).trans e2, e3⟩
  · obtain ⟨-, -, e3⟩ := C.head hP
    exact written_br ent e3 (C.nodes hP) (by have := (C.len hP).1; have := C.usedLe; omega) keepB

set_option maxHeartbeats 4000000 in
/-- The block after a call of `ssz_child_level` at a gap: `PATH_INTO_GAP` at LEAVE. -/
theorem child_gap_post (h : AtC b e m a P lv w i s used acc q v) {out : CPU} (O : CallCOut b e m a lv w q v out)
    (hg : Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = true) :
    ∃ t, Seg e.base e.cpu.mem out 0 t 0 [.fetch (e.base + ofN 0xd58) 4] 1 [] ∧ ExitSt b e m a 0x1b t := by
  have C := h.cr
  obtain ⟨opc, osaved, osp, inv1, au1, pl1, chg1, hch1, fw1, hgs, hok⟩ := O
  have h10 := hgs hg
  have RB : RQ Tr e.base out (Q b e m a) 0xd58 [] (Function.update (viewK m a e lv w used) 10 (some (ofN 0x1b)))
      0xe60 [] (Function.update (viewK m a e lv w used) 10 (some (ofN 0x1b))) _ 1 :=
    q1 hfq (brT (T := 0xe60) at_248 (by imgB) (by decide) rfl rfl (by decide) (by decide))
  obtain ⟨t, g2, st2⟩ := RB.1 pl1 out (stN h opc osaved osp h10)
  have hm : t.mem = out.mem := st2.mem
  refine ⟨t, Seg.lift au1 g2, ?_⟩
  refine ⟨st2.pc, st2.known 2 _ ?_, by rw [st2.frame 8 rfl, osaved 8 (by decide), C.r8],
    by rw [st2.frame 27 rfl, osaved 27 (by decide), C.r27], st2.known 10 _ rfl, hm ▸ inv1,
    LocalCallL.Auth.trans au1 st2.auth, hm ▸ pl1, hm ▸ chg1⟩
  rw [Function.update_of_ne (show (2 : Reg) ≠ 10 by decide)]; rfl

end

end Ssz.RISCV64.ssz_build_proof
