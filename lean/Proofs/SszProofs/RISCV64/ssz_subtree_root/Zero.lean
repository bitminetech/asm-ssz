import SszProofs.RISCV64.ssz_subtree_root.Copy

/-! `ssz_subtree_root` with no data in the range (`count ≤ lo`): the zero root of `depth` from
the zero table into `out`, then the end (offsets 0x4e0 to 0x50a, `pathZero`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

theorem shl5 {x : Nat} (hx : x ≤ 64) : (ofN x <<< (5 : BitVec 6).toNat : Addr) = ofN (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_of (by omega), toNat_of (by omega)]
  show x <<< 5 % 2 ^ 64 = 32 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem add_ofN {x y : Nat} (h : x + y < 2 ^ 64) : (ofN x + ofN y : Addr) = ofN (x + y) := by
  rw [BitVec.ofNat_add]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The view before the copy of the zero path. -/
def viewZ (e : Env) (m : Bytes) (a : Args) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (22, ofN a.out), (6, ofN (ctxZero m a.ctx) + ofN (dp m a) <<< (5 : BitVec 6).toNat)]

theorem ctx_rd (ent : entry m a) {o : Nat} (ho : o + 8 ≤ 64) : ∀ i < 8, readable m a (ofN (a.ctx + o) + ofN i) := by
  intro i hi
  have cF : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  left; right; left
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The zero path to the copy. -/
theorem zeroPre (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hle : cnt m a ≤ lo m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x4dc (enterWrites e.cpu) (viewB e m a) 0x4ea (enterWrites e.cpu)
      (viewZ e m a) A 4 := by
  have F := facts ent adm
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have c40 := ctx_rd ent (o := 40) (by omega)
  have hx := ent.1
  have zF : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := hx.2.2.2.2.2.2.1.1
  have zA : ctxZero m a.ctx % 8 = 0 := (Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf ent).2.1
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  have rv : (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := by
    rw [e40, rd_enter adm hb c40]; rfl
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x4dc (enterWrites e.cpu) (viewB e m a) 0x4e0 (enterWrites e.cpu)
      (viewB e m a) [.fetch (e.base + ofN 0x4dc) 4] 1 := q1 hf (brF (c := .ltu) (vx := ofN (lo m a)) (vy := ofN (cnt m a)) at_2c (by imgS) (by decide) rfl rfl
    (by rw [tk_ltu F.loLt F.cntLt]; simp; omega))
  have C := ((B.trans
    (q2 hf (load at_30 (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e40]; exact al8 (by have := hx.2.1; omega) (by have := F.cF; omega)) (by rw [e40]; exact rd_perm adm c40) rv)
      (by rw [e40]; exact rd_q c40))).trans
    (q1 hf (slliR at_34 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_38 (by imgS) (by decide) rfl (by decide) rfl rfl))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewZ; wkr

/-- **The zero path**: from the test to the end state. -/
theorem pathZero (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hle : cnt m a ≤ lo m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x4dc (enterWrites e.cpu) (viewB e m a) s) :
    ∃ u A, Seg e.base e.cpu.mem s 0 u 0 A 13 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtFin b e m a u ∧
      ∀ i < 80, u.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  have F := facts ent adm
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hx := ent.1
  have zF : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := hx.2.2.2.2.2.2.1.1
  have zA : ctxZero m a.ctx % 8 = 0 := (Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf ent).2.1
  have hZT := hx.2.2.2.2.2.2.1.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, h17, -⟩ := id ent
  have oZ := h17.2.2.2
  obtain ⟨A1, R1⟩ := zeroPre ent adm hb hle
  obtain ⟨s1, g1, st1⟩ := R1.1 adm.placed s st
  have k6 : s1.reg 6 = ofN (ctxZero m a.ctx + 32 * dp m a) := by
    rw [st1.known 6 _ rfl, shl5 F.d64, add_ofN (by have := F.d64; omega)]
  have k22 : s1.reg 22 = ofN a.out := st1.known 22 _ rfl
  have d64 := F.d64
  have chg1 : Chg b e (writable m a) m s1.mem := by
    rw [st1.mem]; exact Chg.writes (Chg.entry adm) (enter_stack adm hb)
  obtain ⟨t, A2, g2, q2, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st1.pc (by imgS) (by decide)
    (by decide) (by decide) at_3a at_3e at_42 at_46 at_4a at_4e at_52 at_56 k6 k22 (by omega) F.oF
    (by omega) F.oA (by unfold Apart at oZ; omega)
    (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by unfold Within at hp ⊢; omega))))))
    (fun p hp => Or.inl hp) (st1.auth) chg1
  have stJ : St Tr e.base t (0x4ea + 32) [] (regsOf [(2, sp1 e)]) t := stOf tpc (by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide, (treg 2 (by decide) (by decide)).trans (st1.known 2 _ rfl)⟩)
  obtain ⟨u, g3, st3⟩ := (jumpR (c0 := t) (W := []) (R := regsOf [(2, sp1 e)]) (T := 0x65e) at_5a (by imgS) (by decide)
    (by decide)) (placed_of_chg adm tau tchg) t stJ
  -- every byte off `out` and the stack keeps its entry value
  have keep : ∀ p, ¬Within a.out 32 p → ¬Machine.stack b e p → u.mem.read8 p = m p := by
    intro p h1 h2
    rw [st3.mem]
    show t.mem.read8 p = m p
    rw [tkeep p h1, st1.mem, writes_keep_stack (enter_stack adm hb) h2, adm.memory]
  refine ⟨u, A1 ++ (A2 ++ [_]), ((Seg.lift (Ssz.RISCV64.Bytes.Auth.refl _) g1).trans
    (g2.trans (Seg.lift tau g3))).cast rfl (by omega) rfl, ?_, ⟨st3.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · exact R1.2 x hx
    · exact q2 x hx
    · subst hx; exact Footprint.ok_fetch _ _
  · exact st3.known 2 _ rfl
  · rw [st3.frame 8 rfl, treg 8 (by decide) (by decide), st1.frame 8 rfl]
  · rw [st3.frame 27 rfl, treg 27 (by decide) (by decide), st1.frame 27 rfl]
  · intro k hk
    rw [st3.mem]
    show t.mem.read64 _ = _
    rw [Ssz.RISCV64.Bytes.read64_eq s1.mem t.mem _ (fun i hi => tkeep _ (fun hw =>
      wr_notStack adm (Or.inl hw) (frame_stack (by omega) (slot_frame big hk hi)))), st1.mem]
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk
  · rw [st3.mem]; exact tau
  · rw [st3.mem]; exact tchg
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [show (fun p => u.mem.read8 p) = (fun p => t.mem.read8 p) by rw [st3.mem]; rfl, troot]
      have h0 : rootAt (fun p => s1.mem.read8 p) (ctxZero m a.ctx + 32 * dp m a) =
          rootAt m (ctxZero m a.ctx + 32 * dp m a) := by
        apply Ssz.Proofs.Reference.Frame.rootAt_same
        intro i hi
        have hw : Within (ctxZero m a.ctx) (65 * 32) (addr (ctxZero m a.ctx + 32 * dp m a + i)) :=
          by unfold Within addr; rw [toNat_of (by omega)]; omega
        show s1.mem.read8 _ = m _
        rw [st1.mem, writes_keep_stack (enter_stack adm hb)
          (rd_notStack adm (Or.inl (Or.inr (Or.inr (Or.inr hw))))), adm.memory]
      rw [h0]
      show bytesAt m _ 32 = _
      rw [hZT _ d64]
      unfold Ssz.Reference.subtreeRoot
      exact (Ssz.Proofs.Reference.SubtreeWalk.t_zero _ _ _ _ hle).symm
    · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := m) (fun i hi => ?_)]
      · exact ent.2.1.2
      · have lF := F.lF
        have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
        refine keep _ (fun ho => ?_) (rd_notStack adm (Or.inr (Or.inl hw)))
        unfold Apart levelSize at h13; unfold Within at ho hw; omega
    · apply Ssz.Proofs.Reference.Frame.u64At_same (m := m)
      intro i hi
      have LY := lay ent
      have eS : sz m a = workSize m a.work := rfl
      have hw : Within a.work (workSize m a.work) (addr (a.work + i)) := within_addr _ _ _ (by omega) (by omega)
      refine keep _ (fun ho => ?_) (wr_notStack adm (Or.inr (Or.inl hw)))
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := id ent
      unfold Apart at h11; unfold Within at ho hw; omega
  · intro i hi
    have lF := F.lF
    have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
    refine keep _ (fun ho => ?_) (rd_notStack adm (Or.inr (Or.inl hw)))
    unfold Apart levelSize at h13; unfold Within at ho hw; omega

end

end Ssz.RISCV64.ssz_subtree_root
