import SszProofs.RISCV64.ssz_subtree_root.Turn

/-! `ssz_subtree_root`: one leaf turn up to the merge loop (`turnLeaf`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A 32-byte root in the work area keeps its value through stack-only stores. -/
theorem rootKeepS (ent : entry m a) (adm : Adm b e m a) {M : Memory} {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) {x : Nat} (h1 : a.work ≤ x)
    (h2 : x + 32 ≤ a.work + sz m a) :
    rootAt (fun p => (writes M W).read8 p) x = rootAt (fun p => M.read8 p) x := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  apply Ssz.Proofs.Reference.Frame.rootAt_same
  intro j hj
  have hw : Within x 32 (addr (x + j)) := within_addr _ _ _ hj (by omega)
  exact writes_keep_stack hW (wr_notStack adm (inWork ent h1 h2 hw))

theorem fr_in (ent : entry m a) {i : Nat} (hi : i ≤ dp m a) : a.work ≤ fr a i ∧ fr a i + 32 ≤ a.work + sz m a := by
  have LY := lay ent
  have e1 : fr a i = a.work + 8 + 32 * i := rfl
  omega

theorem hN_in (ent : entry m a) : a.work ≤ hN m a ∧ hN m a + 32 ≤ a.work + sz m a := by
  have LY := lay ent
  omega

theorem Fm_keepS (ent : entry m a) (adm : Adm b e m a) {M : Memory} {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) : Fm m a (writes M W) = Fm m a M :=
  Fm_congr (fun i hi => rootKeepS ent adm hW (fr_in ent hi).1 (fr_in ent hi).2)

theorem Hm_keepS (ent : entry m a) (adm : Adm b e m a) {M : Memory} {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) : Hm m a (writes M W) = Hm m a M :=
  rootKeepS ent adm hW (hN_in ent).1 (hN_in ent).2

theorem locW (adm : Adm b e m a) (hb : 128 ≤ b) (o v : Addr) (ho : o.toNat + 8 ≤ 128) :
    ∀ w ∈ [(sp1 e + o, v)], ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  rw [List.mem_singleton] at hw; subst hw
  exact loc_stack hb big o ho hi

/-- The view at the leaf call. -/
def viewC (e : Env) (m : Bytes) (a : Args) (k : Nat) : Regs :=
  regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx), (11, ofN a.level), (12, sp1 e), (13, ofN (lw m a)),
    (14, ofN (hN m a))])

theorem cvk_holds {u : CPU} {k : Nat} (h : Regs9 e m a u) (hk : u.reg 24 = ofN k) :
    ∀ p ∈ cv e m a ++ [(24, ofN k)], p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact cv_holds h p hp
  · rw [List.mem_singleton] at hp; subst hp; exact ⟨by dsimp only; omega, hk⟩

theorem toLeafCall (adm : Adm b e m a) (hb : 128 ≤ b) {u : CPU} {k : Nat} (hkm : k < mm m a)
    (M : MemOk b e m a u.mem) (hmm : mm m a < 2 ^ 64) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x14b0 [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14c4
      [(sp1 e + 0x0, ofN (lo m a) + ofN k)] (viewC e m a k) A 8 := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base u (Q b e m a) 0x14b0 [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14b4 []
      (regsOf (cv e m a ++ [(24, ofN k)])) [.fetch (e.base + ofN 0x14b0) 4] 1 :=
    q1 hf (brF (c := .geu) (vx := ofN k) (vy := ofN (mm m a)) at_a0 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu (by omega) hmm]; exact decide_eq_false (by omega)))
  have rv : (writes u.mem [(sp1 e + 0x0, ofN (lo m a) + ofN k)]).read64 (sp1 e + 0x10) = ofN (lw m a) := by
    rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw i hi => by
      rw [List.mem_singleton] at hw; subst hw
      show 8 ≤ (sp1 e + 0x10 + ofN i - (sp1 e + 0x0)).toNat
      unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)]
    exact M.lwSlot
  have C := ((((((B.trans
    (q1 hf (addR at_a4 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (store at_a8 (by imgS) (by decide) rfl rfl (loc_al spA big 0x0 (by decide) (by decide))
      (loc_perm adm hb M.auth 0x0 (by decide)).2) (loc_q adm hb 0x0 (by decide)).2)).trans
    (q1 hf (mvR at_aa (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_ac (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_ae (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_b0 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x10 (by decide) (by decide))
      (loc_perm adm hb M.auth 0x10 (by decide)).1 rv) (loc_q adm hb 0x10 (by decide)).1)).trans
    (q1 hf (mvR at_b2 (by imgS) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) rfl⟩
  unfold viewC cv; wkr

end

end Ssz.RISCV64.ssz_subtree_root
