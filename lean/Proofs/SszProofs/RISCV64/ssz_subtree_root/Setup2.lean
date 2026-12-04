import SszProofs.RISCV64.ssz_subtree_root.Setup

/-! `ssz_subtree_root`: offsets 0x1484 to the loop head 0x14b0: the frontier and `h` addresses,
the leaf work address in the frame, the leaf work's size word when the level is not packed, and
the state `AtL` with `k = 0` (`toLoop`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeLeaves leafLoop)
open Ssz.RISCV64 (localAt Alu)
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

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

abbrev rawL (a : Args) (d : Nat) : Addr := rawH a d + 0x20

theorem rawL_eq (ent : entry m a) : rawL a (dp m a) = ofN (lw m a) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have eS : sz m a = workSize m a.work := rfl
  rw [rawL, rawH_eq ent, e2, BitVec.ofNat_add]; rfl

/-- The stores of the setup. -/
abbrev W1 (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  enterWrites e.cpu ++ [(sp1 e + 0x10, rawL a (dp m a))]

abbrev lwW (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [(rawL a (dp m a) + 0x0, ofN (sz m a) - (rawL a (dp m a) - ofN a.work))]

theorem w1_stack (adm : Adm b e m a) (hb : 128 ≤ b) : ∀ w ∈ W1 e m a, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  rcases List.mem_append.mp hw with hw | hw
  · exact enter_stack adm hb w hw i hi
  · rw [List.mem_singleton] at hw; subst hw
    exact loc_stack hb big 0x10 (by decide) hi

/-- A word off the stack after stack-only stores holds its entry value. -/
theorem rd_W {W : List (Addr × Addr)} (adm : Adm b e m a) (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i))
    {x : Nat} (hx : ∀ i < 8, ¬Machine.stack b e (ofN x + ofN i)) :
    (writes e.cpu.mem W).read64 (ofN x) = ofN (u64At m x) := by
  rw [Ssz.RISCV64.Bytes.read64_eq e.cpu.mem _ _ (fun i hi => writes_keep_stack hW (hx i hi)), read64_u64 adm.memory]

/-- The view before the mode test. -/
def viewM (e : Env) (m : Bytes) (a : Args) : Regs :=
  regsOf [(28, ofN (L m a).mode), (6, rawL a (dp m a)), (0, 0), (2, sp1 e), (9, ofN a.ctx), (18, ofN a.level),
    (19, ofN (lo m a)), (20, ofN (dp m a)), (21, ofN a.work), (22, ofN a.out), (23, ofN (mm m a)),
    (25, ofN a.work + 0x8), (26, rawH a (dp m a))]

/-- The view at the loop head. -/
def viewL (e : Env) (m : Bytes) (a : Args) : Regs :=
  regsOf [(24, 0x0), (0, 0), (2, sp1 e), (9, ofN a.ctx), (18, ofN a.level),
    (19, ofN (lo m a)), (20, ofN (dp m a)), (21, ofN a.work), (22, ofN a.out), (23, ofN (mm m a)),
    (25, ofN a.work + 0x8), (26, rawH a (dp m a))]

theorem layA (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x1484 (enterWrites e.cpu) (viewK e m a) 0x149a (W1 e m a) (viewM e m a) A 7 := by
  have F := facts ent adm
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have l0 := level_rd ent (o := 0) (by omega)
  have e0 : (ofN a.level + 0x0 : Addr) = ofN (a.level + 0) := by rw [Nat.add_zero]; exact addZ _
  have rv : (writes e.cpu.mem (W1 e m a)).read64 (ofN a.level + 0x0) = ofN (L m a).mode := by
    rw [e0, rd_W adm (w1_stack adm hb) (fun i hi => rd_notStack adm (l0 i hi))]; rfl
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x1484 (enterWrites e.cpu) (viewK e m a) 0x1488 (enterWrites e.cpu)
      (Function.update (viewK e m a) 25 (some (ofN a.work + 0x8))) [.fetch (e.base + ofN 0x1484) 4] 1 :=
    q1 hf (addiR at_74 (by imgS) (by decide) rfl (by decide) rfl)
  have C := ((((B.trans
    (q1 hf (addiR at_78 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (slliR at_7c (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_7e (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (addiR at_80 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_84 (by imgS) (by decide) rfl rfl (loc_al F.spA big 0x10 (by decide) (by decide))
      (loc_perm adm hb (Ssz.RISCV64.Bytes.Auth.refl _) 0x10 (by decide)).2) (loc_q adm hb 0x10 (by decide)).2)
  have C2 := C.trans (q2 hf (load at_86 (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e0]; exact al8 (by have := F.lA; omega) (by have := F.lF; omega)) (by rw [e0]; exact rd_perm adm l0) rv)
      (by rw [e0]; exact rd_q l0))
  refine ⟨_, RQ.weaken C2 ?_⟩
  unfold viewM; wkr

theorem layP (ent : entry m a) (adm : Adm b e m a) (hp : (L m a).mode = modePacked) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x149a (W1 e m a) (viewM e m a) 0x14b0 (W1 e m a) (viewL e m a) A 2 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x149a (W1 e m a) (viewM e m a) 0x14ae (W1 e m a) (viewM e m a)
      [.fetch (e.base + ofN 0x149a) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := ofN (L m a).mode) (vy := 0) at_8a (by imgS) (by decide) rfl rfl
      (by rw [tk_eq0 (show (L m a).mode < 2 ^ 64 from u64_lt m _)]; exact decide_eq_true hp) (by decide))
  have C := B.trans (q1 hf (liR at_9e (by imgS) (by decide) rfl (by decide)))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewL; wkr

theorem lw_writable (ent : entry m a) (hlt : lo m a < cnt m a) (hm : (L m a).mode ≠ modePacked) {i : Nat} (hi : i < 8) :
    writable m a (ofN (lw m a) + ofN i) ∧ (ofN (lw m a) + ofN i : Addr).toNat = lw m a + i := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have h104 := lws_big ent hlt hm
  have ht : (ofN (lw m a) + ofN i : Addr).toNat = lw m a + i := by
    rw [← BitVec.ofNat_add, toNat_of (by omega)]
  exact ⟨Or.inr (Or.inl (by unfold Within; rw [ht]; omega)), ht⟩

theorem layN (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    (hm : (L m a).mode ≠ modePacked) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x149a (W1 e m a) (viewM e m a) 0x14b0 (W1 e m a ++ lwW m a) (viewL e m a) A 6 := by
  have F := facts ent adm
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have w3 := (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a ent).2.2.1
  have hL := rawL_eq ent
  have hw0 : ∀ i < 8, ¬Machine.stack b e (ofN a.work + ofN i) := by
    intro i hi
    refine wr_notStack adm (Or.inr (Or.inl ?_))
    unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have e0 : (ofN a.work + 0x0 : Addr) = ofN (a.work + 0) := by rw [Nat.add_zero]; exact addZ _
  have rv : (writes e.cpu.mem (W1 e m a)).read64 (ofN a.work + 0x0) = ofN (sz m a) := by
    rw [e0, rd_W adm (w1_stack adm hb) (by rw [Nat.add_zero]; exact hw0)]; rfl
  have mx : ofN (L m a).mode ≠ (0 : Addr) := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [toNat_of (show (L m a).mode < 2 ^ 64 from u64_lt m _)] at this
    exact hm this
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x149a (W1 e m a) (viewM e m a) 0x149e (W1 e m a) (viewM e m a)
      [.fetch (e.base + ofN 0x149a) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := ofN (L m a).mode) (vy := 0) at_8a (by imgS) (by decide) rfl rfl
      (by rw [tk_eq0 (show (L m a).mode < 2 ^ 64 from u64_lt m _)]; exact decide_eq_false hm))
  have wl : ∀ {i : Nat}, i < 8 → _ := fun {i} hi => lw_writable ent hlt hm (i := i) hi
  have C := ((B.trans (q1 hf (subR at_8e (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (load at_92 (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e0]; exact al8 (by have := F.w8; omega) (by omega))
      (by rw [e0]; exact Ssz.RISCV64.Mem.canRead_from _ _ _ (fun i hi => (adm.writePerm _ (Or.inr (Or.inl (by
        unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega)))).1)) rv)
      (by rw [e0]; apply Footprint.ok_read; intro i hi _ _; right; right; left
          have hi' : i < 8 := hi
          unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega))).trans
    (q1 hf (subR at_96 (by imgS) (by decide) rfl (by decide) rfl rfl))
  have eL0 : (rawL a (dp m a) + 0x0 : Addr) = ofN (lw m a) := by rw [addZ, hL]
  have C2 := (C.trans (q2 hf (store at_9a (by imgS) (by decide) rfl rfl
      (by rw [eL0, toNat_of (by omega)]; exact w3)
      (by rw [eL0]; exact Ssz.RISCV64.Mem.canWrite_from _ _ _ (fun i hi => (adm.writePerm _ (wl hi).1).2))
      ) (by rw [eL0]; apply Footprint.ok_write; intro i hi _ _; exact (wl hi).1))).trans
    (q1 hf (liR at_9e (by imgS) (by decide) rfl (by decide)))
  refine ⟨_, RQ.congrW (RQ.weaken C2 ?_) rfl⟩
  unfold viewL; wkr

end

end Ssz.RISCV64.ssz_subtree_root
