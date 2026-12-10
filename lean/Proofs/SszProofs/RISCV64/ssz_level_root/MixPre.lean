import SszProofs.RISCV64.ssz_level_root.Zero
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.RISCV64.MerkleRecBytes

/-! `ssz_level_root` with something mixed in: from the `mixin` test to 0x47e, where both mix-in
paths meet (`AtMix`). The 32-byte word goes to `sp + 16`: for mixin 1 the length, stored here; for
mixin 2 the active fields word, written by `ssz_active_fields_word` (called at 0x47a). -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Reference (dataRoot)
open Ssz.Contract.L0 (WalkOf)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (mixWordOf)

local notation "ofN" => BitVec.ofNat 64

/-- The stores of the length word. -/
def W2 (sp : Addr) (len : Nat) : List (Addr × Addr) :=
  [] ++ [(sp + 0x10, ofN len)] ++ [(sp + 0x18, 0)] ++ [(sp + 0x20, 0)] ++ [(sp + 0x28, 0)]

/-- The view at the hash call. -/
def view2 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN a.out), (12, sp + 0x10), (13, ofN a.out)]


/-- The address of the mix-in word. -/
abbrev xOf (e : Env) : Nat := (sp1 e).toNat + 16

/-- The state at 0x47e: the first call is done, the mix-in word is at `xOf e`. -/
structure AtMix (b : Nat) (e : Env) (m : Bytes) (a : Args) (v : CPU) : Prop where
  pc : v.pc = e.base + ofN 0x47e
  sp : v.reg 2 = sp1 e
  r8 : v.reg 8 = e.cpu.reg 8
  r27 : v.reg 27 = e.cpu.reg 27
  r9 : v.reg 9 = ofN a.ctx
  r18 : v.reg 18 = ofN a.level
  r19 : v.reg 19 = ofN a.work
  r20 : v.reg 20 = ofN a.out
  auth : Auth e.cpu.mem v.mem
  placed : Placed e.base v.mem
  chg : Chg b e (writable m a) m v.mem
  keep : ∀ p, readable m a p → ¬writable m a p → v.mem.read8 p = m p
  slots : ∀ k, k < 11 → v.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  root : rootAt (fun p => v.mem.read8 p) a.out = dataRoot (D m a) m (valueFuel (D m a)) (L m a)
  walk : WalkOf m (Ssz.Reference.valueLevel (D m a) m a.node a.slot) (levelAt (fun p => v.mem.read8 p) a.level)
  wx : rootAt (fun p => v.mem.read8 p) (xOf e) = mixWordOf (D m a) (L m a)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u : CPU}

theorem stMix {v : CPU} (h : AtMix b e m a v) : St Tr e.base v 0x47e [] (view1 a (sp1 e)) v := by
  refine ⟨h.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v' hx
  have := regsOf_weaken (R := fun x => some (v.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN a.ctx),
      (18, ofN a.level), (19, ofN a.work), (20, ofN a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some h.sp⟩, ⟨by decide, congrArg some h.r9⟩,
      ⟨by decide, congrArg some h.r18⟩, ⟨by decide, congrArg some h.r19⟩, ⟨by decide, congrArg some h.r20⟩⟩)
    x v' hx
  simpa using this

theorem xOf_eq (adm : Adm b e m a) (hb : 144 ≤ b) : xOf e = (e.cpu.reg 2).toNat - 128 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold xOf; rw [sp1_toNat (by omega)]; omega

theorem x_frame (adm : Adm b e m a) (hb : 144 ≤ b) {p : Address} (hp : Within (xOf e) 32 p) : Frame e 144 p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [xOf_eq adm hb] at hp
  unfold Within at hp; unfold Frame
  generalize e.cpu.reg 2 = S at big hp
  constructor <;> bv_omega

theorem w2_stack (adm : Adm b e m a) (hb : 144 ≤ b) (len : Nat) :
    ∀ w ∈ W2 (sp1 e) len, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W2, List.nil_append, List.mem_append, List.mem_singleton] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl
  · exact stack_below (128 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (120 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (112 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (104 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)

theorem w2_far (adm : Adm b e m a) (hb : 144 ≤ b) (len : Nat) :
    ∀ w ∈ W2 (sp1 e) len, ∀ i < 8, 96 < (e.cpu.reg 2 - (w.1 + ofN i)).toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W2, List.nil_append, List.mem_append, List.mem_singleton] at hw
  unfold sp1 at hw
  generalize e.cpu.reg 2 = S at big hw
  rcases hw with ((rfl | rfl) | rfl) | rfl <;> bv_omega

theorem slot_near (adm : Adm b e m a) (hb : 144 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    (e.cpu.reg 2 - (slot (e.cpu.reg 2) k + ofN i)).toNat ≤ 96 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold slot
  generalize e.cpu.reg 2 = S at big
  bv_omega

theorem add_lit (S : Addr) : S + 0x10 + ofN 8 = S + 0x18 := by bv_omega
theorem add_lit2 (S : Addr) : S + 0x10 + ofN 16 = S + 0x20 := by bv_omega
theorem add_lit3 (S : Addr) : S + 0x10 + ofN 24 = S + 0x28 := by bv_omega
theorem x_eq : ofN (xOf e) = sp1 e + 0x10 := by
  unfold xOf; rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- A byte the stores of the length word leave. -/
theorem keep2 {t : CPU} (adm : Adm b e m a) (hb : 144 ≤ b) (len : Nat)
    (hs : t.mem = writes u.mem (W2 (sp1 e) len)) {p : Address} (hp : ¬Machine.stack b e p) :
    t.mem.read8 p = u.mem.read8 p := by
  rw [hs]; exact writes_keep_stack (w2_stack adm hb _) hp

/-- From the `mixin` test to 0x47e with the length word stored (mixin 1). -/
theorem mix1Run (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm1 : (L m a).mixin = 1) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x456 [] (view1 a (sp1 e)) 0x47e (W2 (sp1 e) (L m a).length)
      (view1 a (sp1 e)) A 10 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have mx : (ofN (L m a).mixin : Addr) ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    have hl : (L m a).mixin < 2 ^ 64 := u64_lt m _
    rw [toNat_of hl] at this
    have h00 : (L m a).mixin = 0 := this
    omega
  have nt : Branch.taken .ne (ofN (L m a).mixin) (0x1 : Addr) = false := by
    rw [hm1]; simp [Branch.taken]
  have C := (((((((((mixinLoad ent adm h).trans
    (q1 hf (brF (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_4a (by imgR) (by decide) rfl rfl
      (by simp [Branch.taken]; exact mx)))).trans
    (q1 hf (liR at_4e (by imgR) (by decide) (by decide) (by decide)))).trans
    (q1 hf (brF (c := .ne) (vx := ofN (L m a).mixin) (vy := 0x1) at_50 (by imgR) (by decide) rfl rfl nt))).trans
    (q2 hf (load at_54 (by imgR) (by decide) rfl (by decide) rfl (lvl_al ent (k := 56) (by omega) rfl)
      (lvl_canRead ent adm h (k := 56) (by omega)) (wk1 ent adm h (k := 56) (by omega)))
      (level_read ent adm (k := 56) (by omega)))).trans
    (q2 hf (store at_58 (by imgR) (by decide) rfl rfl (loc_al adm (by omega) (k := 16) (by omega) rfl)
      (loc_cw adm (by omega) h.auth (k := 16) (by omega))) (okw adm (by omega) (k := 16) (by omega)))).trans
    (q2 hf (storeZ at_5a (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 24) (by omega) rfl)
      (loc_cw adm (by omega) h.auth (k := 24) (by omega))) (okw adm (by omega) (k := 24) (by omega)))).trans
    (q2 hf (storeZ at_5c (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 32) (by omega) rfl)
      (loc_cw adm (by omega) h.auth (k := 32) (by omega))) (okw adm (by omega) (k := 32) (by omega)))).trans
    (q2 hf (storeZ at_5e (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 40) (by omega) rfl)
      (loc_cw adm (by omega) h.auth (k := 40) (by omega))) (okw adm (by omega) (k := 40) (by omega)))).trans
    (q1 hf (jumpR at_60 (by imgR) (by decide) (T := 0x47e) (by decide)))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) rfl⟩
  wkr

/-- The state at 0x47e for mixin 1. -/
theorem atMix1 (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm1 : (L m a).mixin = 1) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 10 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtMix b e m a t := by
  obtain ⟨A, R⟩ := mix1Run ent adm hb h hm1
  obtain ⟨t, g, su⟩ := R.1 h.placed u (st1 h)
  have hx0 := xOf_eq adm (by omega) (e := e)
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have kp : ∀ {p : Address}, ¬Machine.stack b e p → t.mem.read8 p = u.mem.read8 p :=
    fun hp => keep2 adm (by omega) _ su.mem hp
  have au : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans h.auth su.auth
  have chg : Chg b e (writable m a) m t.mem := by
    rw [su.mem]; exact Chg.writes h.chg (w2_stack adm (by omega) _)
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at oF
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  refine ⟨t, A, Seg.lift h.auth g, R.2, su.pc, su.known 2 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, au,
    placed_of_chg adm au chg, chg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [su.frame 8 rfl, h.r8]
  · rw [su.frame 27 rfl, h.r27]
  · exact su.known 9 _ rfl
  · exact su.known 18 _ rfl
  · exact su.known 19 _ rfl
  · exact su.known 20 _ rfl
  · intro p hrd hnw
    rw [kp (fun hst => (adm.stackApart p hst).2.1 hrd)]
    exact h.keep p hrd hnw
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [su.mem]
    apply writes_read8_keep
    intro w hw j hj he
    have hfar := w2_far adm (by omega) (L m a).length w hw j hj
    rw [← he] at hfar
    have hf := slot_near adm (show 144 ≤ b by omega) hk hi
    omega
  · refine (Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)).trans h.root
    have hw : writable m a (addr (a.out + i)) := Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact kp (fun hst => (adm.stackApart _ hst).2.2 hw)
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      exact kp (fun hst => (adm.stackApart _ hst).2.1 (Or.inr (Or.inl hw)))
  · show rootAt (fun p => t.mem.read8 p) (xOf e) = _
    rw [su.mem]
    unfold W2 mixWordOf
    rw [if_pos hm1]
    exact rootAt_mixin_nested u.mem (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) (u64_lt m _)
      x_eq.symm (by rw [x_eq]; exact (add_lit _).symm) (by rw [x_eq]; exact (add_lit2 _).symm)
      (by rw [x_eq]; exact (add_lit3 _).symm)

end

end Ssz.RISCV64.ssz_level_root
