import SszProofs.RISCV64.ssz_level_root.MixPre
import SszProofs.RISCV64.ssz_level_root.Sub
import SszProofs.RISCV64.ssz_active_fields_word.Main
import SszProofs.RISCV64.ssz_hash_pair.Main

/-! `ssz_level_root` with something mixed in, from `AtMix` (0x47e): the call of `ssz_hash_pair` at
0x486 through its `equal`, to `AtFin` (0x48a); and the mixin 2 path to `AtMix` (the call of
`ssz_active_fields_word` at 0x47a through its `equal`). -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.FrameMacros (slot)
open Ssz.Reference (valueLevel)
open Ssz.Proofs.Reference.Frame (AgreeOn u64At_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (MixSetup ActiveSetup afArgs hpArgs mixWordOf
  hashPair_call activeFields_call)

local notation "ofN" => BitVec.ofNat 64

/-- The step bound of `ssz_active_fields_word` at every memory. -/
def afB : Nat := 13 * 2 ^ 64 + 20

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem argRegs3 {t : CPU} {x0 x1 x2 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) :
    ∀ i (h : i < [x0, x1, x2].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u v : CPU}

theorem x_far (adm : Adm b e m a) (hb : 144 ≤ b) {p : Address} (hp : Within (xOf e) 32 p) :
    96 < (e.cpu.reg 2 - p).toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [xOf_eq adm hb] at hp
  unfold Within at hp
  generalize e.cpu.reg 2 = S at big hp
  bv_omega

/-- The view at the call of `ssz_active_fields_word`. -/
def viewA (m : Bytes) (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN (u64At m (a.level + 16))), (12, sp + 0x10)]

/-- The view at the call of `ssz_hash_pair`. -/
def viewH (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN a.out), (12, sp + 0x10), (13, ofN a.out)]

/-- From the `mixin` test to the call of `ssz_active_fields_word` (mixin 2). -/
theorem mix2Run (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm2 : (L m a).mixin = 2) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x456 [] (view1 a (sp1 e)) 0x47a [] (viewA m a (sp1 e)) A 7 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have mx : (ofN (L m a).mixin : Addr) ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    have hl : (L m a).mixin < 2 ^ 64 := u64_lt m _
    rw [toNat_of hl] at this
    have h00 : (L m a).mixin = 0 := this
    omega
  have tk : Branch.taken .ne (ofN (L m a).mixin) (0x1 : Addr) = true := by
    rw [hm2]; decide
  have C := ((((((mixinLoad ent adm h).trans
    (q1 hf (brF (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_4a (by imgR) (by decide) rfl rfl
      (by simp [Branch.taken]; exact mx)))).trans
    (q1 hf (liR at_4e (by imgR) (by decide) (by decide) (by decide)))).trans
    (q1 hf (brT (c := .ne) (vx := ofN (L m a).mixin) (vy := 0x1) at_50 (by imgR) (by decide) rfl rfl tk
      (T := 0x472) (by decide)))).trans
    (q1 hf (mvR at_62 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_64 (by imgR) (by decide) rfl (by decide) rfl (lvl_al ent (k := 16) (by omega) rfl)
      (lvl_canRead ent adm h (k := 16) (by omega)) (wk1 ent adm h (k := 16) (by omega)))
      (level_read ent adm (k := 16) (by omega)))).trans
    (q1 hf (addiR at_68 (by imgR) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) rfl⟩
  unfold viewA
  wkr

/-- The call memory of `ssz_active_fields_word` is an `ActiveSetup`. -/
theorem activeSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    {s2 : CPU} (hs : s2.mem = u.mem) : ActiveSetup m (mcOf s2) a (xOf e) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have cF := ent.1.2.2.1
  have dF : Fits a.desc (descriptorAt m a.desc).size := ent.1.1.2.1
  have hpos : 0 < (descriptorAt m a.desc).size := by
    obtain ⟨_, _, h1, _, h5, _, h7, _⟩ := ent.1.1
    unfold descFixed at h1
    omega
  unfold Fits at cF dF
  have hm' : mcOf s2 = fun p => u.mem.read8 p := by
    funext p; show s2.mem.read8 p = _; rw [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    show s2.mem.read8 p = m p
    rw [hs]; exact h.keep p hp.1 hp.2
  · rw [hm']
    exact sameBytes_of_u64eq (h.wsz.symm)
  · refine ⟨by rw [hx0]; have := adm.spAligned; omega, by unfold Fits; rw [hx0]; have := (e.cpu.reg 2).isLt; omega⟩
  · apply apart_of_disj (by omega) (by omega) (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) cF
    intro p h1 h2
    exact (adm.stackApart p (frame_stack (by omega) (x_frame adm (by omega) h1))).2.1
      (Or.inl (Or.inr (Or.inl h2)))
  · apply apart_of_disj (by omega) hpos (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) dF
    intro p h1 h2
    exact (adm.stackApart p (frame_stack (by omega) (x_frame adm (by omega) h1))).2.1
      (Or.inl (Or.inl h2))

/-- The call of `ssz_active_fields_word` (mixin 2): the state at 0x47e. -/
theorem afCall (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm2 : (L m a).mixin = 2) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 8 + afB ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtMix b e m a t := by
  have hbA : ssz_active_fields_word.bound = 0 := rfl
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  obtain ⟨A1, R⟩ := mix2Run ent adm hb h hm2
  obtain ⟨s2, g2, st2⟩ := R.1 h.placed u (st1 h)
  have e2 : s2.mem = u.mem := st2.mem
  have AS := activeSetup ent adm hb h e2
  obtain ⟨hE, hres, hRd, hWr⟩ := activeFields_call ent AS hm2
  have eqA : EqualAt Ssz.Contract.ActiveFieldsWord.spec .riscv64 ssz_active_fields_word.stepBound
      (MachineL.machine Image.ssz_active_fields_word ssz_active_fields_word.args ssz_active_fields_word.bound
        Ssz.Contract.ActiveFieldsWord.spec.readable Ssz.Contract.ActiveFieldsWord.spec.writable)
      (mcOf s2) (afArgs m a (xOf e)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_active_fields_word.equal _ _ hE
  have k10 : s2.reg 10 = ofN a.ctx := st2.known 10 _ rfl
  have k11 : s2.reg 11 = ofN (u64At m (a.level + 16)) := st2.known 11 _ rfl
  have k12 : s2.reg 12 = sp1 e + 0x10 := st2.known 12 _ rfl
  have k2 : s2.reg 2 = sp1 e := st2.known 2 _ rfl
  have cF := ent.1.2.2.1
  unfold Fits at cF
  have lA : (L m a).a < 2 ^ 64 := u64_lt m _
  obtain ⟨out2, A, n, cs, seg, ok, hn, hc, P⟩ := callStepW eqA adm (LocalCallL.Auth.trans h.auth st2.auth)
    st2.pc at_6a (by imgR) (by decide) (by decide) (fun _ => rfl)
    (by rw [e2]; exact h.chg) (by rw [k2]; exact sp1_eq)
    (show ssz_active_fields_word.bound + 144 ≤ b by omega) (by decide)
    (argRegs3 k10 k11 (by rw [k12, ← x_eq]; rfl))
    (by
      intro y hy
      simp only [ssz_active_fields_word.args, afArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_active_fields_word.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => Or.inl (hRd p hp))
    (fun p hp => Or.inr (x_frame adm (by omega) (hWr p hp)))
  have hK : ssz_active_fields_word.stepBound (mcOf s2) (afArgs m a (xOf e)) ≤ afB := by
    show 13 * u64At (mcOf s2) ((afArgs m a (xOf e)).node + 8) + 20 ≤ 13 * 2 ^ 64 + 20
    have := u64_lt (mcOf s2) ((afArgs m a (xOf e)).node + 8)
    omega
  have kpW : ∀ p, ¬Machine.stack b e p → out2.mem.read8 p = u.mem.read8 p := by
    intro p ns
    rw [P.keep p (fun hw => ns (frame_stack (by omega) (x_frame adm (by omega) (hWr p hw))))
      (fun hc => ns (cstack_stack (by omega) hc))]
    show s2.mem.read8 p = _
    rw [e2]
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at oF
  refine ⟨out2, A1 ++ A, 7 + n, [] ++ cs, (Seg.lift h.auth g2).trans seg,
    fun y hy => (List.mem_append.mp hy).elim (R.2 y) (ok y), by omega, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.auth, P.placed, P.chg, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hcs
    rw [List.nil_append] at hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_af]; exact (by decide : "ssz_active_fields_word" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.ActiveFieldsWord.spec.callees, c ∈ spec.callees) c h'
  · rw [P.pc, st2.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P.sp, k2]
  · rw [P.saved 8 (by decide), st2.frame 8 rfl, h.r8]
  · rw [P.saved 27 (by decide), st2.frame 27 rfl, h.r27]
  · rw [P.saved 9 (by decide)]; exact st2.known 9 _ rfl
  · rw [P.saved 18 (by decide)]; exact st2.known 18 _ rfl
  · rw [P.saved 19 (by decide)]; exact st2.known 19 _ rfl
  · rw [P.saved 20 (by decide)]; exact st2.known 20 _ rfl
  · intro p hrd hnw
    rw [kpW p (fun hst => (adm.stackApart p hst).2.1 hrd)]
    exact h.keep p hrd hnw
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [P.fkeep _ (slot_frame adm (by omega) hk hi) (fun hw => ?_)]
    · show s2.mem.read8 _ = _
      rw [e2]
    · have h1 := x_far adm (by omega) (hWr _ hw)
      have h2 := slot_near adm (show 144 ≤ b by omega) hk hi
      omega
  · refine (Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)).trans h.root
    have hw : writable m a (addr (a.out + i)) := Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact kpW _ (fun hst => (adm.stackApart _ hst).2.2 hw)
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      exact kpW _ (fun hst => (adm.stackApart _ hst).2.1 (Or.inr (Or.inl hw)))
  · exact (hres _ _ P.res).2

end

end Ssz.RISCV64.ssz_level_root
