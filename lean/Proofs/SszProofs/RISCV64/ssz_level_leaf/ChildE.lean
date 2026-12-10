import SszProofs.RISCV64.ssz_level_leaf.ChildD

/-! `ssz_level_leaf`, not packed: the whole path from the mode test to 0x3ee. -/

namespace Ssz.RISCV64.ssz_level_leaf

set_option maxHeartbeats 1600000

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf childLevel_call levelRoot_call RootSetup work_facts)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem frame_slot (adm : Adm b e m a) (hb : 96 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Frame e 96 (slot (e.cpu.reg 2) k + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold Frame slot
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

theorem slotsS (adm : Adm b e m a) (hb : 96 ≤ b) (hs : s.mem = writes e.cpu.mem (enterWrites e.cpu)) {k : Nat}
    (hk : k < 11) : s.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [hs]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk

/-- The path that is not packed, from the mode test. -/
theorem pathChild (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    {sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat}
    (eqR : ∀ mc, Ssz.Contract.LevelRoot.entry mc (rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbR (Root.machine (b - 96)) mc (rootArgs m a))
    {K : Nat} (hK : ∀ mc, AgreeOn (descriptorBytes m a.desc) m mc → sbR mc (rootArgs m a) ≤ K)
    {s0 : CPU} (st0 : St Tr e.base e.cpu 0x366 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) s0) :
    ∃ u A n cs, Seg e.base e.cpu.mem s0 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 17 + ssz_child_level.stepBound (fun p => s0.mem.read8 p) (clArgs a) + K ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  -- to the first call
  obtain ⟨A1, R1⟩ := toChild (b := b) (e := e) ent hm
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0
  obtain ⟨out, A2, n2, cs2, g2, q2, hn2, hc2, P, hag⟩ := callChild ent adm hb hm st
  have h : AfterC b e m a s out := ⟨st, P⟩
  have hres1 := ((childLevel_call ent hm hag).2.1 _ _ P.res).2 hg
  have hst0 : out.reg 10 = ofN 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_of (by decide)]; exact hres1.1
  have hmc : ssz_child_level.stepBound (mcOf s) (clArgs a) = ssz_child_level.stepBound (fun p => s0.mem.read8 p) (clArgs a) := by
    have : s.mem = s0.mem := by rw [st.mem, st0.mem]
    unfold mcOf; rw [this]
  -- to the second call
  obtain ⟨A3, R3⟩ := toRoot ent adm hb hm hg h
  obtain ⟨s2, g3, st2⟩ := R3.1 P.placed out (stC h hst0)
  have RS := rootSetup ent adm hb hm hg h st2.mem
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := levelRoot_call ent hm hg RS
  have hD2 : AgreeOn (descriptorBytes m a.desc) m (mcOf s2) := RS.agree.desc
  have k10 : s2.reg 10 = ofN a.ctx := st2.known 10 _ rfl
  have k11 : s2.reg 11 = ofN a.work + 0x8 := st2.known 11 _ rfl
  have k12 : s2.reg 12 = ofN a.work + 0x8 + 0x60 := st2.known 12 _ rfl
  have k13 : s2.reg 13 = ofN a.out := st2.known 13 _ rfl
  have k2 : s2.reg 2 = sp1 e := st2.known 2 _ rfl
  have cF := ent.1.2.2.1
  have oF := ent.2.2.2.2.2.2.2.2.1.2
  unfold Fits at cF oF
  obtain ⟨out2, A4, n4, cs4, g4, q4, hn4, hc4, P2⟩ := callStep (eqR _ hE2 hD2) adm
    (LocalCallL.Auth.trans P.auth st2.auth) st2.pc at_aa (by imgL) (by decide) (by decide) (fun _ => rfl)
    (by rw [st2.mem]; exact Chg.writesW P.chg (fun w hw i hi => by
      simp only [List.nil_append, List.mem_singleton] at hw; subst hw
      right; rw [cwA_eq a (by omega), ← BitVec.ofNat_add]
      exact Or.inr (Or.inl ⟨hm, by unfold Within; rw [toNat_of (by omega)]; omega⟩)))
    (by rw [k2]; unfold sp1; bv_omega) (show b - 96 + 96 ≤ b by omega) (by decide)
    (argRegs4 k10 (by rw [k11]; show _ = ofN (a.work + 8); rw [BitVec.ofNat_add]; rfl)
      (by rw [k12]; show _ = ofN (a.work + 8 + 96); rw [BitVec.ofNat_add, BitVec.ofNat_add]; rfl) k13)
    (by
      intro y hy
      simp only [Root.args, rootArgs, lrArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      have r1 : leafChildLevelAt a.work = a.work + 8 := rfl
      have r2 : leafChildWorkAt a.work = a.work + 8 + 96 := rfl
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> (try rw [r1]) <;> (try rw [r2]) <;> omega)
    (by simp only [Root.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h'))
    hWr2
  -- the level's walk words survive the second call
  have hWs : workSize (mcOf s2) (leafChildWorkAt a.work) = leafChildWorkSize (workSize m a.work) := RS.childWork.2
  have hSh : ctxSha (mcOf s2) a.ctx = ctxSha m a.ctx := RS.agree.shaEq
  obtain ⟨_, _, _, _, _, _, _, hWk, _, hOL, _, _, lS, _, _, _⟩ := id ent
  obtain ⟨_, _, wL, _, _, _⟩ := hWk hm
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have wk : ∀ o, o = 64 ∨ o = 72 → ∀ i, i < 8 → out2.mem.read8 (addr (a.level + o + i)) = out.mem.read8 (addr (a.level + o + i)) := by
    intro o ho i hi
    have hp : Within a.level 96 (addr (a.level + o + i)) := by
      unfold Within addr; rw [toNat_of (by omega)]; omega
    have ns : ¬Machine.stack b e (addr (a.level + o + i)) :=
      fun hst => (adm.stackApart _ hst).2.1 (Or.inr (Or.inl hp))
    rw [P2.keep _ ?_ (fun hc => ns (cstack_stack (show b - 96 + 96 ≤ b by omega) hc))]
    · show s2.mem.read8 _ = _
      exact keepS ent hm hg st2.mem (by
        unfold Apart at wL; unfold levelSize at wL; unfold Within at hp ⊢; omega)
    · have lSh := lS.2.2.1
      unfold Apart at wL hOL lSh
      unfold levelSize at wL hOL lSh
      intro hw
      rcases hw with hw | hw | hw | hw
      · have hw' : Within a.out 32 (addr (a.level + o + i)) := hw
        unfold Within at hp hw'; omega
      · have hw' : Within (leafChildWorkAt a.work) (workSize (mcOf s2) (leafChildWorkAt a.work)) (addr (a.level + o + i)) := hw
        rw [hWs] at hw'
        have r1 : leafChildWorkSize (workSize m a.work) = workSize m a.work - 104 := rfl
        have r2 : leafChildWorkAt a.work = a.work + 104 := rfl
        rw [r1, r2] at hw'
        unfold Within at hp hw'; omega
      · have hw' : Within (leafChildLevelAt a.work + 64) 16 (addr (a.level + o + i)) := hw
        have r1 : leafChildLevelAt a.work = a.work + 8 := rfl
        rw [r1] at hw'
        unfold Within at hp hw'; omega
      · have hw' : Within (ctxSha (mcOf s2) a.ctx + 24) 64 (addr (a.level + o + i)) := hw
        rw [hSh] at hw'
        unfold Within at hp hw'; omega
  have hold : ∀ o v, (o = 64 ∨ o = 72) → HoldsU64 (fun p => out.mem.read8 p) (a.level + o) v →
      HoldsU64 (fun p => out2.mem.read8 p) (a.level + o) v := fun o v ho hv =>
    ⟨hv.1, (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => out.mem.read8 p) (fun i hi => wk o ho i hi)).trans hv.2⟩
  refine ⟨out2, A1 ++ A2 ++ A3 ++ A4, 6 + n2 + 9 + n4, [] ++ cs2 ++ [] ++ cs4,
    ((g1.trans g2).trans (Seg.lift P.auth g3)).trans g4, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, P2.auth, P2.placed, P2.chg, ?_⟩⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact R1.2 x hx
    · exact q2 x hx
    · exact R3.2 x hx
    · exact q4 x hx
  · have := hK _ hD2
    omega
  · intro c hc
    simp only [List.mem_append, List.nil_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hc2 c hc
    · exact absurd hc List.not_mem_nil
    · rcases hc4 c hc with h' | h'
      · rw [h', name_root]; exact (by decide : "ssz_level_root" ∈ spec.callees)
      · exact (by decide : ∀ c ∈ Ssz.Contract.LevelRoot.spec.callees, c ∈ spec.callees) c h'
  · rw [P2.pc, st2.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P2.sp, k2]
  · rw [P2.saved 8 (by decide), st2.frame 8 rfl, P.saved 8 (by decide), st.frame 8 rfl]
  · rw [P2.saved 27 (by decide), st2.frame 27 rfl, P.saved 27 (by decide), st.frame 27 rfl]
  · intro k hk
    rw [← slotsS adm (by omega) st.mem hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    have hfr := frame_slot adm (by omega) hk hi
    rw [P2.fkeep _ hfr]
    show s2.mem.read8 _ = _
    rw [keepS ent hm hg st2.mem ?_, P.fkeep _ hfr]
    intro hw
    apply (adm.stackApart _ (frame_stack (show 96 ≤ b by omega) hfr)).2.2
    refine Or.inr (Or.inl ⟨hm, ?_⟩)
    unfold Within at hw ⊢; omega
  · have r2 := (hres2 _ _ P2.res).2
    refine ⟨rfl, r2, ?_, ?_, fun _ => ?_⟩
    · have := hold 64 _ (Or.inl rfl) hres1.2.2.1
      simp only [if_neg hm]; exact this
    · have := hold 72 _ (Or.inr rfl) hres1.2.2.2
      simp only [if_neg hm]; exact this
    · obtain ⟨_, _, _, _, wSh, _⟩ := hWk hm
      have wSh' := wSh.2.2.1
      apply Ssz.Proofs.Reference.Frame.u64At_same (m := m)
      intro i hi
      have hw8 : Within a.work (workSize m a.work) (addr (a.work + i)) :=
        Ssz.Proofs.Reference.Frame.within_addr _ _ _ (by omega) (by omega)
      have hs8 : Within a.work 8 (addr (a.work + i)) :=
        Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega)
      have ns : ¬Machine.stack b e (addr (a.work + i)) := fun hst => (adm.stackApart _ hst).2.2
        (Or.inr (Or.inl ⟨hm, hw8⟩))
      show out2.mem.read8 _ = m _
      rw [P2.keep _ ?_ (fun hc => ns (cstack_stack (show b - 96 + 96 ≤ b by omega) hc))]
      · show s2.mem.read8 _ = _
        rw [keepS ent hm hg st2.mem (by unfold Within at hs8 ⊢; omega)]
        obtain ⟨_, _, wL2, _, _, _⟩ := hWk hm
        have hs8' := hs8
        unfold Apart levelSize at wL2
        unfold Within at hs8'
        refine keepC adm hb h ns ?_
        intro hc
        rcases hc with hc | hc
        · unfold Within at hc; omega
        · unfold Ssz.Contract.L0.walkBytes Within at hc; omega
      · intro hw
        unfold Apart at hOL wSh'
        rcases hw with hw | hw | hw | hw
        · have hw' : Within a.out 32 (addr (a.work + i)) := hw
          obtain ⟨_, hWO, _⟩ := hWk hm
          unfold Apart at hWO
          unfold Within at hw' hs8; omega
        · have hw' : Within (leafChildWorkAt a.work) (workSize (mcOf s2) (leafChildWorkAt a.work)) (addr (a.work + i)) := hw
          have r2 : leafChildWorkAt a.work = a.work + 104 := rfl
          rw [r2] at hw'
          unfold Within at hw' hs8; omega
        · have hw' : Within (leafChildLevelAt a.work + 64) 16 (addr (a.work + i)) := hw
          have r1 : leafChildLevelAt a.work = a.work + 8 := rfl
          rw [r1] at hw'
          unfold Within at hw' hs8; omega
        · have hw' : Within (ctxSha (mcOf s2) a.ctx + 24) 64 (addr (a.work + i)) := hw
          rw [hSh] at hw'
          unfold Within at hw' hs8; omega

end

end Ssz.RISCV64.ssz_level_leaf
