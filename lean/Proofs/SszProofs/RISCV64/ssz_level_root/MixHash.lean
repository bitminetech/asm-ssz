import SszProofs.RISCV64.ssz_level_root.Mix

/-! `ssz_level_root` with something mixed in: the call of `ssz_hash_pair` at 0x486 from `AtMix`
through its `equal` (`pathHash`), and both mixin paths from `After1` (`pathMix`). -/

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
open Ssz.Proofs.Reference.CallSite.LevelRootCall (MixSetup hpArgs mixWordOf hashPair_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u v : CPU}

/-- The four moves before the call of `ssz_hash_pair`. -/
theorem movesRun (adm : Adm b e m a) (h : AtMix b e m a v) :
    ∃ A, RQ Tr e.base v (Q b e m a) 0x47e [] (view1 a (sp1 e)) 0x486 [] (viewH a (sp1 e)) A 4 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have C0 : RQ Tr e.base v (Q b e m a) 0x47e [] (view1 a (sp1 e)) 0x480 [] _ _ 1 :=
    q1 hf (mvR at_6e (by imgR) (by decide) rfl (by decide) rfl)
  have C := ((C0.trans (q1 hf (mvR at_70 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addiR at_72 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_74 (by imgR) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) rfl⟩
  unfold viewH
  wkr

/-- The call memory of the hash call is a `MixSetup`. -/
theorem mixSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : AtMix b e m a v)
    {s3 : CPU} (hs : s3.mem = v.mem) : MixSetup m (mcOf s3) a (xOf e) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have cF := ent.1.2.2.1
  have shF := ent.1.2.2.2.2.2.1.2.1
  unfold Fits at cF shF
  have kp : ∀ p, readable m a p → ¬writable m a p → mcOf s3 p = m p := by
    intro p hp hn
    show s3.mem.read8 p = m p
    rw [hs]; exact h.keep p hp hn
  have hm' : mcOf s3 = fun p => v.mem.read8 p := by
    funext p; show s3.mem.read8 p = _; rw [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hw : Within a.ctx 64 (addr (a.ctx + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
    exact kp _ (Or.inl (Or.inr (Or.inl hw))) (fun hc => ctx_notW ent hw hc)
  · intro i hi
    have hw : Within (ctxSha m a.ctx) 24 (addr (ctxSha m a.ctx + i)) := by
      unfold Within addr; rw [toNat_of (by omega)]; omega
    exact kp _ (Or.inl (Or.inr (Or.inr (Or.inl (by unfold Within at hw ⊢; omega)))))
      (fun hc => sha_notW ent hw hc)
  · refine ⟨by rw [hx0]; have := adm.spAligned; omega, by unfold Fits; rw [hx0]; have := (e.cpu.reg 2).isLt; omega⟩
  · apply apart_of_disj (by omega) (by omega) (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) shF
    intro p h1 h2
    exact (adm.stackApart p (frame_stack (by omega) (x_frame adm (by omega) h1))).2.1
      (Or.inl (Or.inr (Or.inr (Or.inl h2))))
  · rw [hm']; exact h.wx
  · rw [hm']; exact h.root

/-- The call of `ssz_hash_pair` from `AtMix`, to `AtFin`. -/
theorem pathHash (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : AtMix b e m a v)
    (hm : (L m a).mixin ≠ 0) :
    ∃ t A n cs, Seg e.base e.cpu.mem v 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 5 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  obtain ⟨A1, R⟩ := movesRun adm h
  obtain ⟨s3, g3, st3⟩ := R.1 h.placed v (stMix h)
  have e3 : s3.mem = v.mem := st3.mem
  have MS := mixSetup ent adm hb h e3
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := hashPair_call ent MS hm
  have eqH : EqualAt Ssz.Contract.HashPair.spec .riscv64 ssz_hash_pair.stepBound
      (MachineL.machine Image.ssz_hash_pair ssz_hash_pair.args ssz_hash_pair.bound
        Ssz.Contract.HashPair.spec.readable Ssz.Contract.HashPair.spec.writable) (mcOf s3) (hpArgs a (xOf e)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE2
  have k10 : s3.reg 10 = ofN a.ctx := st3.known 10 _ rfl
  have k11 : s3.reg 11 = ofN a.out := st3.known 11 _ rfl
  have k12 : s3.reg 12 = sp1 e + 0x10 := st3.known 12 _ rfl
  have k13 : s3.reg 13 = ofN a.out := st3.known 13 _ rfl
  have k2 : s3.reg 2 = sp1 e := st3.known 2 _ rfl
  have cF := ent.1.2.2.1
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at cF oF
  obtain ⟨out2, A, n, cs, seg, ok, hn, hc, P2⟩ := callStep eqH adm (LocalCallL.Auth.trans h.auth st3.auth)
    st3.pc at_76 (by imgR) (by decide) (by decide) (fun _ => rfl)
    (by rw [e3]; exact h.chg) (by rw [k2]; exact sp1_eq)
    (show ssz_hash_pair.bound + 144 ≤ b by unfold ssz_hash_pair.bound; omega) (by decide)
    (argRegs4 k10 k11 (by rw [k12, ← x_eq]; rfl) k13)
    (by
      intro y hy
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_hash_pair.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (x_frame adm (by omega) h')))
    hWr2
  have hshaE : ctxSha (mcOf s3) a.ctx = ctxSha m a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame MS.ctxSame).2.2.2.2.1
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have lvl : Ssz.Contract.L0.WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => out2.mem.read8 p) a.level) := by
    rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => v.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      have hrd : readable m a (addr (a.level + i)) := Or.inr (Or.inl hw)
      have ns : ¬Machine.stack b e (addr (a.level + i)) := fun hst => (adm.stackApart _ hst).2.1 hrd
      rw [P2.keep _ ?_ (fun hcs => ns (cstack_stack (show 576 + 144 ≤ b by omega) hcs))]
      · show s3.mem.read8 _ = _
        rw [e3]
      · obtain ⟨_, _, _, _, _, _, _, _, h3, _, _, h6, _⟩ := ent
        have h6' := h6.2.2.1
        intro hw2
        rcases hw2 with hw2 | hw2
        · have hw2' : Within a.out 32 (addr (a.level + i)) := hw2
          unfold Apart at h3; unfold Within at hw hw2'; unfold levelSize at h3; omega
        · have hw2' : Within (ctxSha (mcOf s3) a.ctx + 24) 64 (addr (a.level + i)) := hw2
          rw [hshaE] at hw2'
          unfold Apart at h6'; unfold Within at hw hw2'; unfold levelSize at h6'; omega
  refine ⟨out2, A1 ++ A, 4 + n, [] ++ cs, (Seg.lift h.auth g3).trans seg,
    fun y hy => (List.mem_append.mp hy).elim (R.2 y) (ok y), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, P2.auth, P2.placed, P2.chg, ?_⟩⟩
  · have : ssz_hash_pair.stepBound (mcOf s3) (hpArgs a (xOf e)) = ssz_hash_pair.steps := rfl
    omega
  · intro c hcs
    rw [List.nil_append] at hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_hash]; exact (by decide : "ssz_hash_pair" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.HashPair.spec.callees, c ∈ spec.callees) c h'
  · rw [P2.pc, st3.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P2.sp, k2]
  · rw [P2.saved 8 (by decide), st3.frame 8 rfl, h.r8]
  · rw [P2.saved 27 (by decide), st3.frame 27 rfl, h.r27]
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [P2.fkeep _ (slot_frame adm (by omega) hk hi)]
    show s3.mem.read8 _ = _
    rw [e3]
  · exact (hres2 _ _ P2.res).2.2 lvl

/-- The paths with something mixed in. -/
theorem pathMix (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm : (L m a).mixin ≠ 0) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 15 + ssz_hash_pair.steps + afB ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a t := by
  have hmix : (L m a).mixin = 1 ∨ (L m a).mixin = 2 := by
    have := ent.2.1
    have h2 := Ssz.Proofs.Reference.LevelWalk.level_mixin _ m a.node a.slot _ ent.2.1
    omega
  rcases hmix with h1 | h2
  · obtain ⟨t, A, g, q, hAt⟩ := atMix1 ent adm hb h h1
    obtain ⟨t', A', n, cs, g', q', hn, hc, hF⟩ := pathHash ent adm hb hAt hm
    exact ⟨t', A ++ A', 10 + n, [] ++ cs, g.trans g', fun x hx => (List.mem_append.mp hx).elim (q x) (q' x),
      by omega, hc, hF⟩
  · obtain ⟨t, A, n1, cs1, g, q, hn1, hc1, hAt⟩ := afCall ent adm hb h h2
    obtain ⟨t', A', n, cs, g', q', hn, hc, hF⟩ := pathHash ent adm hb hAt hm
    refine ⟨t', A ++ A', n1 + n, cs1 ++ cs, g.trans g', fun x hx => (List.mem_append.mp hx).elim (q x) (q' x),
      by omega, ?_, hF⟩
    intro c hcc
    rcases List.mem_append.mp hcc with h' | h'
    · exact hc1 c h'
    · exact hc c h'

end

end Ssz.RISCV64.ssz_level_root
