import SszProofs.RISCV64.ssz_level_root.After
import SszProofs.RISCV64.MerkleRecBase
import SszProofs.RISCV64.ssz_verify_merkle_proof.Ops2
import SszProofs.Reference.CallSiteProgressiveCalls

/-! `ssz_level_root`: the first call as one segment, from the callee's `EqualAt` at the call
memory: `ssz_subtree_root` at 0x44a (then the `j` at 0x44e to 0x456) below the spine, and
`ssz_progressive_root` at 0x452 on it. Both end in `After1`. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.Reference (dataRoot)
open Ssz.Contract.L0 (WalkOf)
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn u64At_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup ProgSetup stArgs subtreeRoot_call progressiveRoot_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The call memory of the first call. -/
abbrev mcOf (s : CPU) : Bytes := fun p => s.mem.read8 p

/-- The arguments of the first call. -/
abbrev subArgs (e : Env) (a : Args) : Ssz.Contract.SubtreeRoot.Args := stArgs a (sp1 e).toNat

theorem viewJ_known {s : CPU} {sp : Addr} (h : ∀ x v, viewJ a sp x = some v → s.reg x = v) :
    s.reg 9 = ofN a.ctx ∧ s.reg 18 = ofN a.level ∧ s.reg 19 = ofN a.work ∧ s.reg 20 = ofN a.out ∧
    s.reg 2 = sp ∧ s.reg 10 = ofN a.ctx ∧ s.reg 11 = ofN a.level ∧ s.reg 12 = sp ∧ s.reg 13 = ofN a.work ∧
    s.reg 14 = ofN a.out :=
  ⟨h 9 _ rfl, h 18 _ rfl, h 19 _ rfl, h 20 _ rfl, h 2 _ rfl, h 10 _ rfl, h 11 _ rfl, h 12 _ rfl, h 13 _ rfl,
    h 14 _ rfl⟩

theorem argRegs5 {t : CPU} {x0 x1 x2 x3 x4 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) (h4 : t.reg 14 = ofN x4) :
    ∀ i (h : i < [x0, x1, x2, x3, x4].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3, x4][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

/-- The common end of both first calls: the callee returned in `out`, `u` is `out` after the `j` (or
`out` itself). -/
theorem mkAfter1 {d pc : Nat} {s out u : CPU} (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b)
    (st : St Tr e.base e.cpu pc (W1 e.cpu d) (viewJ a (sp1 e)) s)
    (hpc : u.pc = e.base + ofN 0x456) (hreg : ∀ r, u.reg r = out.reg r) (hmem : u.mem = out.mem)
    (hsp : out.reg 2 = s.reg 2) (hsaved : ∀ x ∈ calleeSaved, out.reg x = s.reg x)
    (hauth : Auth e.cpu.mem out.mem) (hpl : Placed e.base out.mem) (hchg : Chg b e (writable m a) m out.mem)
    (hkeep : ∀ p, ¬writable m a p → ¬CStack e 144 (b - 144) p → out.mem.read8 p = s.mem.read8 p)
    (hfk : ∀ p, Frame e 144 p → out.mem.read8 p = s.mem.read8 p)
    (hroot : rootAt (fun p => out.mem.read8 p) a.out = dataRoot (D m a) m (valueFuel (D m a)) (L m a))
    (hwalk : WalkOf m (Ssz.Reference.valueLevel (D m a) m a.node a.slot) (levelAt (fun p => out.mem.read8 p) a.level))
    (hzero : (L m a).mixin = 0 → result m a Status.OK (fun p => out.mem.read8 p))
    (hws : workSize (fun p => out.mem.read8 p) a.work = workSize m a.work) : After1 b e m a u := by
  have K := viewJ_known st.known
  have kp : ∀ p, readable m a p → s.mem.read8 p = m p := fun p hp => keep_readable adm (by omega) st.mem hp
  refine ⟨hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg, hsp, K.2.2.2.2.1]
  · rw [hreg, hsaved 8 (by decide), st.frame 8 rfl]
  · rw [hreg, hsaved 27 (by decide), st.frame 27 rfl]
  · rw [hreg, hsaved 9 (by decide), K.1]
  · rw [hreg, hsaved 18 (by decide), K.2.1]
  · rw [hreg, hsaved 19 (by decide), K.2.2.1]
  · rw [hreg, hsaved 20 (by decide), K.2.2.2.1]
  · rw [hmem]; exact hauth
  · rw [hmem]; exact hpl
  · rw [hmem]; exact hchg
  · intro p hrd hnw
    rw [hmem, hkeep p hnw (fun hc => (adm.stackApart p (cstack_stack (by omega) hc)).2.1 hrd)]
    exact kp p hrd
  · intro k hk
    rw [hmem, ← slots0 adm (by omega) st hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => hfk _ (slot_frame adm (by omega) hk hi))
  · rw [hmem] at *; simpa [hmem] using hroot
  · simpa [hmem] using hwalk
  · intro h0; simpa [hmem] using hzero h0
  · simpa [hmem] using hws

/-- The call of `ssz_subtree_root` (the depth is not 64), and the `j` after it. -/
theorem afterSub (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (hd : (L m a).depth ≠ 64)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a))
    {s : CPU} (st : St Tr e.base e.cpu 0x44a (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s) :
    ∃ u A n cs, Seg e.base e.cpu.mem s 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 2 + sbS (mcOf s) (subArgs e a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ After1 b e m a u := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hR := rangeSetup ent adm (by omega) st
  obtain ⟨hE, hres, hRd, hWr⟩ := subtreeRoot_call ent hR hd
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  have ent0 := ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep (eqS _ hE hD) adm st.auth st.pc Listed.at_3a (by imgR)
    (by decide) (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (w1_stack adm (by omega) _)) (by rw [K.2.2.2.2.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs5 K.2.2.2.2.2.1 K.2.2.2.2.2.2.1 (by rw [K.2.2.2.2.2.2.2.1]; exact hsp) K.2.2.2.2.2.2.2.2.1
      K.2.2.2.2.2.2.2.2.2)
    (by
      intro x hx
      simp only [Sub.args, subArgs, stArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h <;> rw [h]
      · omega
      · unfold levelSize at lF; omega
      · exact (sp1 e).isLt
      · omega
      · omega)
    (by simp only [Sub.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (frame_of_range adm (by omega) h)))
    hWr
  have hn' : n ≤ 1 + sbS (mcOf s) (subArgs e a) := hn
  obtain ⟨hst, hroot, hwalk, hzero⟩ := hres _ _ P.res
  have hws : workSize (fun p => out.mem.read8 p) a.work = workSize m a.work :=
    P.res.2.2.2.trans (u64At_same hR.work)
  have hcs : out.pc = e.base + ofN 0x44e := by
    rw [P.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  obtain ⟨u, gj, jpc, jreg, jmem⟩ := Ssz.RISCV64.ssz_verify_merkle_proof.Ops2.jump (N := 0x44e) (k := 2)
    (M := 0x456) (imm := 0x8) 0 adm.placed P.auth hcs (by imgR) (by decide) Listed.at_3e (by decide)
  refine ⟨u, A ++ [.fetch (e.base + ofN 0x44e) 2], n + 1, cs ++ [], seg.trans gj,
    fun x hx => (List.mem_append.mp hx).elim (ok x) (fun h => ?_), by omega, ?_,
    mkAfter1 ent0 adm hb st jpc jreg jmem P.sp P.saved P.auth P.placed P.chg
      (fun p hw hcst => P.keep p (fun hcw => hw (hWr p hcw)) hcst) P.fkeep hroot hwalk hzero hws⟩
  · simp only [List.mem_singleton] at h; subst h; exact Footprint.ok_fetch _ _
  · intro c hcs'
    rw [List.append_nil] at hcs'
    rcases hc c hcs' with h | h
    · rw [h, name_sub]; exact (by decide : "ssz_subtree_root" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.SubtreeRoot.spec.callees, c ∈ spec.callees) c h

/-- The call of `ssz_progressive_root` (the depth is 64). -/
theorem afterProg (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (hd : (L m a).depth = 64)
    {sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat}
    (eqP : ∀ mc, Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbP (Prog.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat))
    {s : CPU} (st : St Tr e.base e.cpu 0x452 (W1 e.cpu 0) (viewJ a (sp1 e)) s) :
    ∃ u A n cs, Seg e.base e.cpu.mem s 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + sbP (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ After1 b e m a u := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hR := progSetup ent adm (by omega) st
  have hsd : (L m a).depth = depthSpine := by rw [hd]; rfl
  obtain ⟨hE, hres, hRd, hWr⟩ := progressiveRoot_call ent hR hsd
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  have ent0 := ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep (eqP _ hE hD) adm st.auth st.pc Listed.at_42 (by imgR)
    (by decide) (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (w1_stack adm (by omega) _)) (by rw [K.2.2.2.2.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs5 K.2.2.2.2.2.1 K.2.2.2.2.2.2.1 (by rw [K.2.2.2.2.2.2.2.1]; exact hsp) K.2.2.2.2.2.2.2.2.1
      K.2.2.2.2.2.2.2.2.2)
    (by
      intro x hx
      simp only [Prog.args, Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h <;> rw [h]
      · omega
      · unfold levelSize at lF; omega
      · exact (sp1 e).isLt
      · omega
      · omega)
    (by simp only [Prog.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (frame_of_range adm (by omega) h)))
    hWr
  obtain ⟨hst, hroot, hwalk, hws0, hzero⟩ := hres _ _ P.res
  have hws : workSize (fun p => out.mem.read8 p) a.work = workSize m a.work := hws0
  have hpc : out.pc = e.base + ofN 0x456 := by
    rw [P.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  refine ⟨out, A, n, cs, seg, ok, hn, ?_,
    mkAfter1 ent0 adm hb st hpc (fun _ => rfl) rfl P.sp P.saved P.auth P.placed P.chg
      (fun p hw hcst => P.keep p (fun hcw => hw (hWr p hcw)) hcst) P.fkeep hroot hwalk hzero hws⟩
  intro c hcs'
  rcases hc c hcs' with h | h
  · rw [h, name_prog]; exact (by decide : "ssz_progressive_root" ∈ spec.callees)
  · exact (by decide : ∀ c ∈ Ssz.Contract.ProgressiveRoot.spec.callees, c ∈ spec.callees) c h

end

end Ssz.RISCV64.ssz_level_root
