import SszProofs.ARM64.ssz_level_leaf.Measure
import SszProofs.ARM64.ssz_level_leaf.ChildB
import SszProofs.ARM64.MerkleRecSteps


/-!
The child path of `ssz_level_leaf`: the BL to `ssz_level_root` (1160) and the whole
callee, from the induction hypothesis (`IHRoot`), under `LeafCall.levelRoot_call`.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The induction hypothesis for `ssz_level_root` below a `ssz_level_leaf` call. -/
def IHRoot (m : Bytes) (a : LevelLeaf.Args) : Prop :=
  ∀ e' m' a', LevelRoot.entry m' a' →
    MeasureP.measure4 (LevelRoot.D m' a') a'.node .root < MeasureP.measure4 (LevelLeaf.D m a) a.node .leaf →
    rootM.admissible e' m' a' → EqualAt rootSpec stRoot rootM e' m' a'

theorem lr_args {t : State} {a' : LevelRoot.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a'.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a'.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a'.work)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a'.out) :
    ∀ i (h : i < (rootArgs a').length), t.readReg64 (x i) = BitVec.ofNat 64 (rootArgs a')[i] := by
  intro i hi
  simp only [rootArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem lr_fit {a' : LevelRoot.Args} (f1 : a'.ctx < 2 ^ 64) (f2 : a'.level < 2 ^ 64) (f3 : a'.work < 2 ^ 64)
    (f4 : a'.out < 2 ^ 64) : ∀ v ∈ rootArgs a', v < 2 ^ 64 := by
  intro v hv
  simp only [rootArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

theorem lr_len (a' : LevelRoot.Args) : (rootArgs a').length ≤ 30 := by
  simp only [rootArgs, List.length_cons, List.length_nil]; omega

/-- The facts after the call of `ssz_level_root`. -/
structure RtOut (e : Env) (m : Bytes) (a : LevelLeaf.Args) (t g : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 1164
  good : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0x0000000000000038#64) t :: evs)
  lv : ∃ l, l + 1 ≤ leafLv m a ∧ evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K l
  out : rootAt (fun p => g.mem.read8 p) a.out =
    leafRoot (LevelLeaf.D m a) m (valueFuel (LevelLeaf.D m a)) (LevelLeaf.L m a) (LevelLeaf.idx m a)
  w64 : HoldsU64 (fun p => g.mem.read8 p) (a.level + 64)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.1
  w72 : HoldsU64 (fun p => g.mem.read8 p) (a.level + 72)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.2
  wsz : workSize (fun p => g.mem.read8 p) a.work = workSize m a.work
  kept : ∀ p, ¬LevelLeaf.writable m a p → ¬stack e p → g.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem child_root (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false)
    (ih : IHRoot m a) {t : State} (mo : MidOut e m a t) :
    ∃ g evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t g (mkEvent e.sha (.bl 0x0000000000000038#64) t :: evs) ∧
      RtOut e m a t g evs := by
  have r := room he A
  have al := A.spAligned
  have ft := fit A
  obtain ⟨big, wend⟩ := work_big he hmode hg
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, hW, _, hOL, _, hSO, hSL, hVO, hVL, e1, _, e3, _, c1, c2, _⟩ := id he
  obtain ⟨_, hWO, hWL, _, hSW, hVW⟩ := hW hmode
  -- the call memory
  have keepS : ∀ p, sharedReads m a.ctx a.desc p →
      ¬Written m a.ctx a.out a.work (workSize m a.work) a.level p → t.mem.read8 p = m p := by
    intro p hp hw
    refine mo.kept p (fun h => hw (Or.inr (Or.inl h))) (fun h => hw (Or.inr (Or.inr (Or.inl h))))
      (notStack A (Or.inl (Or.inl hp)))
  have keepV : ∀ p, slotSpan (LevelLeaf.D m a) m a.node a.slot p →
      ¬Written m a.ctx a.out a.work (workSize m a.work) a.level p → t.mem.read8 p = m p := by
    intro p hp hw
    refine mo.kept p (fun h => hw (Or.inr (Or.inl h))) (fun h => hw (Or.inr (Or.inr (Or.inl h))))
      (notStack A (Or.inl (Or.inr (Or.inr (Or.inr hp)))))
  have hs : LeafCall.RootSetup m (fun p => t.mem.read8 p) a :=
    ⟨l0agree_of_kept he.1 keepS hSO hSW hSL e1 e3 c1, span_of_kept keepV hVO hVW hVL c2, mo.child, mo.cwork⟩
  obtain ⟨entR, resR, rdR, wrR⟩ := LeafCall.levelRoot_call he hmode hg hs
  have shaE := shaInput_agree hs.agree
  generalize hmc : (fun p => t.mem.read8 p) = mc at hs entR resR rdR wrR shaE
  have hdesc : AgreeOn (descriptorBytes m a.desc) m mc := hs.agree.desc
  generalize hcn : LeafCall.childOf m a = cn at entR resR rdR wrR
  have hcn1 : cn.1 = (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (LevelLeaf.L m a)
      (LevelLeaf.idx m a)).1 := by rw [← hcn]; rfl
  have hlt := child_levels_lt m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv hL hmode hk hg
  rw [← hcn1] at hlt
  have hlv : rootLv mc (LeafCall.lrArgs a cn.1 cn.2) = levelsOf (descriptorAt m a.desc) cn.1 :=
    levelsOf_agree hv hdesc cn.1
  have hlvL : leafLv m a = levelsOf (descriptorAt m a.desc) a.node := rfl
  have hmeas : MeasureP.measure4 (LevelRoot.D mc (LeafCall.lrArgs a cn.1 cn.2)) (LeafCall.lrArgs a cn.1 cn.2).node .root <
      MeasureP.measure4 (LevelLeaf.D m a) a.node .leaf := by
    show MeasureP.measure4 (descriptorAt mc a.desc) cn.1 .root < MeasureP.measure4 (descriptorAt m a.desc) a.node .leaf
    rw [Ssz.ARM64.ssz_level_leaf.measure4_agree hv hdesc, hcn1]
    exact Measure.measure4_leaf_root m a.desc a.node a.slot _ _ hv hL hmode hk hg
  have hBc : 96 + tR (rootLv mc (LeafCall.lrArgs a cn.1 cn.2)) ≤ Bnd m a := by
    rw [hlv]; exact stackT_leaf_root hlt
  have tsp : t.sp = S0 e.state := mo.ctx.sp
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 96 := by rw [tsp, S0_eq]
  have pcT : t.pc + 0x0000000000000038#64 = e.base + BitVec.ofNat 64 1216 := by rw [mo.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans mo.ctx.keep
  obtain ⟨_, e2, _, _, wE, wF⟩ := LeafCall.work_facts he hmode
  have admR : rootM.admissible (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t
      (tR (rootLv mc (LeafCall.lrArgs a cn.1 cn.2)))) mc (LeafCall.lrArgs a cn.1 cn.2) := by
    rw [← hmc]
    refine callee_adm (k := 96) (L := fun _ => False) A keepT mo.ctx.linked mo.ctx.running
      (by omega) spu (rootSpec_stack _ _ _) (by rw [hmc]; exact hBc)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (lr_args mo.x0 mo.x1 mo.x2 mo.x3) (lr_len _)
      (lr_fit ft.1 (by show leafChildLevelAt a.work < 2 ^ 64; unfold levelSize at e2; omega)
        (by show leafChildWorkAt a.work < 2 ^ 64; omega) ft.2.2.2.2) (fun p hp => hp.elim) ?_ ?_
    · intro p hp
      rw [hmc] at hp
      rcases rdR p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro p hp; rw [hmc] at hp; exact wrR p hp
  have callee := ih _ _ _ entR hmeas admR
  have hlvB : rootLv mc (LeafCall.lrArgs a cn.1 cn.2) + 1 ≤ leafLv m a := by rw [hlv]; exact hlt
  generalize hBc' : tR (rootLv mc (LeafCall.lrArgs a cn.1 cn.2)) = Bc at admR callee hBc
  have AR : Admissible 1216 (rootArgs (LeafCall.lrArgs a cn.1 cn.2)) Bc
      (LevelRoot.readable mc (LeafCall.lrArgs a cn.1 cn.2)) (LevelRoot.writable mc (LeafCall.lrArgs a cn.1 cn.2))
      (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) mc := by
    have h : Admissible 1216 (rootArgs (LeafCall.lrArgs a cn.1 cn.2))
        (rootSpec.stackBound .arm64 mc (LeafCall.lrArgs a cn.1 cn.2))
        (rootSpec.readable mc (LeafCall.lrArgs a cn.1 cn.2)) (rootSpec.writable mc (LeafCall.lrArgs a cn.1 cn.2))
        (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) mc := admR
    rw [rootSpec_stack, rootSpec_readable, rootSpec_writable, hBc'] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch⟩ := step_lcall (ret := e.state.readReg64 (x 30)) mo.ctx mo.pc
    (by decide) i1160 (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admR callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrR p h)
      · exact Or.inr (cstack p h))
  have hroom := AR.stackRoom
  rw [callee_sp] at hroom
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) false evs,
      LevelRoot.readable mc (LeafCall.lrArgs a cn.1 cn.2) p ∨ LevelRoot.writable mc (LeafCall.lrArgs a cn.1 cn.2) p := by
    have h := G.reads; rw [rootSpec_readable, rootSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) true evs,
      LevelRoot.writable mc (LeafCall.lrArgs a cn.1 cn.2) p := by
    have h := G.writes; rw [rootSpec_writable] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) evs, c ∈ names := by
    have h := G.calls; rw [rootSpec_callees] at h; exact h
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) evs ≤ Bc := by
    have h := G.stack; rw [rootSpec_stack, hBc'] at h; exact h
  have gT : evs.length ≤ stRoot mc (LeafCall.lrArgs a cn.1 cn.2) := G.steps
  have gRes : LevelRoot.result mc (LeafCall.lrArgs a cn.1 cn.2) (project
      (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) g evs).status (fun p => g.mem.read8 p) := by
    have h := G.result; rw [rootSpec_result] at h; exact h
  have gU : ∀ p, ¬LevelRoot.writable mc (LeafCall.lrArgs a cn.1 cn.2) p →
      ¬stack (calleeEnv e.base e.sha (.bl 0x0000000000000038#64) t Bc) p → g.mem.read8 p = t.mem.read8 p := by
    have h := unch; rw [rootSpec_writable] at h; exact h
  clear G unch
  -- bytes the callee does not write
  have notRW : ∀ p, (Ssz.Layout.Within a.level levelSize p ∨ Ssz.Layout.Within a.work 8 p) →
      ¬LevelRoot.writable mc (LeafCall.lrArgs a cn.1 cn.2) p := by
    intro p hp hw
    have ws : workSize mc (leafChildWorkAt a.work) = leafChildWorkSize (workSize m a.work) := hs.childWork.2
    have hsha := afs_not hSL
    have hshaW := afs_not hSW
    rcases hw with hw | hw | hw | hw
    · have hw' : Ssz.Layout.Within a.out 32 p := hw
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp hw'
      · unfold Ssz.Layout.Apart at hOL; unfold levelSize at hOL hp; omega
      · unfold Ssz.Layout.Apart at hWO; omega
    · have hw' : Ssz.Layout.Within (leafChildWorkAt a.work) (leafChildWorkSize (workSize m a.work)) p := by
        rw [← ws]; exact hw
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp hw' <;> unfold leafChildWorkAt leafChildWorkSize at hw'
      · unfold Ssz.Layout.Apart levelSize at hWL; unfold levelSize at hw' hp; omega
      · unfold levelSize at hw'; omega
    · have hw' : Ssz.Layout.Within (leafChildLevelAt a.work + 64) 16 p := hw
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp hw' <;> unfold leafChildLevelAt at hw'
      · unfold Ssz.Layout.Apart levelSize at hWL; unfold levelSize at hp; omega
      · omega
    · have hw' : shaInput m a.ctx p := by rw [← shaE]; exact hw
      have h88 : Ssz.Layout.Within (ctxSha m a.ctx) 88 p := by
        unfold shaInput Ssz.Layout.Within at hw'; unfold Ssz.Layout.Within; omega
      rcases hp with hp | hp
      · exact hsha.2.2.1 p h88 hp
      · exact hshaW.2.2.1 p h88 (by unfold Ssz.Layout.Within at hp ⊢; omega)
  have gt : ∀ p, (Ssz.Layout.Within a.level levelSize p ∨ Ssz.Layout.Within a.work 8 p) →
      g.mem.read8 p = t.mem.read8 p := by
    intro p hp
    refine gU p (notRW p hp) (fun h => ?_)
    have h' := inner.sub p h
    rcases hp with hp | hp
    · exact notStack A (Or.inl (Or.inr (Or.inl hp))) h'
    · exact notStack A (Or.inr (Or.inr (Or.inl ⟨hmode, by unfold Ssz.Layout.Within at hp ⊢; omega⟩))) h'
  have hF := level_fit he
  refine ⟨g, evs, sg, ⟨cg, by rw [gpc], ?_, ⟨_, hlvB, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have d := S0_dist he A
    have gb : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0x0000000000000038#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h96 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 96)).toNat = 96 := by bv_omega
        rw [h96]; exact (bound he).2
      · rw [pcT, name_at 1216 _ name1216 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 96) (Bc := Bc) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom hBc
      · intro p hp hs'
        rcases hp with h | h
        · rcases rdR p h with h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
        · exact Or.inr (wrR p h)
      · intro p hp _; exact wrR p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · exact gT
  · exact (resR _ _ gRes).2
  · refine holdsU64_same (fun i hi => ?_) mo.w64
    have hpn : (addr (a.level + 64 + i)).toNat = a.level + 64 + i := by
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact gt _ (Or.inl (by unfold Ssz.Layout.Within; rw [hpn]; unfold levelSize; omega))
  · refine holdsU64_same (fun i hi => ?_) mo.w72
    have hpn : (addr (a.level + 72 + i)).toNat = a.level + 72 + i := by
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact gt _ (Or.inl (by unfold Ssz.Layout.Within; rw [hpn]; unfold levelSize; omega))
  · show u64At _ _ = _
    rw [← mo.wsz]
    apply u64At_same
    intro i hi
    have hpn : (addr (a.work + i)).toNat = a.work + i := by
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact gt _ (Or.inr (by unfold Ssz.Layout.Within; rw [hpn]; omega))
  · intro p hw hs'
    rw [gU p (fun h => hw (wrR p h)) (fun h => hs' (inner.sub p h))]
    exact mo.kept p (fun h => hw (Or.inr (Or.inl ⟨hmode, h⟩))) (fun h => hw (Or.inr (Or.inr (Or.inl h)))) hs'

end

end Ssz.ARM64.ssz_level_leaf
