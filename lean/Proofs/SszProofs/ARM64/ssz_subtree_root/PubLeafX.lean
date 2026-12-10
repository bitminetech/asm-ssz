import SszProofs.ARM64.ssz_level_leaf.Measure
import SszProofs.ARM64.ssz_subtree_root.PubBase

/-!
`leaf_call_x`: `leaf_call` that also gives the callee's contract entry, admissible
entry, walk and result, and the first 64 bytes of `level` kept, for the two-run proof.
A copy of `leaf_call` with more conclusions.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
  Ssz.Proofs.Reference.CallSite.Measure
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem leaf_call_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (ih : IHLeaf m a) {s1 t : State} {ret : BitVec 64}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (c : Ctx e.base e.sha s1 FL (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 1628) {k : Nat} (hk : k < mm m a)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level)
    (h2 : t.readReg64 (.gpr 2#5) = S0 e.state + 96#64) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (lw m a))
    (h4 : t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (hN m a))
    (hx : t.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 (lo m a + k))
    {Fr : Frontier} (I : Inv e m a t Fr) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl 0xfffffffffffffd74#64) t :: evs) ∧
      LeafOut e m a s1 t g k Fr evs ∧
      LevelLeaf.entry (fun p => t.mem.read8 p) (SubtreeCall.leafArgs m a (xI e.state)) ∧
      leafM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t
        (tL (leafLv (fun p => t.mem.read8 p) (SubtreeCall.leafArgs m a (xI e.state)))))
        (fun p => t.mem.read8 p) (SubtreeCall.leafArgs m a (xI e.state)) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t
        (tL (leafLv (fun p => t.mem.read8 p) (SubtreeCall.leafArgs m a (xI e.state))))).state g evs ∧
      (∃ st, LevelLeaf.result (fun p => t.mem.read8 p) (SubtreeCall.leafArgs m a (xI e.state)) st
        (fun p => g.mem.read8 p)) ∧
      (∀ i, i < 64 → g.mem.read8 (addr (a.level + i)) = t.mem.read8 (addr (a.level + i))) := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have ft := fit A
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := Ctx.trans c1 c fl18
  have xN := xI_toNat he A
  have hlk : lo m a + k < cnt m a := Ssz.Proofs.Reference.MerkleWalkBounds.subtree_index_lt _ _ _ _ hk
  have cntL := cnt_lt m a
  have xS : ∀ p, Ssz.Layout.Within (xI e.state) 8 p → stack e p := fun p hp => by
    rw [stack_iff A]; unfold Ssz.Layout.Within at hp; omega
  have hs : LeafSetup m (fun p => t.mem.read8 p) a (xI e.state) k :=
    { keep := kept_of_ctx he A c0
      walk := I.walk
      x8 := by rw [xN]; have := A.spAligned; omega
      xFits := by unfold Fits; omega
      xWork := by
        have h8 : 8 ≤ sz m a := by rw [hlw, hhN] at hlws; omega
        refine apart_of_disjoint (by omega) (by omega) (by omega) (by omega) fun p hp1 hp2 => ?_
        exact notStack A (Or.inr (Or.inr (Or.inl hp2))) (xS p hp1)
      idx := by
        refine holds_of_read ?_ (show lo m a + k < 2 ^ 64 by omega)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hx
      hk := hk
      lwSize := I.lwz }
  obtain ⟨entL, resL, rdL, wrL⟩ := levelLeaf_call he hs
  have hag := (kept_agree he hs.keep).1
  have hdesc : AgreeOn (descriptorBytes m a.desc) m (fun p => t.mem.read8 p) := hag.desc
  have shaE := shaInput_agree hag
  generalize hmt : (fun p => t.mem.read8 p) = mt at hs entL resL rdL wrL hag hdesc shaE
  have hv := he.1.1
  have hlv : leafLv mt (SubtreeCall.leafArgs m a (xI e.state)) = subLv m a := levelsOf_agree hv hdesc a.node
  have hmeas : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D mt (SubtreeCall.leafArgs m a (xI e.state)))
      (SubtreeCall.leafArgs m a (xI e.state)).node .leaf < Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (SubtreeRoot.D m a) a.node .subtree := by
    show Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt mt a.desc) a.node .leaf < Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc) a.node .subtree
    rw [Ssz.ARM64.ssz_level_leaf.measure4_agree hv hdesc]
    exact Ssz.Proofs.Reference.CallSite.MeasureP.measure4_sub_leaf _ _
  have hBc : 128 + tL (leafLv mt (SubtreeCall.leafArgs m a (xI e.state))) ≤ Bnd m a := by
    rw [hlv]; exact hb.1
  have tsp : t.sp = S0 e.state := c0.sp
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 128 := by rw [tsp, S0_eq]
  have pcT : t.pc + 0xfffffffffffffd74#64 = e.base + BitVec.ofNat 64 976 := by rw [pc]; bv_omega
  have keepT : Keep e.state.mem t.mem := (enter_keep _).trans c0.keep
  have x2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (SubtreeCall.leafArgs m a (xI e.state)).index := by
    rw [h2]; show _ = BitVec.ofNat 64 (S0 e.state + 96#64).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have admL : leafM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t
      (tL (leafLv mt (SubtreeCall.leafArgs m a (xI e.state))))) mt (SubtreeCall.leafArgs m a (xI e.state)) := by
    rw [← hmt]
    refine callee_adm (k := 128) (L := fun p => Ssz.Layout.Within (xI e.state) 8 p) A keepT c.linked c.running
      (by omega) spu (leafSpec_stack _ _ _) (by rw [hmt]; exact hBc)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (ll_args h0 h1 x2 h3 h4) (ll_len _)
      (ll_fit ft.1 ft.2.1 (by show xI e.state < 2 ^ 64; omega) (by show lw m a < 2 ^ 64; omega)
        (by show hN m a < 2 ^ 64; omega)) ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      omega
    · intro p hp
      rw [hmt] at hp
      rcases rdL p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · intro p hp; rw [hmt] at hp; exact wrL p hp
  have callee := ih _ _ _ entL hmeas admL
  generalize hBc' : tL (leafLv mt (SubtreeCall.leafArgs m a (xI e.state))) = Bc at admL callee hBc
  have AL : Admissible 976 (MerkleRec.leafArgs (SubtreeCall.leafArgs m a (xI e.state))) Bc
      (LevelLeaf.readable mt (SubtreeCall.leafArgs m a (xI e.state)))
      (LevelLeaf.writable mt (SubtreeCall.leafArgs m a (xI e.state)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) mt := by
    have h : Admissible 976 (MerkleRec.leafArgs (SubtreeCall.leafArgs m a (xI e.state)))
        (leafSpec.stackBound .arm64 mt (SubtreeCall.leafArgs m a (xI e.state)))
        (leafSpec.readable mt (SubtreeCall.leafArgs m a (xI e.state)))
        (leafSpec.writable mt (SubtreeCall.leafArgs m a (xI e.state)))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) mt := admL
    rw [leafSpec_stack, leafSpec_readable, leafSpec_writable, hBc'] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, cwalk⟩ := step_lcall_x (ret := ret) c pc (by decide) i1628 fl_kept admL
    callee (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrL p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AL.stackRoom
  rw [callee_sp] at hroom
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) false evs,
      LevelLeaf.readable mt (SubtreeCall.leafArgs m a (xI e.state)) p ∨
        LevelLeaf.writable mt (SubtreeCall.leafArgs m a (xI e.state)) p := by
    have h := G.reads; rw [leafSpec_readable, leafSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) true evs,
      LevelLeaf.writable mt (SubtreeCall.leafArgs m a (xI e.state)) p := by
    have h := G.writes; rw [leafSpec_writable] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) evs, c ∈ names := by
    have h := G.calls; rw [leafSpec_callees] at h; exact h
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) evs ≤ Bc := by
    have h := G.stack; rw [leafSpec_stack, hBc'] at h; exact h
  have gT : evs.length ≤ stLeaf mt (SubtreeCall.leafArgs m a (xI e.state)) := G.steps
  have gRes : LevelLeaf.result mt (SubtreeCall.leafArgs m a (xI e.state)) (project
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) g evs).status (fun p => g.mem.read8 p) := by
    have h := G.result; rw [leafSpec_result] at h; exact h
  have gU : ∀ p, ¬LevelLeaf.writable mt (SubtreeCall.leafArgs m a (xI e.state)) p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) p → g.mem.read8 p = t.mem.read8 p := by
    have h := unch; rw [leafSpec_writable] at h; exact h
  clear G unch
  have resG := resL _ _ gRes
  have hmd : (LevelLeaf.L mt (SubtreeCall.leafArgs m a (xI e.state))).mode = (SubtreeRoot.L m a).mode := by
    have w1 := I.walk
    rw [hmt] at w1
    show (levelAt mt a.level).mode = _
    rw [(Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ w1).1,
      (Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ he.2.1.2).1]
  have hws : (LevelLeaf.L mt (SubtreeCall.leafArgs m a (xI e.state))).mode ≠ modePacked →
      workSize mt (lw m a) = lws m a := fun h => by
    have h' := (I.lwz (by rw [← hmd]; exact h)).2
    rw [hmt] at h'; exact h'
  have hF := level_fit he
  have nsW : ∀ p, SubtreeRoot.readable m a p ∨ SubtreeRoot.writable m a p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) p :=
    fun p hp hs' => notStack A hp (inner.sub p hs')
  have nsL : ∀ p, Within (S0 e.state + 96#64) 32 p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd74#64) t Bc) p := by
    intro p hp hs'
    have h1 := (cstack p hs').2
    have := frame_toNat r.1 (c := 96) (by omega)
    unfold Within at hp
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, BitVec.toNat_sub, this] at hp
    rw [S0N] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at hp
    omega
  have wLoc : ∀ p, Within (S0 e.state + 96#64) 32 p → ¬LevelLeaf.writable mt (SubtreeCall.leafArgs m a (xI e.state)) p :=
    fun p hp hw => notStack A (Or.inr (wrL p hw)) (local_stack he A hp)
  have lv64 : ∀ i, i < 64 → g.mem.read8 (addr (a.level + i)) = t.mem.read8 (addr (a.level + i)) := by
    intro i hi
    have hb : Ssz.Layout.Within a.level 64 (addr (a.level + i)) := byte_addr hi (by omega)
    exact gU _ (notLeafW he hag hws (Or.inl hb)) (nsW _ (Or.inl (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hb ⊢; unfold levelSize; omega)))))
  refine ⟨g, evs, sg, ⟨cg, by rw [gpc], fun j hj => gregs j hj, ?_, ?_, resG.2.1, ?_, ?_⟩,
    (by first | exact entL | (rw [← hmt]; exact entL) | (rw [hmt]; exact entL)),
    (by first | exact admL | (rw [hBc']; exact admL) | (rw [← hmt, hBc']; exact admL) | (rw [hmt, hBc']; exact admL)),
    (by first | exact cwalk | (rw [hBc']; exact cwalk) | (rw [← hmt, hBc']; exact cwalk) | (rw [hmt, hBc']; exact cwalk)),
    ⟨_, by first | exact gRes | (rw [← hmt]; exact gRes) | (rw [hmt]; exact gRes)⟩, lv64⟩
  · have d := S0_dist he A
    have gb : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0xfffffffffffffd74#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h128 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 128)).toNat = 128 := by bv_omega
        rw [h128]; omega
      · rw [pcT, name_at 976 _ name976 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 128) (Bc := Bc) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom hBc
      · intro p hp hs'
        rcases hp with h | h
        · rcases rdL p h with h' | h'
          · exact Or.inl h'
          · exact absurd (xS p h') hs'
        · exact Or.inr (wrL p h)
      · intro p hp _; exact wrL p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · have h : evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst K (leafLv mt (SubtreeCall.leafArgs m a (xI e.state))) := gT
    rw [hlv] at h; exact h
  · refine inv_of_same he I (fun p hp => ?_) ?_ ?_
    · rcases hp with hp | hp
      · exact gU p (notLeafW he hag hws (Or.inr hp)) (nsW p (Or.inr (Or.inr (Or.inl (by
          unfold Ssz.Layout.Within at hp ⊢; rw [hhN] at hp; rw [hlw, hhN] at hlws; omega)))))
      · have hl := local_within (c := 112) (by omega) (by omega) hp
        exact gU p (wLoc p hl) (nsL p hl)
    · apply resG.2.2.1
      intro i hi
      have hb : Ssz.Layout.Within a.level 64 (addr (a.level + i)) := byte_addr hi (by omega)
      rw [← hmt]
      exact gU _ (notLeafW he hag hws (Or.inl hb)) (nsW _ (Or.inl (Or.inr (Or.inl (by
        unfold Ssz.Layout.Within at hb ⊢; unfold levelSize; omega)))))
    · intro hm
      refine ⟨by omega, ?_⟩
      have h := resG.2.2.2 hm
      have h' := (I.lwz hm).2
      rw [hmt] at h'
      exact h.trans h'
  · intro p hp
    exact gU p (wLoc p hp) (nsL p hp)

end

end Ssz.ARM64.ssz_subtree_root
