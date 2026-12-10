import SszProofs.ARM64.ssz_progressive_root.SubCall
import SszProofs.ARM64.MerkleRecPubCall

/-!
`sub_call`: the BL to `ssz_subtree_root` at 2064 and the whole callee (see `SubCall`).
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem fitK (he : ProgressiveRoot.entry m a) (A : Adm e m a) {c k : Nat} (hc : c + k ≤ 144) (hk : 0 < k) :
    (S0 e.state + BitVec.ofNat 64 c).toNat + k ≤ 2 ^ 64 := by
  have hsp := e.state.sp.isLt
  rw [frame_toNat (room he A).1 (c := c) (by omega)]
  omega

theorem tw (he : ProgressiveRoot.entry m a) (A : Adm e m a) {p : BitVec 64} (h : Ssz.Layout.Within (tN e.state) 32 p) :
    Ssz.ARM64.Within (S0 e.state + 96#64) 48 p :=
  local_within' (c := 112) (k := 32) (by omega) (by omega)
    (lw_bv (fitK he A (c := 112) (k := 32) (by omega) (by omega)) h)

theorem sub_call (he : ProgressiveRoot.entry m a) (A : Adm e m a) (ih : IHSub m a) {s1 t : State} {ret : BitVec 64}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (c : Ctx e.base e.sha s1 FL (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 2064) {lo' d' : Nat} (hsp : SpineStart lo' d') (hlo : lo' < cnt m a)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level)
    (h2 : t.readReg64 (.gpr 2#5) = S0 e.state + 96#64) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work)
    (h4 : t.readReg64 (.gpr 4#5) = S0 e.state + 112#64)
    (hr0 : t.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 lo')
    (hr1 : t.mem.read64 (S0 e.state + 104#64) = BitVec.ofNat 64 d')
    (I : Inv e m a t) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl 0xfffffffffffffd80#64) t :: evs) ∧
      SubOut e m a s1 t g lo' d' evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have ft := fit A
  have hsp' := e.state.sp.isLt
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := Ctx.trans c1 c fl18
  have kept := kept_of_ctx he A c0
  have hc := cnt_lt m a
  have hd64 : d' ≤ 64 := by obtain ⟨k, hk, hd, _⟩ := hsp; omega
  have hrN := rN_toNat he A
  have htN := tN_toNat he A
  have w8 := work_w8 he
  have hW := (Ssz.Proofs.Reference.CallSite.Bounds.prog_shaWork he).2
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  have hdp := desc_pos he
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, _, _, h16, h17, h18, _, _, _, h22, _, _, _, _, _, _⟩ := id he
  have r8 : rN e.state % 8 = 0 := by rw [hrN]; omega
  have t8 : tN e.state % 8 = 0 := by rw [htN]; omega
  have hr8 : BitVec.ofNat 64 (rN e.state + 8) = S0 e.state + 104#64 := by
    show BitVec.ofNat 64 ((S0 e.state + 96#64).toNat + 8) = _
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have hs : SubSetup m (fun p => t.mem.read8 p) a (rN e.state) (tN e.state) lo' d' :=
    { agree := fun p hp => kept p hp.1 hp.2
      walk := I.walk
      work := wsz_bytes I
      spine := hsp
      r8 := r8
      rFits := by unfold Ssz.Layout.Fits; omega
      rLo := holds_of_read (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hr0) (by omega)
      rDepth := holds_of_read (by rw [hr8]; exact hr1) (by omega)
      tRoot := ⟨t8, by unfold Ssz.Layout.Fits; omega⟩
      wt := apart_loc' he A (c := 112) (k := 32) (by omega) (by omega) (by omega) (by omega) (ns_work A)
      lt := apart_loc he A (c := 112) (k := 32) (by omega) (by omega) (by unfold levelSize; omega) hF (ns_level A)
      wr := apart_loc' he A (c := 96) (k := 16) (by omega) (by omega) (by omega) (by omega) (ns_work A)
      tr := by unfold Ssz.Layout.Apart; right; omega
      tShared := ⟨apart_loc he A (c := 112) (k := 32) (by omega) (by omega) hdp (desc_fits he) (ns_desc A),
        apart_loc he A (c := 112) (k := 32) (by omega) (by omega) (by omega) (ctx_fits he) (ns_ctx A),
        apart_loc he A (c := 112) (k := 32) (by omega) (by omega) (by omega) (sha_fits he) (ns_sha A),
        apart_loc he A (c := 112) (k := 32) (by omega) (by omega) (by omega) (zero_fits he) (ns_zero A)⟩
      tValue := fun p hp hw => ns_value A p hp (frame_within he A (c := 112) (k := 32) (by omega)
        (by have := lw_bv (S := S0 e.state + 112#64) (fitK he A (c := 112) (k := 32) (by omega) (by omega)) hw; exact this)) }
  obtain ⟨entL, resL, rdL, wrL⟩ := subtreeRoot_call he hs
  have hag := (pkept_agree he (fun p hr hw => hs.agree p ⟨hr, hw⟩)).1
  have hdesc : AgreeOn (descriptorBytes m a.desc) m (fun p => t.mem.read8 p) := hag.desc
  have shaE : shaInput (fun p => t.mem.read8 p) a.ctx = shaInput m a.ctx := shaInput_agree hag
  have hws : workSize (fun p => t.mem.read8 p) a.work = workSize m a.work := I.wsz
  generalize hmt : (fun p => t.mem.read8 p) = mt at hs entL resL rdL wrL hag hdesc shaE hws
  have hv := he.1.1
  have hlv : subLv mt (stArgs a (rN e.state) (tN e.state)) = progLv m a := levelsOf_agree hv hdesc a.node
  have hS := descSame_of_agree hv hdesc
  have hmeas : measure4 (SubtreeRoot.D mt (stArgs a (rN e.state) (tN e.state)))
      (stArgs a (rN e.state) (tN e.state)).node .subtree <
      measure4 (ProgressiveRoot.D m a) a.node .progressive := by
    show measure4 (descriptorAt mt a.desc) a.node .subtree < measure4 (descriptorAt m a.desc) a.node .progressive
    rw [measure4_congr .subtree (workNeed_same (D := descriptorAt m a.desc) (D' := descriptorAt mt a.desc) hS a.node)]
    exact measure4_prog_sub _ _
  have hBc : 144 + tS (subLv mt (stArgs a (rN e.state) (tN e.state))) ≤ Bnd m a := by
    rw [hlv]; exact hb.1
  have tsp : t.sp = S0 e.state := c0.sp
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [tsp, S0_eq]
  have pcT : t.pc + 0xfffffffffffffd80#64 = e.base + BitVec.ofNat 64 1424 := by rw [pc]; bv_omega
  have keepT : Keep e.state.mem t.mem := (enter_keep _).trans c0.keep
  have x2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (stArgs a (rN e.state) (tN e.state)).range := by
    rw [h2]; show _ = BitVec.ofNat 64 (S0 e.state + 96#64).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have x4 : t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (stArgs a (rN e.state) (tN e.state)).out := by
    rw [h4]; show _ = BitVec.ofNat 64 (S0 e.state + 112#64).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have admL : subM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t
      (tS (subLv mt (stArgs a (rN e.state) (tN e.state))))) mt (stArgs a (rN e.state) (tN e.state)) := by
    rw [← hmt]
    refine callee_adm_l (k := 144) (L := fun p => Ssz.Layout.Within (rN e.state) 48 p) A keepT c.linked c.running
      (by omega) spu (subSpec_stack _ _ _) (by rw [hmt]; exact hBc)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (sb_args h0 h1 x2 h3 x4) (sb_len _)
      (sb_fit ft.1 ft.2.1 (by show rN e.state < 2 ^ 64; omega) ft.2.2.2.1 (by show tN e.state < 2 ^ 64; omega)) ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      rw [hrN] at hp
      omega
    · intro p hp
      rw [hmt] at hp
      rcases rdL p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by unfold Ssz.Layout.Within at h ⊢; omega))
    · intro p hp
      rw [hmt] at hp
      rcases wrL p hp with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold Ssz.Layout.Within at h ⊢; rw [htN] at h; rw [hrN]; omega)
  have callee := ih _ _ _ entL hmeas admL
  generalize hBc' : tS (subLv mt (stArgs a (rN e.state) (tN e.state))) = Bc at admL callee hBc
  have AL : Admissible 1424 (subArgs (stArgs a (rN e.state) (tN e.state))) Bc
      (SubtreeRoot.readable mt (stArgs a (rN e.state) (tN e.state)))
      (SubtreeRoot.writable mt (stArgs a (rN e.state) (tN e.state)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) mt := by
    have h : Admissible 1424 (subArgs (stArgs a (rN e.state) (tN e.state)))
        (subSpec.stackBound .arm64 mt (stArgs a (rN e.state) (tN e.state)))
        (subSpec.readable mt (stArgs a (rN e.state) (tN e.state)))
        (subSpec.writable mt (stArgs a (rN e.state) (tN e.state)))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) mt := admL
    rw [subSpec_stack, subSpec_readable, subSpec_writable, hBc'] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, dwk⟩ := step_lcall_x (ret := ret) c pc (by decide) i2064 fl_kept admL
    callee (fun p hp => by
      rcases hp with h | h
      · rcases wrL p h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (tw he A h'))
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AL.stackRoom
  rw [callee_sp] at hroom
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) false evs,
      SubtreeRoot.readable mt (stArgs a (rN e.state) (tN e.state)) p ∨
        SubtreeRoot.writable mt (stArgs a (rN e.state) (tN e.state)) p := by
    have h := G.reads; rw [subSpec_readable, subSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) true evs,
      SubtreeRoot.writable mt (stArgs a (rN e.state) (tN e.state)) p := by
    have h := G.writes; rw [subSpec_writable] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) evs, c ∈ names := by
    have h := G.calls; rw [subSpec_callees] at h; exact h
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) evs ≤ Bc := by
    have h := G.stack; rw [subSpec_stack, hBc'] at h; exact h
  have gT : evs.length ≤ stSub mt (stArgs a (rN e.state) (tN e.state)) := G.steps
  have gRes : SubtreeRoot.result mt (stArgs a (rN e.state) (tN e.state)) (project
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) g evs).status (fun p => g.mem.read8 p) := by
    have h := G.result; rw [subSpec_result] at h; exact h
  have gU : ∀ p, ¬SubtreeRoot.writable mt (stArgs a (rN e.state) (tN e.state)) p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) p → g.mem.read8 p = t.mem.read8 p := by
    have h := unch; rw [subSpec_writable] at h; exact h
  clear G unch
  have resG := resL _ _ gRes
  have nsW : ∀ p, ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t Bc) p :=
    fun p hp hs' => notStack A hp (inner.sub p hs')
  refine ⟨g, evs, sg, ⟨cg, by rw [gpc], fun j hj => gregs j hj, ?_, ?_, resG.2.1, ⟨resG.2.2.1, resG.2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have d := S0_dist he A
    have gb : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0xfffffffffffffd80#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 1424 _ name1424 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := Bc) inner gR gW gC gS ?_ ?_
        (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom hBc
      · intro p hp hs'
        rcases hp with h | h
        · rcases rdL p h with h' | h'
          · exact Or.inl h'
          · exact absurd (frame_within he A (c := 96) (k := 16) (by omega) (by
              have := lw_bv (S := S0 e.state + 96#64) (fitK he A (c := 96) (k := 16) (by omega) (by omega)) (by
                unfold Ssz.Layout.Within at h' ⊢; exact h')
              exact this)) hs'
        · rcases wrL p h with h' | h'
          · exact Or.inr h'
          · exact absurd (frame_within he A (c := 112) (k := 32) (by omega) (by
              have := lw_bv (S := S0 e.state + 112#64) (fitK he A (c := 112) (k := 32) (by omega) (by omega)) (by
                unfold Ssz.Layout.Within at h' ⊢; exact h')
              exact this)) hs'
      · intro p hp hs'
        rcases wrL p hp with h' | h'
        · exact h'
        · exact absurd (frame_within he A (c := 112) (k := 32) (by omega) (by
            have := lw_bv (S := S0 e.state + 112#64) (fitK he A (c := 112) (k := 32) (by omega) (by omega)) (by
              unfold Ssz.Layout.Within at h' ⊢; exact h')
            exact this)) hs'
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · have h : evs.length ≤ subStepsP cst K (subLv mt (stArgs a (rN e.state) (tN e.state))) := gT
    rw [hlv] at h; exact h
  · intro p hp
    refine gU p ?_ (fun hs' => nsW p (Or.inr (Or.inl hp)) hs')
    intro hw
    unfold Ssz.Layout.Apart at h11 h13
    rcases hw with hw | hw | hw | hw
    · exact ns_out A p hp (frame_within he A (c := 112) (k := 32) (by omega) (by
        have := lw_bv (S := S0 e.state + 112#64) (fitK he A (c := 112) (k := 32) (by omega) (by omega)) (by
          unfold Ssz.Layout.Within at hw ⊢; exact hw)
        exact this))
    · have hw' : Ssz.Layout.Within a.work (workSize mt a.work) p := hw
      rw [hws] at hw'
      unfold Ssz.Layout.Within at hw' hp
      omega
    · have hw' : Ssz.Layout.Within (a.level + 64) 16 p := hw
      unfold Ssz.Layout.Within at hw' hp
      unfold levelSize at h13
      omega
    · have hw' : shaInput mt a.ctx p := hw
      rw [shaE] at hw'
      have a2 := h17.2.2.1
      unfold Ssz.Layout.Apart at a2
      unfold shaInput Ssz.Layout.Within at hw'
      unfold Ssz.Layout.Within at hp
      omega

  · rw [hmt]; exact entL
  · rw [hmt, hBc']; exact admL
  · rw [hmt, hBc']; exact dwk
  · rw [hmt]; exact hmeas
  · rw [hmt]; exact hlv
end

end Ssz.ARM64.ssz_progressive_root
