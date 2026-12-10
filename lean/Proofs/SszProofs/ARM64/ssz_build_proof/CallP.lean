import SszProofs.ARM64.ssz_build_proof.CallS
import SszProofs.Reference.CallSiteBuildProof5

/-!
`ssz_build_proof`: a BL to `ssz_progressive_root` in pass 1 (3800 and the spine turn) and the
whole callee, under the tight bound `tP` (`progTight`): 208 + `tP 12` = 6624, the grant.
`AtP`: the state at the BL; `call_prog`: after the call, `Cr` with one more turn and its node,
the spine of the range `(lo, dp)`, written.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState RangeOut stArgs prArgs)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The step bound of one progressive call. -/
abbrev progB : Nat := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K 12

theorem progSteps_le {l : Nat} (hl : l ≤ 12) :
    Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K l ≤
      Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K 12 := by
  open Ssz.Proofs.Reference.CallSite.ProgressiveBounds in
  have lm : ∀ l, leafStepsP cst K l ≤ leafStepsP cst K (l + 1) := by
    intro l
    cases l with
    | zero => simp only [leafStepsP]; omega
    | succ l =>
      have := rootStepsP_mono cst K l
      simp only [leafStepsP]; omega
  have mono : Monotone (leafStepsP cst K) := monotone_nat_of_le_succ lm
  exact progBody_mono cst K (mono hl)

theorem progArgs_len (a : ProgressiveRoot.Args) : (progArgs a).length = 5 := rfl

theorem pr_args {t : State} {a : ProgressiveRoot.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.range)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work) (h4 : t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a.out) :
    ∀ i (h : i < (progArgs a).length), t.readReg64 (x i) = BitVec.ofNat 64 (progArgs a)[i] := by
  intro i hi
  simp only [progArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem pr_fit5 {a : ProgressiveRoot.Args} (f1 : a.ctx < 2 ^ 64) (f2 : a.level < 2 ^ 64) (f3 : a.range < 2 ^ 64)
    (f4 : a.work < 2 ^ 64) (f5 : a.out < 2 ^ 64) : ∀ v ∈ progArgs a, v < 2 ^ 64 := by
  intro v hv
  simp only [progArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The state at a BL to `ssz_progressive_root` in pass 1: `Cr` at `t0` before the turn, the
turn counted (X27 = `used + 1`), the arguments, the range `(lo, dp)` at SP + 128. -/
structure AtP (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (lo dp : Nat) (t0 u : State) : Prop where
  cr : Cr e m a 1 lv w i s used acc t0
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u
  rg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u.readReg64 (.gpr j) = t0.readReg64 (.gpr j)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1)
  x0 : u.readReg64 (.gpr 0#5) = cA e.state
  x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 lv
  x2 : u.readReg64 (.gpr 2#5) = S0 e.state + BitVec.ofNat 64 128
  x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 w
  x4 : u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used)
  mem : ∀ p, Prot e m a 1 lv w used p → u.mem.read8 p = t0.mem.read8 p
  loW : u.mem.read64 (S0 e.state + BitVec.ofNat 64 128) = BitVec.ofNat 64 lo
  dpW : u.mem.read64 (S0 e.state + BitVec.ofNat 64 136) = BitVec.ofNat 64 dp
  lof : lo < 2 ^ 64
  hd : (refL m a i s).depth = Ssz.Layout.depthSpine
  hst : Ssz.Contract.L0.SpineStart lo dp
  ult : used < dN m a

/-- A BL to `ssz_progressive_root` in pass 1 and the whole callee. -/
theorem call_prog (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) {j : Nat} {off : BitVec 64} (hj : HPlain j) (code : instrAt j = some (.bl off))
    (tgt : BitVec.ofNat 64 j + off = BitVec.ofNat 64 1920)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lo dp : Nat} {t0 u : State}
    (h : AtP e m a lv w i s used acc lo dp t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 j) :
    ∃ g, Piece e m a (1 + progB) u g ∧ Cr e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) lo dp]) g ∧
      g.pc = e.base + BitVec.ofNat 64 (j + 4) ∧
      ∀ k, k + 8 ≤ 208 → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big_size he big
  have bf := br_fit he
  have hsp := e.state.sp.isLt
  have S0N := S0_toNat r.1
  have c0 := h.cr
  have hhd := c0.head rfl
  obtain ⟨_, _, hbig⟩ := hhd
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  have ud := h.ult
  -- the call memory
  have keepU : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => u.mem.read8 p) := fun p hp => by
    show u.mem.read8 p = mC e p
    rw [h.mem p (Or.inl (Or.inl hp))]; exact c0.keep p hp
  obtain ⟨hs, hz⟩ := setup_at he A big keepU
  have stU : LevelState m (fun p => u.mem.read8 p) a lv w i s := state_same c0.st
    (sameBytes_of_agree (fun p hp => h.mem p (Or.inr (Or.inl hp))) (by omega))
    (sameBytes_of_agree (fun p hp => h.mem p (Or.inr (Or.inr hp))) (by omega))
  have wf := Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ stU.level.2
  have rN : rgN e = e.state.sp.toNat - 208 + 128 := S0_add A (by omega)
  have ofR : BitVec.ofNat 64 (rgN e) = S0 e.state + BitVec.ofNat 64 128 := by
    unfold rgN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ofR8 : BitVec.ofNat 64 (rgN e + 8) = S0 e.state + BitVec.ofNat 64 136 := by
    rw [← ofNat_add64, ofR, BitVec.add_assoc]; rfl
  have hdU : (levelAt (fun p => u.mem.read8 p) lv).depth = Ssz.Layout.depthSpine := by
    rw [wf.2.2.2.2.1]; exact h.hd
  have dpl : dp < 2 ^ 64 := by
    obtain ⟨k, hk, hk2, _⟩ := h.hst
    omega
  have hn' : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 = 32 * (dN m a - used) := by
    omega
  have e3 : 32 * (dN m a - used) ≤ 32 * dN m a := Nat.mul_le_mul_left _ (by omega)
  have ss := scr_stack he A
  have bs := br_stack he A
  have ro : RangeOut m (fun p => u.mem.read8 p) a lv (rgN e) (brNode m a used) lo dp := {
    r8 := by rw [rN]; omega
    rFits := by unfold Fits; rw [rN]; omega
    rScratch := by unfold Ssz.Layout.Apart; rw [rN]; omega
    rBranch := by unfold Ssz.Layout.Apart; rw [rN]; omega
    loH := ⟨h.lof, by rw [u64At_read64 _ u.mem (fun _ => rfl), ofR, h.loW, toNat_ofNat_lt h.lof]⟩
    dpH := ⟨dpl, by rw [u64At_read64 _ u.mem (fun _ => rfl), ofR8, h.dpW, toNat_ofNat_lt dpl]⟩
    dpLe := BuildProofCall.spineRange_dpLe hdU h.hst
    rangeStart := BuildProofCall.spineRange_start hdU h.hst
    o8 := by have := bf.2.2; omega
    oLo := by omega
    oHi := by omega }
  have zal : ctxZero (fun p => u.mem.read8 p) (BuildProofCall.ctxOf a) % 8 = 0 := by rw [hz]; omega
  obtain ⟨entC, resC, rdC, wrC⟩ := BuildProofCall.progressiveRoot_call he hs big stU ro zal hdU h.hst
  -- the callee's environment
  have usp : u.sp = S0 e.state := h.ctx.sp
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 208 := by rw [usp, S0_eq]
  have pcT : u.pc + off = e.base + BitVec.ofNat 64 1920 := by rw [pc, BitVec.add_assoc, tgt]
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans h.ctx.keep
  have zeroW : ∀ p, Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (BuildProofCall.ctxOf a)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp
    rw [hz] at hp
    unfold Ssz.Layout.Within at hp ⊢
    have tb : textBytes = 11728 := rfl
    omega
  have x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (prArgs a lv w (rgN e) (brNode m a used) i s).ctx := by
    rw [h.x0, cA, reg3 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prArgs a lv w (rgN e) (brNode m a used) i s).range := by
    rw [h.x2, ← ofR]; rfl
  have hlv : progLv (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) =
      levelsOf (descriptorAt m a.type) i :=
    levelsOf_agree he.1.1 (hs.agree.mono fun p hp => Or.inl hp) _
  have hl12 : levelsOf (descriptorAt m a.type) i ≤ 12 := stU.lev
  generalize hBc' : tP (progLv (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s)) = Bc
  have hBc : 208 + Bc ≤ 6624 := by rw [← hBc', hlv]; unfold tP; omega
  have admS : progM.admissible (calleeEnv e.base e.sha (.bl off) u Bc)
      (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) := by
    refine callee_admI (k := 208) (L := fun p => Ssz.Layout.Within (rgN e) 16 p) A keepT h.ctx.linked h.ctx.running
      (by omega) spu (by rw [progSpec_stack]; exact hBc') hBc (by rw [usp]; exact S0_aligned al r.1) pcT
      (pr_args x0 h.x1 x2 h.x3 h.x4) (by rw [progArgs_len]; omega)
      (pr_fit5 (by show a.scratch + 96 < 2 ^ 64; omega) (by show lv < 2 ^ 64; omega)
        (by show rgN e < 2 ^ 64; omega) (by show w < 2 ^ 64; omega) (by show brNode m a used < 2 ^ 64; omega))
      (fun p hp => by unfold Ssz.Layout.Within at hp; omega) ?_ ?_
    · intro p hp
      rw [progSpec_readable] at hp
      rcases rdC p hp with q | q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr (Or.inl q))
      · exact Or.inr (Or.inr (Or.inr (zeroW p q)))
    · intro p hp; rw [progSpec_writable] at hp; exact wrC p hp
  have callee := progTight _ _ _ entC admS
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) u Bc) p →
      e.state.sp.toNat - 6624 ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, usp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl off) u Bc) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch⟩ := hstep_lcall (ret := ret e) h.ctx pc hj code
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admS callee
    (fun p hp => by
      rcases hp with q | q
      · rw [progSpec_writable] at q; exact Or.inl (wrC p q)
      · exact Or.inr (Or.inl (cstack p q)))
  have AC : Admissible 1920 (progArgs (prArgs a lv w (rgN e) (brNode m a used) i s)) Bc
      (ProgressiveRoot.readable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s))
      (ProgressiveRoot.writable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s))
      (calleeEnv e.base e.sha (.bl off) u Bc) (fun p => u.mem.read8 p) := by
    have q : Admissible 1920 (progArgs (prArgs a lv w (rgN e) (brNode m a used) i s))
        (progSpec.stackBound .arm64 (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s))
        (progSpec.readable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s))
        (progSpec.writable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s))
        (calleeEnv e.base e.sha (.bl off) u Bc) (fun p => u.mem.read8 p) := admS
    rw [progSpec_stack, progSpec_readable, progSpec_writable, hBc'] at q
    exact q
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl off) u Bc) evs ≤ Bc := by
    have q := G.stack; rw [progSpec_stack, hBc'] at q; exact q
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl off) u Bc) evs, c ∈ names := by
    have q := G.calls; rw [progSpec_callees] at q; exact q
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl off) u Bc) false evs,
      ProgressiveRoot.readable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) p ∨
        ProgressiveRoot.writable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) p := by
    have q := G.reads; rw [progSpec_readable, progSpec_writable] at q; exact q
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl off) u Bc) true evs,
      ProgressiveRoot.writable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) p := by
    have q := G.writes; rw [progSpec_writable] at q; exact q
  have gRes : ProgressiveRoot.result (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s)
      (project (calleeEnv e.base e.sha (.bl off) u Bc) g evs).status (fun p => g.mem.read8 p) := by
    have q := G.result; rw [progSpec_result] at q; exact q
  have gT : evs.length ≤ progB := by
    have q := G.steps; unfold stProg at q; rw [hlv] at q
    exact Nat.le_trans q (progSteps_le hl12)
  have gU : ∀ p, ¬ProgressiveRoot.writable (fun p => u.mem.read8 p) (prArgs a lv w (rgN e) (brNode m a used) i s) p →
      ¬stack (calleeEnv e.base e.sha (.bl off) u Bc) p → g.mem.read8 p = u.mem.read8 p := by
    have q := unch; rw [progSpec_writable] at q; exact q
  clear G unch
  obtain ⟨_, hroot, hwalk, hws⟩ := resC _ _ gRes
  -- the good events
  have good : GoodB e m a (mkEvent e.sha (.bl off) u :: evs) := by
    have gb : GoodB e m a [mkEvent e.sha (.bl off) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h208 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 208)).toNat = 208 := by bv_omega
        rw [h208]; omega
      · rw [pcT, name_at 1920 _ name1920 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : GoodB e m a evs := by
      refine Good.of_calleeI (k := 208) (Bc := Bc) inner gR gW gC gS ?_ ?_ names_bp r.1 (by rw [callee_sp, spu])
        hroom hBc
      · intro p hp hns hni
        rcases hp with q | q
        · rcases rdC p q with q' | q' | q' | q'
          · exact Or.inl q'
          · exact Or.inr q'
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at q'; omega
          · exact absurd (Or.inl (zeroW p q')) hni
        · exact Or.inr (wrC p q)
      · intro p hp _; exact wrC p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  -- the new in-level state
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → MerkleRec.Kept j := fun j h1 h2 => Or.inr ⟨h1, h2⟩
  have hsP : ∀ p, Prot0 e m a 1 used p → g.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    have q := prot0_sub he A big (c0.head rfl) ud l1 l2 (show w + workSize (fun p => u.mem.read8 p) w = _ from stU.wEnd) hp
    have hns : ¬stack (calleeEnv e.base e.sha (.bl off) u Bc) p := by
      intro hst
      have := cstack p hst
      rcases hp with hp | hp | hp | ⟨_, hp⟩
      · exact setKeep_ns he A big hp (by rw [stack_iff A]; omega)
      · have := (within_S0 A (c := 152) (n := 8) (by omega) p).mp hp; omega
      · exact notStack (p := p) A (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))) (by rw [stack_iff A]; omega)
      · exact notStack (p := p) A (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))) (by rw [stack_iff A]; omega)
    rw [gU p (fun hw => q (by
      rcases hw with hw | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (Or.inl hw))
      · right; right; right
        have hw' : Ssz.Layout.Within (ctxSha (fun p => u.mem.read8 p) (BuildProofCall.ctxOf a) + 24) 64 p := hw
        rw [hs.sha] at hw'
        unfold Ssz.Layout.Within at hw' ⊢; unfold scrSha at hw'; omega)) hns]
    exact h.mem p (Or.inl hp)
  have stG : LevelState m (fun p => g.mem.read8 p) a lv w i s :=
    ⟨stU.lvLo, stU.wEq, stU.w8, by rw [hws]; exact stU.wEnd, by rw [hws]; exact stU.need, ⟨stU.level.1, hwalk⟩,
      stU.sub, stU.lev⟩
  have rgG : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → g.readReg64 (.gpr j) = t0.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [gregs j (kp j h1 (by omega)), h.rg j h1 h2 h3]
  have frameK : ∀ k, k + 8 ≤ 208 →
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
    intro k hk
    refine read64_congr fun j hj => gU _ (fun hw => ?_) (fun hst => ?_)
    · exact notStack A (Or.inr (wrC _ hw)) (frame_within A hk (within_offset _ j 8 hj (by omega)))
    · have q1 := cstack _ hst
      have q2 := (within_S0 A hk _).mp (within_offset _ j 8 hj (by omega))
      omega
  refine ⟨g, ⟨_, sg, good, by simp only [List.length_cons]; omega⟩, Cr.build he c0 cg
    (fun j h1 h2 _ => rgG j h1 (by omega) (fun q => by subst q; simp at h2))
    (by rw [rgG 20#5 (by decide) (by decide) (by decide), c0.x20])
    (by rw [gregs 27#5 (kp _ (by decide) (by decide)), h.x27])
    (by rw [rgG 28#5 (by decide) (by decide) (by decide), c0.x28]) hsP stG (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => written_snoc he rfl hbig (c0.len rfl) c0.usedLe (c0.nodes rfl) hsP _ hroot), by rw [gpc], frameK⟩

end

end Ssz.ARM64.ssz_build_proof
