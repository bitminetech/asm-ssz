import SszProofs.ARM64.ssz_build_proof.MixL
import SszProofs.ARM64.ssz_active_fields_word.Equal
import SszProofs.Reference.CallSiteBuildProof5

/-!
`ssz_build_proof`: the left mixin turn of a container with mixin 2 (3680 to 3732), pass 1.
`mov x0, x19; ldr x1, [x20, 16]; mov x2, x12; bl ssz_active_fields_word` writes the active
fields word of the container into the node of the turn (`mix_left2`), then label 35 (3808).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState afArgs)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem afl_args {t : State} {a : Args} {m' : Bytes} {lv o : Nat}
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (BuildProofCall.ctxOf a))
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt m' lv).a)
    (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 o) :
    ∀ i (h : i < (ssz_active_fields_word.argList (afArgs a m' lv o)).length),
      t.readReg64 (x i) = BitVec.ofNat 64 (ssz_active_fields_word.argList (afArgs a m' lv o))[i] := by
  intro i hi
  simp only [ssz_active_fields_word.argList, afArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

theorem afl_fit {a : Args} {m' : Bytes} {lv o : Nat} (f1 : BuildProofCall.ctxOf a < 2 ^ 64) (f2 : (levelAt m' lv).a < 2 ^ 64)
    (f3 : o < 2 ^ 64) : ∀ v ∈ ssz_active_fields_word.argList (afArgs a m' lv o), v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_active_fields_word.argList, afArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3

/-- The step bound of the call of `ssz_active_fields_word`. -/
abbrev afS : Nat := 13 * 2 ^ 64 + 9

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The left mixin turn of a container with mixin 2 in pass 1. -/
theorem mix_left2 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a 1 lv w i s used acc t0 u) (hm2 : (refL m a i s).mixin = 2)
    (pc : u.pc = e.base + BitVec.ofNat 64 3680) :
    ∃ g, Piece e m a (9 + afS) u g ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s)]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3808 := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  have r := room A
  have al := A.spAligned
  have hsp0 := e.state.sp.isLt
  have S0N := S0_toNat r.1
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  have ud := h.ult
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) h.ctx pc (by decide) i3680 (by decide) (by decide)
    (by rw [hsp]; exact al0 A) (by rw [hsp]; exact (fperm A h.ctx (k := 152) (by omega)).1)
  have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 1 := by
    rw [r1.val, hsp, h.mem]; exact c0.pass
  rw [hsp] at s1
  have p1 : Piece e m a 1 u u1 := Piece.one s1 (ok_frame A (c := 152) (by omega))
  have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r1.mem
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i3684 (by rw [v13]; decide)
  have mx2 := mx1.step c2 (fun j _ => j2.regs j) j2.mem
  obtain ⟨u2a, s2a, c2a, f2a⟩ := hstep_cmpi (ret := ret e) c2 j2.pc (by decide) i3688
  have mx2a := mx2.step c2a (fun j _ => f2a.regs j) f2a.mem
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields c0.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u2b, s2b, c2b, j2b⟩ := hstep_bcond_taken (ret := ret e) (d := 3716) c2a f2a.pc (by decide) i3692 (by decide)
    (by rw [f2a.pstate, mx2.x10, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl,
      ne_iff _ _ ml (by decide), hm2]; decide)
  have mx2b := mx2a.step c2b (fun j _ => j2b.regs j) j2b.mem
  have p2b : Piece e m a 4 u u2b := (((p1.trans (Piece.one s2 (ok_pev A))).trans (Piece.one s2a (ok_pev A))).trans
    (Piece.one s2b (ok_pev A)))
  -- the arguments
  obtain ⟨u3, s3, c3, r3⟩ := hstep_mov (ret := ret e) c2b j2b.pc (by decide) i3716 (by decide) (by decide)
  have mx3 := mx2b.step c3 (fun j hj => r3.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r3.mem
  have x20 : u3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ldr (ret := ret e) c3 r3.pc (by decide) i3720 (by decide) (by decide)
    (by rw [x20, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]
        exact (perm8 A c3 (scr_hi he (N := lv + 16) (by omega) (by omega))).1)
  have v1 : u4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => t0.mem.read8 p) lv).a := by
    rw [r4.val, x20, mx3.mem, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lv_read]
    rfl
  have p4 : Piece e m a 6 u u4 := (p2b.trans (Piece.one s3 (ok_pev A))).trans (Piece.one s4 (by
    rw [x20, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]
    exact ok_rdw A (by omega) fun p hp => by
      right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega))
  have mx4 := mx3.step c4 (fun j hj => r4.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r4.mem
  obtain ⟨u5, s5, c5, r5⟩ := hstep_mov (ret := ret e) c4 r4.pc (by decide) i3724 (by decide) (by decide)
  have mx5 := mx4.step c5 (fun j hj => r5.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r5.mem
  have p5 : Piece e m a 7 u u5 := p4.trans (Piece.one s5 (ok_pev A))
  have v0 : u5.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (BuildProofCall.ctxOf a) := by
    rw [r5.other 0#5 (by decide), r4.other 0#5 (by decide), r3.val, mx2b.rg 19#5 (by decide) (by decide) (by decide), c0.x19, cA, reg3 A,
      show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]
    rfl
  have v1' : u5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => t0.mem.read8 p) lv).a := by
    rw [r5.other 1#5 (by decide), v1]
  have v2 : u5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r5.val, mx4.x12]
  -- the call
  have hmb : (fun p => u5.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [mx5.mem]
  have keepU : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => u5.mem.read8 p) := fun p hp => by
    show u5.mem.read8 p = mC e p
    rw [mx5.mem]; exact c0.keep p hp
  obtain ⟨hs, hz⟩ := setup_at he A big keepU
  have stU : LevelState m (fun p => u5.mem.read8 p) a lv w i s := by rw [hmb]; exact c0.st
  have lf := lv_fields stU
  have hm2' : (levelAt (fun p => u5.mem.read8 p) lv).mixin = 2 := by
    show u64At _ (lv + 48) = 2; rw [lf.2.2.2.1]; exact hm2
  have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hb, _⟩ : 24 + 32 * dN m a ≤ branchSize m a.branch ∧ True := by
    have := (c0.head rfl); exact ⟨this.2.2, trivial⟩
  have o8 : brNode m a used % 8 = 0 := by rw [hn]; omega
  have oLo : a.branch + 24 ≤ brNode m a used := by rw [hn]; omega
  have oHi : brNode m a used + 32 ≤ a.branch + branchSize m a.branch := by rw [hn]; omega
  obtain ⟨entA, resA, rdA, wrA⟩ := BuildProofCall.activeFieldsWord_call he hs big stU o8 oLo oHi hm2'
  have hmu : (fun p => u5.mem.read8 p) = (fun p => t0.mem.read8 p) := hmb
  have usp : u5.sp = S0 e.state := c5.sp
  have spu : u5.sp = e.state.sp - BitVec.ofNat 64 208 := by rw [usp, S0_eq]
  have pcT : u5.pc + 0xfffffffffffff9e0#64 = e.base + BitVec.ofNat 64 2160 := by rw [r5.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u5.mem :=
    (enter_keep _).trans c5.keep
  have hlvA : (levelAt (fun p => u5.mem.read8 p) lv).a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v1u : u5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => u5.mem.read8 p) lv).a := by
    rw [v1', hmu]
  have admA : ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0)
      (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) := by
    refine callee_admI (k := 208) (L := fun _ => False) A keepT c5.linked c5.running
      (by omega) spu rfl (by omega) (by rw [usp]; exact S0_aligned al r.1) pcT
      (afl_args v0 v1u v2) (by simp only [ssz_active_fields_word.argList, afArgs, List.length_cons, List.length_nil]; omega)
      (afl_fit (by show a.scratch + 96 < 2 ^ 64; omega) hlvA (by omega)) ?_ ?_ ?_
    · intro p hp; exact hp.elim
    · intro p hp
      rcases rdA p hp with q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q')
    · intro p hp; exact wrA p hp
  have callee := equal_at ssz_active_fields_word.equal entA admA
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) p →
      e.state.sp.toNat - 6624 ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, usp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch⟩ := hstep_lcall (ret := ret e) c5 r5.pc (by decide) i3728
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admA callee
    (fun p hp => by
      rcases hp with q' | q'
      · exact Or.inl (wrA p q')
      · exact Or.inr (Or.inl (cstack p q')))
  have AC : Admissible 2160 (ssz_active_fields_word.argList (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used))) 0
      (ActiveFieldsWord.readable (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)))
      (ActiveFieldsWord.writable (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) (fun p => u5.mem.read8 p) := admA
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) evs ≤ 0 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) evs, c ∈ spec.callees := fun c hc =>
    (List.not_mem_nil (G.calls c hc)).elim
  have good : GoodB e m a (mkEvent e.sha (.bl 0xfffffffffffff9e0#64) u5 :: evs) := by
    have gb : GoodB e m a [mkEvent e.sha (.bl 0xfffffffffffff9e0#64) u5] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h208 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 208)).toNat = 208 := by bv_omega
        rw [h208]; omega
      · rw [pcT, name_at 2160 _ name2160 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : GoodB e m a evs := by
      refine Good.of_calleeI (k := 208) (Bc := 0) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp hns hni
        rcases hp with q' | q'
        · rcases rdA p q' with q'' | q''
          · exact Or.inl q''
          · exact Or.inr q''
        · exact Or.inr (wrA p q')
      · intro p hp _; exact wrA p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  have gT : evs.length ≤ afS := by
    have q' : evs.length ≤ ssz_active_fields_word.stepBound (fun p => u5.mem.read8 p)
        (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) := G.steps
    have lt := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (fun p => u5.mem.read8 p)
      ((afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)).node + 8)
    simp only [ssz_active_fields_word.stepBound] at q'
    unfold afS
    omega
  have gRes : ActiveFieldsWord.result (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used))
      (project (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) g evs).status (fun p => g.mem.read8 p) := G.result
  obtain ⟨_, hroot⟩ := resA _ _ gRes
  -- the memory after the call
  have gm : ∀ p, ¬Ssz.Layout.Within (brNode m a used) 32 p → g.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    rw [← mx5.mem]
    exact unch p (fun q' => hp q') (fun hst => by
      have := cstack p hst
      unfold stack at hst
      rw [callee_sp, usp] at hst
      simp only [calleeEnv] at hst
      omega)
  have hs0 : ∀ p, Prot0 e m a 1 used p → g.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    exact gm p fun q => prot0_sub he A big (c0.head rfl) ud l1 l2 l3 hp (Or.inl q)
  have sb : ∀ x n, a.scratch + 160 ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => t0.mem.read8 p) (fun p => g.mem.read8 p) x n := by
    intro x n h1 h2
    obtain ⟨_, _, _, _, hBS, _⟩ := id he
    unfold Ssz.Layout.Apart at hBS
    refine sameBytes_of_agree (fun p hp => ?_) (by omega)
    exact gm p fun q => by unfold Ssz.Layout.Within at hp q; omega
  have hg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u5.readReg64 (.gpr j) :=
    fun j h1 h2 => gregs j (Or.inr ⟨h1, h2⟩)
  have hx : rootAt (fun p => g.mem.read8 p) (brNode m a used) =
      Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s) := hroot
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 3808) cg (by rw [gpc]) (by decide) i3732 (by decide)
  have hm7 : (fun p => u7.mem.read8 p) = (fun p => g.mem.read8 p) := by rw [j7.mem]
  have hg7 : ∀ j : BitVec 5, u7.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j => j7.regs j
  refine ⟨u7, ?_, Cr.build he c0 c7 (fun j h1 h2 h3 => by
      rw [hg7, hg j h1 (by omega), mx5.rg j h1 (by omega) (fun q => by subst q; simp at h2)])
    (by rw [hg7, hg 20#5 (by decide) (by decide), mx5.rg 20#5 (by decide) (by decide) (by decide), c0.x20])
    (by rw [hg7, hg 27#5 (by decide) (by decide), mx5.x27])
    (by rw [hg7, hg 28#5 (by decide) (by decide), mx5.rg 28#5 (by decide) (by decide) (by decide), c0.x28])
    (fun p hp => by rw [j7.mem]; exact hs0 p hp)
    (by rw [hm7]; exact state_same c0.st (sb lv 80 (by omega) (by omega)) (sb w 8 (by omega) (by omega))) (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => by
      rw [hm7]; exact written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hs0 _ hx), j7.pc⟩
  exact (p5.trans (⟨_, sg, good, by simp only [List.length_cons]; omega⟩ : Piece e m a (1 + afS) u5 g)).trans (Piece.one s7 (ok_pev A))
    |>.mono (by omega)

/-- The left mixin turn of a level with mixin 1 or 2, in either pass. -/
theorem mix_leftN (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u)
    (hmx : (refL m a i s).mixin = 1 ∨ (refL m a i s).mixin = 2)
    (pc : u.pc = e.base + BitVec.ofNat 64 3680) :
    ∃ g, Piece e m a (9 + afS) u g ∧
      Cr e m a P lv w i s (used + 1) (acc ++ [Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s)]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3808 := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  have r := room A
  have al := A.spAligned
  have hsp0 := e.state.sp.isLt
  have S0N := S0_toNat r.1
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  have ud := h.ult
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) h.ctx pc (by decide) i3680 (by decide) (by decide)
      (by rw [hsp]; exact al0 A) (by rw [hsp]; exact (fperm A h.ctx (k := 152) (by omega)).1)
    have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 0 := by
      rw [r1.val, hsp, h.mem]; exact c0.pass
    rw [hsp] at s1
    have p1 : Piece e m a 1 u u1 := Piece.one s1 (ok_frame A (c := 152) (by omega))
    have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r1.mem
    obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 3808) c1 r1.pc (by decide) i3684 (by decide)
      (by rw [v13])
    exact ⟨u2, (p1.trans (Piece.one s2 (ok_pev A))).mono (by omega),
      (mx1.step c2 (fun j _ => j2.regs j) j2.mem).cr0 he _, j2.pc⟩
  · rcases hmx with hm | hm
    · obtain ⟨g, p, c, pc'⟩ := mix_left he A big h (fun _ => hm) pc
      have hw : Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s) =
          EthLib.Serialization.Ssz.lengthWord (refL m a i s).length := by
        unfold Ssz.Reference.walkMixinWord
        rw [if_pos (by rw [hm]; rfl)]
      rw [hw]
      exact ⟨g, p.mono (by omega), c, pc'⟩
    · exact mix_left2 he A big h hm pc

end

end Ssz.ARM64.ssz_build_proof
