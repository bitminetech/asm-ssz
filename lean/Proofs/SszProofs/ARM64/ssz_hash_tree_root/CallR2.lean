import SszProofs.ARM64.ssz_hash_tree_root.CallR1
import SszProofs.ARM64.MerkleRec

/-!
`ssz_hash_tree_root`: the BL to `ssz_level_root` (2492) and the whole callee, from the
callee's `EqualAt` under the tight bound `tR` (`RootTight`) and
`HashTreeRootCall.levelRoot_call`.

`RootTight` is the root part of the tight joint induction (`TJoint.lean`); the
shared `ssz_level_root.equal` bounds the callee by `rootStack`, 96 bytes above what
the 6688-byte grant leaves after the 128-byte frame at 12 levels.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- At most 12 levels: the tight root bound is at most 6560, which with the 128 byte frame
of `ssz_hash_tree_root` is its contract grant 6688. -/
theorem tR_12 {l : Nat} (hl : l ≤ 12) : tR l ≤ 6560 := by unfold tR; omega

/-- `ssz_level_root` meets its contract under the tight stack bound. -/
def RootTight : Prop :=
  ∀ e m a, LevelRoot.entry m a → rootM.admissible e m a → EqualAt rootSpec stRoot rootM e m a

theorem names_sub : ∀ c ∈ names, c ∈ spec.callees := by decide

/-- The nesting of the root node. -/
abbrev lvTop (m : Bytes) (a : Args) : Nat := levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root

/-- The facts after the call of `ssz_level_root`. -/
structure ROut (e : Env) (m : Bytes) (a : Args) (u g : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 2496
  good : Good e (readable m a) (writable m a) spec.callees 6688 (mkEvent e.sha (.bl 0xfffffffffffffb04#64) u :: evs)
  steps : evs.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (lvTop m a)
  res : result m a Status.OK (fun p => g.mem.read8 p)
  kept : ∀ p, ¬writable m a p → ¬stack e p → g.mem.read8 p = u.mem.read8 p

theorem lr_args {t : State} {a : LevelRoot.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.work)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out) :
    ∀ i (h : i < (rootArgs a).length), t.readReg64 (x i) = BitVec.ofNat 64 (rootArgs a)[i] := by
  intro i hi
  simp only [rootArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem lr_fit {a : LevelRoot.Args} (f1 : a.ctx < 2 ^ 64) (f2 : a.level < 2 ^ 64) (f3 : a.work < 2 ^ 64)
    (f4 : a.out < 2 ^ 64) : ∀ v ∈ rootArgs a, v < 2 ^ 64 := by
  intro v hv
  simp only [rootArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

theorem lr_len (a : LevelRoot.Args) : (rootArgs a).length ≤ 30 := by
  simp only [rootArgs, List.length_cons, List.length_nil]; omega

section
variable {e : Env} {m : Bytes} {a : Args} {t f u : State} {evs : List Event} {ret : BitVec 64}

theorem call_r (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) (b8 : e.base.toNat % 8 = 0) (tight : RootTight)
    (R : AtR e m a t f u evs) (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) :
    ∃ g evs', Seg e.base e.sha ret u g (mkEvent e.sha (.bl 0xfffffffffffffb04#64) u :: evs') ∧
      ROut e m a u g evs' := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big328 he big
  have hsp := e.state.sp.isLt
  have hs2 := setup_r he A big R hfo
  obtain ⟨entR, resR, rdR, wrR⟩ := HashTreeRootCall.levelRoot_call he hs2 big (hlev_r he A big R)
    (hwork_r he A big R) (zero8_r he A big R hfo b8)
  have hlv : rootLv (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) = lvTop m a :=
    levelsOf_agree he.1.1 (hs2.agree.mono fun p hp => Or.inl hp) _
  have hl12 : lvTop m a ≤ 12 := levelsOf_root_le m a.type he.1.1
  have hT := tR_12 hl12
  have usp : u.sp = S0 e.state := by rw [R.mo.sp, R.vo.sp]
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 128 := by rw [usp, S0_eq]
  have pcT : u.pc + 0xfffffffffffffb04#64 = e.base + BitVec.ofNat 64 1216 := by rw [R.mo.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  have zeroW : ∀ p, Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (HashTreeRootCall.ctxOf a)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp
    rw [zero_frame (setup_b he A big hfo) (agree_r he A big R), show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl,
      ctxZero_b he A big] at hp
    unfold Ssz.Layout.Within at hp ⊢
    have tb : textBytes = 11728 := rfl
    omega
  have x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (HashTreeRootCall.lrArgs m a).ctx := by
    rw [R.mo.x0, cA, reg2 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (HashTreeRootCall.lrArgs m a).level := by
    rw [R.mo.x1, lA, reg2 A, show ((0x0a0#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 160 from rfl, ofNat_add64]; rfl
  have x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (HashTreeRootCall.lrArgs m a).work := by
    rw [R.mo.x2, wA, reg2 A, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, ofNat_add64]; rfl
  have x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (HashTreeRootCall.lrArgs m a).out := by
    rw [R.mo.x3, reg3 A]; rfl
  have hBc : 128 + tR (rootLv (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a)) ≤ 6688 := by
    rw [hlv]; omega
  generalize hBc' : tR (rootLv (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a)) = Bc at hBc
  have admR : rootM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc)
      (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) := by
    refine callee_admI (k := 128) (L := fun _ => False) A keepT c.linked c.running (by omega) spu
      (by rw [rootSpec_stack]; exact hBc') hBc (by rw [usp]; exact S0_aligned al r.1) pcT (lr_args x0 x1 x2 x3)
      (lr_len _) (lr_fit (by show a.scratch + 96 < 2 ^ 64; omega) (by show a.scratch + 160 < 2 ^ 64; omega)
        (by show a.scratch + 256 < 2 ^ 64; omega) (fit A).2.2.2) (fun p hp => hp.elim) ?_ ?_
    · intro p hp
      rw [rootSpec_readable] at hp
      rcases rdR p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (zeroW p h)))
    · intro p hp; rw [rootSpec_writable] at hp; exact wrR p hp
  have callee := tight _ _ _ entR admR
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) p →
      e.state.sp.toNat - 6688 ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, usp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs', sg, cg, gpc, gsp, gregs, G, unch⟩ := hstep_lcall (ret := ret) c R.mo.pc (by decide) i2492
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admR callee
    (fun p hp => by
      rcases hp with h | h
      · rw [rootSpec_writable] at h; exact Or.inl (wrR p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have AC : Admissible 1216 (rootArgs (HashTreeRootCall.lrArgs m a)) Bc
      (LevelRoot.readable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a))
      (LevelRoot.writable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) (fun p => u.mem.read8 p) := by
    have h : Admissible 1216 (rootArgs (HashTreeRootCall.lrArgs m a))
        (rootSpec.stackBound .arm64 (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a))
        (rootSpec.readable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a))
        (rootSpec.writable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) (fun p => u.mem.read8 p) := admR
    rw [rootSpec_stack, rootSpec_readable, rootSpec_writable, hBc'] at h
    exact h
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) evs' ≤ Bc := by
    have h := G.stack; rw [rootSpec_stack, hBc'] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) evs', c ∈ names := by
    have h := G.calls; rw [rootSpec_callees] at h; exact h
  have gR : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) false evs',
      LevelRoot.readable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) p ∨
        LevelRoot.writable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) p := by
    have h := G.reads; rw [rootSpec_readable, rootSpec_writable] at h; exact h
  have gW : ∀ p ∈ dataBytes (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) true evs',
      LevelRoot.writable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) p := by
    have h := G.writes; rw [rootSpec_writable] at h; exact h
  have gRes : LevelRoot.result (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a)
      (project (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) g evs').status (fun p => g.mem.read8 p) := by
    have h := G.result; rw [rootSpec_result] at h; exact h
  have gT : evs'.length ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (lvTop m a) := by
    have h := G.steps; unfold stRoot at h; rw [hlv] at h; exact h
  have gU : ∀ p, ¬LevelRoot.writable (fun p => u.mem.read8 p) (HashTreeRootCall.lrArgs m a) p →
      ¬stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u Bc) p → g.mem.read8 p = u.mem.read8 p := by
    have h := unch; rw [rootSpec_writable] at h; exact h
  clear G unch
  refine ⟨g, evs', sg, ⟨cg, by rw [gpc], ?_, gT, (resR _ _ gRes).2.2, ?_⟩⟩
  · have gb : Good e (readable m a) (writable m a) spec.callees 6688 [mkEvent e.sha (.bl 0xfffffffffffffb04#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h128 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 128)).toNat = 128 := by bv_omega
        rw [h128]; omega
      · rw [pcT, name_at 1216 _ name1216 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : Good e (readable m a) (writable m a) spec.callees 6688 evs' := by
      refine Good.of_calleeI (k := 128) (Bc := Bc) inner gR gW gC gS ?_ ?_ names_sub r.1 (by rw [callee_sp, spu])
        hroom hBc
      · intro p hp _ hni
        rcases hp with h | h
        · rcases rdR p h with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exact absurd (Or.inl (zeroW p h')) hni
        · exact Or.inr (wrR p h)
      · intro p hp _; exact wrR p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · intro p hw hs
    exact gU p (fun w => hw (wrR p w)) (fun h => hs (inner.sub p h))

end

end Ssz.ARM64.ssz_hash_tree_root
