import SszProofs.ARM64.ssz_hash_tree_root.CallSetup2
import SszProofs.ARM64.ssz_value_level.Equal

/-!
`ssz_hash_tree_root`: the BL to `ssz_value_level` (6616) and the whole callee, from its
`equal` and `HashTreeRootCall.valueLevel_call`.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


/-- The bytes the whole run may change, besides the frame record. -/
abbrev Wall (e : Env) (m : Bytes) (a : Args) : BitVec 64 → Prop := Wr e.state (writable m a) 4960

theorem name4832 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 4832)).map (·.name)).getD "?" =
    "ssz_value_level" := by decide +kernel

theorem vl_args {t : State} {a : ValueLevel.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.node) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.slot)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.level) :
    ∀ i (h : i < (ssz_value_level.argList a).length), t.readReg64 (x i) = BitVec.ofNat 64 (ssz_value_level.argList a)[i] := by
  intro i hi
  simp only [ssz_value_level.argList, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem vl_fit {a : ValueLevel.Args} (f1 : a.ctx < 2 ^ 64) (f2 : a.node < 2 ^ 64) (f3 : a.slot < 2 ^ 64)
    (f4 : a.level < 2 ^ 64) : ∀ v ∈ ssz_value_level.argList a, v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_value_level.argList, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

theorem vl_len (a : ValueLevel.Args) : (ssz_value_level.argList a).length ≤ 30 := by
  simp only [ssz_value_level.argList, List.length_cons, List.length_nil]; omega

/-- The facts after the call of `ssz_value_level`. -/
structure VOut (e : Env) (m : Bytes) (a : Args) (t f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 6620
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (readable m a) (writable m a) spec.callees 4960 (mkEvent e.sha (.bl 0xfffffffffffff908#64) t :: evs)
  steps : evs.length ≤ 60
  level : HoldsLevel (fun p => f.mem.read8 p) (Ssz.Reference.scrLevelAt a.scratch) (HashTreeRootCall.topLevel m a)
  kept : ∀ p, ¬Ssz.Layout.Within (Ssz.Reference.scrLevelAt a.scratch) levelSize p → ¬stack e p →
    f.mem.read8 p = t.mem.read8 p

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

theorem call_v (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (so : SetOut e.base e.state t) :
    ∃ f evs, Seg e.base e.sha ret t f (mkEvent e.sha (.bl 0xfffffffffffff908#64) t :: evs) ∧
      VOut e m a t f evs := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big_size he big
  have hs := setup_b he A big hfo
  have sl := slotN_eq A
  have hsp := e.state.sp.isLt
  have hmc : (fun p => t.mem.read8 p) = mB e := by funext p; rw [so.mem, memB_eq]
  obtain ⟨entC, resC, rdC, wrC⟩ := HashTreeRootCall.valueLevel_call he hs big (slot_b he A big)
  rw [← hmc] at entC resC rdC wrC
  have nd := node_in he
  have dfit := (dfacts he).2.1
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 128 := by rw [so.sp, S0_eq]
  have pcT : t.pc + 0xfffffffffffff908#64 = e.base + BitVec.ofNat 64 4832 := by rw [so.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c.keep
  have x0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (HashTreeRootCall.vlArgs m a (slotN e.state)).ctx := by
    rw [so.x0, cA, reg2 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have x1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (HashTreeRootCall.vlArgs m a (slotN e.state)).node := by
    rw [so.x1, nodeA_val he A]; rfl
  have x2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (HashTreeRootCall.vlArgs m a (slotN e.state)).slot := by
    rw [so.x2]; show _ = BitVec.ofNat 64 (slotN e.state)
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have x3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (HashTreeRootCall.vlArgs m a (slotN e.state)).level := by
    rw [so.x3, reg2 A, show ((0x0a0#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 160 from rfl, ofNat_add64]; rfl
  have zeroW : ∀ p, Ssz.Layout.Within (ctxZero (fun p => t.mem.read8 p) (HashTreeRootCall.ctxOf a)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp
    rw [hmc, show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl, ctxZero_b he A big] at hp
    unfold Ssz.Layout.Within at hp ⊢
    have tb : textBytes = 10416 := rfl
    omega
  have admC : ssz_value_level.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0)
      (fun p => t.mem.read8 p) (HashTreeRootCall.vlArgs m a (slotN e.state)) := by
    refine callee_admI (k := 128) (L := fun p => Ssz.Layout.Within (slotN e.state) 32 p) A keepT c.linked c.running
      (by omega) spu rfl (by omega) (by rw [so.sp]; exact S0_aligned al r.1) pcT (vl_args x0 x1 x2 x3) (vl_len _)
      (vl_fit (by show a.scratch + 96 < 2 ^ 64; omega) (by show nodeN m a < 2 ^ 64; omega)
        (by show slotN e.state < 2 ^ 64; omega) (by show a.scratch + 160 < 2 ^ 64; omega)) ?_ ?_ ?_
    · intro p hp; unfold Ssz.Layout.Within at hp; omega
    · intro p hp
      rcases rdC p hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (zeroW p h)))
    · intro p hp; exact wrC p hp
  have callee := equal_at ssz_value_level.equal entC admC
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0) p → False := by
    intro p hp
    unfold stack at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0) e :=
    ⟨rfl, rfl, fun p hp => (cstack p hp).elim⟩
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, G, unch⟩ := hstep_lcall (ret := ret) c so.pc (by decide) i6616
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrC p h)
      · exact (cstack p h).elim)
  have hroom : 0 ≤ (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0).state.sp.toNat := Nat.zero_le _
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0) evs ≤ 0 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff908#64) t 0) evs, c ∈ spec.callees := by
    intro c hc
    have h := G.calls c hc
    have hl : ValueLevel.spec.callees = [] := rfl
    rw [hl] at h
    simp at h
  refine ⟨f, evs, sg, ⟨cf, by rw [fpc], by rw [fsp, so.sp], fregs, ?_, G.steps, (resC _ _ G.result).2, ?_⟩⟩
  · have gb : Good e (readable m a) (writable m a) spec.callees 4960 [mkEvent e.sha (.bl 0xfffffffffffff908#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h128 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 128)).toNat = 128 := by bv_omega
        rw [h128]; omega
      · rw [pcT, name_at 4832 _ name4832 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : Good e (readable m a) (writable m a) spec.callees 4960 evs := by
      refine Good.of_calleeI (k := 128) (Bc := 0) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp hns hni
        rcases hp with h | h
        · rcases rdC p h with h' | h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
          · exact absurd (Or.inl (zeroW p h')) hni
        · exact Or.inr (wrC p h)
      · intro p hp _; exact wrC p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · intro p hw hs
    exact unch p hw (fun h => (cstack p h).elim)

end

end Ssz.ARM64.ssz_hash_tree_root
