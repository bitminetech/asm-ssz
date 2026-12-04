import SszProofs.ARM64.ssz_build_proof.VSlot
import SszProofs.ARM64.ssz_hash_tree_root.CallV

/-!
`ssz_build_proof`: the BL to `ssz_value_level` (7436) of any pass and the whole callee,
from its `equal` and `BuildProofCall.valueLevel_call`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64 name4832 vl_args vl_fit vl_len)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The facts after the call of `ssz_value_level`. -/
structure VOut (e : Env) (m : Bytes) (a : Args) (u f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 7440
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  good : GoodB e m a (mkEvent e.sha (.bl 0xfffffffffffff5d4#64) u :: evs)
  steps : evs.length ≤ 60
  level : HoldsLevel (fun p => f.mem.read8 p) (a.scratch + scrLevel)
    (Ssz.Reference.valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value))
  kept : ∀ p, ¬Ssz.Layout.Within (a.scratch + scrLevel) levelSize p → f.mem.read8 p = u.mem.read8 p

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

theorem call_v (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t u : State} (h : At30 e m a P t) (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (vi : VIn e.base e.state t u) :
    ∃ f evs, Seg e.base e.sha ret u f (mkEvent e.sha (.bl 0xfffffffffffff5d4#64) u :: evs) ∧
      VOut e m a u f evs := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big_size he big
  have sl := slotN_eq A
  have hsp := e.state.sp.isLt
  have hmc : (fun p => u.mem.read8 p) = (fun p => (memV t.mem e.state).read8 p) := by funext p; rw [vi.mem]
  obtain ⟨hs, hz⟩ := setup_v he A big h
  rw [← hmc] at hs hz
  have ss := scr_stack he A
  obtain ⟨entC, resC, rdC, wrC⟩ := BuildProofCall.valueLevel_call (slot := slotN e.state) he hs big
    (by rw [sl]; have := A.spAligned; omega) (by unfold Fits; rw [sl]; omega)
    (by rw [sl]; unfold Ssz.Layout.Apart; omega)
    (by rw [hmc]; exact slot_v he A t.mem)
  have nd := node_in he
  have dfit := (dfacts he).2.1
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 192 := by rw [vi.sp, S0_eq]
  have pcT : u.pc + 0xfffffffffffff5d4#64 = e.base + BitVec.ofNat 64 4832 := by rw [vi.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  have x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (BuildProofCall.vlArgs m a (slotN e.state)).ctx := by
    rw [vi.x0, cA, reg3 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (BuildProofCall.vlArgs m a (slotN e.state)).node := by
    rw [vi.x1, nodeA_val he A]; rfl
  have x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (BuildProofCall.vlArgs m a (slotN e.state)).slot := by
    rw [vi.x2]; show _ = BitVec.ofNat 64 (slotN e.state)
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (BuildProofCall.vlArgs m a (slotN e.state)).level := by
    rw [vi.x3, reg3 A, show ((0x0a0#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 160 from rfl, ofNat_add64]; rfl
  have zeroW : ∀ p, Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (BuildProofCall.ctxOf a)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp
    rw [hz] at hp
    unfold Ssz.Layout.Within at hp ⊢
    have tb : textBytes = 10416 := rfl
    have := A.placed.1
    omega
  have admC : ssz_value_level.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0)
      (fun p => u.mem.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)) := by
    refine callee_admI (k := 192) (L := fun p => Ssz.Layout.Within (slotN e.state) 32 p) A keepT c.linked c.running
      (by omega) spu rfl (by omega) (by rw [vi.sp]; exact S0_aligned al r.1) pcT (vl_args x0 x1 x2 x3) (vl_len _)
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
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0) p → False := by
    intro p hp
    unfold stack at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0) e :=
    ⟨rfl, rfl, fun p hp => (cstack p hp).elim⟩
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, G, unch⟩ := hstep_lcall (ret := ret) c vi.pc (by decide) i7436
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrC p h)
      · exact (cstack p h).elim)
  have hroom : 0 ≤ (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0).state.sp.toNat := Nat.zero_le _
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0) evs ≤ 0 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff5d4#64) u 0) evs, c ∈ spec.callees := by
    intro c hc
    have h := G.calls c hc
    have hl : Ssz.Contract.ValueLevel.spec.callees = [] := rfl
    rw [hl] at h
    simp at h
  refine ⟨f, evs, sg, ⟨cf, by rw [fpc], by rw [fsp, vi.sp], fregs, ?_, G.steps, (resC _ _ G.result).2, ?_⟩⟩
  · have gb : GoodB e m a [mkEvent e.sha (.bl 0xfffffffffffff5d4#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h192 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 192)).toNat = 192 := by bv_omega
        rw [h192]; omega
      · rw [pcT, name_at 4832 _ name4832 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : GoodB e m a evs := by
      refine Good.of_calleeI (k := 192) (Bc := 0) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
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
  · intro p hw
    exact unch p hw (fun h => (cstack p h).elim)

end

end Ssz.ARM64.ssz_build_proof
