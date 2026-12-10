import SszProofs.ARM64.ssz_level_root.Mix
import SszProofs.ARM64.MerkleRecPubCall

/-!
`ssz_level_root`: the BL to `ssz_hash_pair` (1384) and the whole callee.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem hp_stack (m : Bytes) (a : HashPair.Args) : HashPair.spec.stackBound .arm64 m a = 512 :=
  hpStack_eq .arm64 m a

theorem hp_callees : HashPair.spec.callees = ["crypto_sha256"] := rfl

/-- The facts after the call of `ssz_hash_pair`. -/
structure HashOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (t g : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 1388
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0xfffffffffffffa98#64) t :: evs)
  steps : evs.length ≤ 6293
  res : WalkOf m (valueLevel (LevelRoot.D m a) m a.node a.slot) (levelAt (fun p => g.mem.read8 p) a.level) →
    LevelRoot.result m a Status.OK (fun p => g.mem.read8 p)
  kept : ∀ p, ¬HashPair.writable (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state)) p → ¬stack e p →
    g.mem.read8 p = t.mem.read8 p
  wr : ∀ p, HashPair.writable (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state)) p →
    LevelRoot.writable m a p
  ent : HashPair.entry (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state))
  adm : ssz_hash_pair.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512)
    (fun p => t.mem.read8 p) (LevelRootCall.hpArgs a (xA e.state))
  cw : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512).state g evs

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

theorem call_hash (he : LevelRoot.entry m a) (A : Adm e m a) (hmix : (LevelRoot.L m a).mixin ≠ 0) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 1384) (sp : t.sp = S0 e.state)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out)
    (h2 : t.readReg64 (.gpr 2#5) = S0 e.state + 112#64) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out)
    (hs : LevelRootCall.MixSetup m (fun p => t.mem.read8 p) a (xA e.state)) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl 0xfffffffffffffa98#64) t :: evs) ∧
      HashOut e m a t g evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  obtain ⟨entH, resH, rdH, wrH⟩ := LevelRootCall.hashPair_call he hs hmix
  generalize hmh : (fun p => t.mem.read8 p) = mh at hs entH resH rdH wrH
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [sp, S0_eq]
  have pcT : t.pc + 0xfffffffffffffa98#64 = e.base + BitVec.ofNat 64 0 := by rw [pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c.keep
  have admH : ssz_hash_pair.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) mh
      (LevelRootCall.hpArgs a (xA e.state)) := by
    rw [← hmh]
    refine callee_adm (k := 144) (L := fun p => Ssz.Layout.Within (xA e.state) 32 p) A keepT c.linked c.running
      (by omega) spu (hp_stack _ _) (by omega)
      (by rw [sp]; exact S0_aligned al r.1) pcT
      (hp_args h0 h1 (by rw [h2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
        h3) (hp_len _ _)
      (hp_fit (fit A).1 (fit A).2.2.2 (S0 e.state + 112#64).isLt) ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      rw [xA_toNat r.1] at hp
      omega
    · intro p hp
      rw [hmh] at hp
      rcases rdH p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro p hp; rw [hmh] at hp; exact wrH p hp
  have callee := equal_at ssz_hash_pair.equal entH admH
  have AH : Admissible 0 (ssz_hash_pair.argList (LevelRootCall.hpArgs a (xA e.state))) 512
      (HashPair.readable mh (LevelRootCall.hpArgs a (xA e.state)))
      (HashPair.writable mh (LevelRootCall.hpArgs a (xA e.state)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) mh := by
    have h : Admissible 0 (ssz_hash_pair.argList (LevelRootCall.hpArgs a (xA e.state)))
        (HashPair.spec.stackBound .arm64 mh (LevelRootCall.hpArgs a (xA e.state)))
        (HashPair.readable mh (LevelRootCall.hpArgs a (xA e.state)))
        (HashPair.writable mh (LevelRootCall.hpArgs a (xA e.state)))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) mh := admH
    rw [hp_stack] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, sp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, cwalk⟩ := step_lcall_x (ret := ret) c pc (by decide) i1384
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admH callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrH p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AH.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) evs ≤ 512 := by
    have h := G.stack; rw [hp_stack] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffffa98#64) t 512) evs, c ∈ names := by
    intro c hc
    have h := G.calls c hc
    rw [hp_callees] at h
    simp only [List.mem_singleton] at h
    rw [h]; simp [names]
  refine ⟨g, evs, sg, ⟨cg, ?_, ?_, G.steps, ?_, ?_, fun p hp => by rw [hmh] at hp; exact wrH p hp,
    (by rw [hmh]; exact entH),
    (by rw [hmh]; exact admH), cwalk⟩⟩
  · rw [gpc]
  · have gb : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0xfffffffffffffa98#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 0 _ name0 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := 512) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp hs'
        rcases hp with h | h
        · rcases rdH p h with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exfalso; apply hs'; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; rw [xA_toNat r.1] at h'
            omega
        · exact Or.inr (wrH p h)
      · intro p hp _; exact wrH p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · intro hw
    exact ((resH _ _ G.result).2.2 hw)
  · intro p hw hs'
    rw [hmh] at hw
    exact unch p hw (fun h => hs' (inner.sub p h))

end

end Ssz.ARM64.ssz_level_root
