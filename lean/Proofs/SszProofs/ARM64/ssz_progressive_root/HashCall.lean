import SszProofs.ARM64.ssz_progressive_root.SubCall2
import SszProofs.ARM64.ssz_hash_pair.Equal
import SszProofs.ARM64.MerkleRecPubCall

/-!
The BL to `ssz_hash_pair` (2084) of the second loop of `ssz_progressive_root` with
X0 = ctx, X1 = SP + 112, X2 = X3 = out, and the whole callee (`ssz_hash_pair.equal`,
`ProgressiveCall.hashPair_call`): `out` := hash(t, out), `Inv` kept.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem hp_stack (m : Bytes) (a : HashPair.Args) : HashPair.spec.stackBound .arm64 m a = 512 :=
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds.hpStack_eq .arm64 m a

theorem hp_callees : HashPair.spec.callees = ["crypto_sha256"] := rfl

theorem hs_args {t : State} {ha : HashPair.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 ha.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ha.left) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 ha.right)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ha.out) :
    ∀ i (h : i < (ssz_hash_pair.argList ha).length), t.readReg64 (x i) = BitVec.ofNat 64 (ssz_hash_pair.argList ha)[i] := by
  intro i hi
  simp only [ssz_hash_pair.argList, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem hs_fit {ha : HashPair.Args} (f1 : ha.ctx < 2 ^ 64) (f2 : ha.left < 2 ^ 64) (f3 : ha.right < 2 ^ 64)
    (f4 : ha.out < 2 ^ 64) : ∀ v ∈ ssz_hash_pair.argList ha, v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_hash_pair.argList, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

theorem hs_len (ha : HashPair.Args) : (ssz_hash_pair.argList ha).length ≤ 30 := by
  simp only [ssz_hash_pair.argList, List.length_cons, List.length_nil]; omega


/-- The facts after the hash call. -/
structure HashOut (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (s1 t g : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 2088
  regs : ∀ j : BitVec 5, Kept j → g.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0xfffffffffffff7dc#64) t :: evs)
  steps : evs.length ≤ 6293
  res : rootAt (fun p => g.mem.read8 p) a.out =
    hashPair (rootAt (fun p => t.mem.read8 p) (tN e.state)) (rootAt (fun p => t.mem.read8 p) a.out)
  inv : Inv e m a g
  lvk : ∀ i, i < 80 → g.mem.read8 (addr (a.level + i)) = t.mem.read8 (addr (a.level + i))
  ent : HashPair.entry (fun p => t.mem.read8 p) (hpArgs a (tN e.state))
  adm : ssz_hash_pair.Adm (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) (fun p => t.mem.read8 p)
    (hpArgs a (tN e.state))
  dw : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512).state g evs

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem hash_call (he : ProgressiveRoot.entry m a) (A : Adm e m a) {s1 t : State} {ret : BitVec 64}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (c : Ctx e.base e.sha s1 FL (Wall e m a) t)
    (pc : t.pc = e.base + BitVec.ofNat 64 2084)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = S0 e.state + 112#64)
    (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.out) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out)
    (I : Inv e m a t) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl 0xfffffffffffff7dc#64) t :: evs) ∧
      HashOut e m a s1 t g evs := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have ft := fit A
  have hsp' := e.state.sp.isLt
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := Ctx.trans c1 c fl18
  have kept := kept_of_ctx he A c0
  have htN := tN_toNat he A
  have w8 := work_w8 he
  have hW := (Ssz.Proofs.Reference.CallSite.Bounds.prog_shaWork he).2
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, _, _, h16, h17, h18, _, _, _, h22, _, _, _, _, _, _⟩ := id he
  obtain ⟨hag, _⟩ := pkept_agree he kept
  have hs : HashSetup m (fun p => t.mem.read8 p) a (tN e.state) :=
    { ctxSame := hag.ctx
      shaHead := hag.sha
      tRoot := ⟨by rw [htN]; omega, by unfold Ssz.Layout.Fits; omega⟩
      tSha := apart_loc he A (c := 112) (k := 32) (by omega) (by omega) (by omega) (sha_fits he) (ns_sha A) }
  obtain ⟨entH, resH, rdH, wrH⟩ := hashPair_call he hs
  have hsha : ctxSha (fun p => t.mem.read8 p) a.ctx = ctxSha m a.ctx := hag.shaEq
  have hws : workSize (fun p => t.mem.read8 p) a.work = workSize m a.work := I.wsz
  generalize hmh : (fun p => t.mem.read8 p) = mh at hs entH resH rdH wrH hsha hws
  have tsp : t.sp = S0 e.state := c0.sp
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [tsp, S0_eq]
  have pcT : t.pc + 0xfffffffffffff7dc#64 = e.base + BitVec.ofNat 64 0 := by rw [pc]; bv_omega
  have keepT : Keep e.state.mem t.mem := (enter_keep _).trans c0.keep
  have x1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (hpArgs a (tN e.state)).left := by
    rw [h1]; show _ = BitVec.ofNat 64 (S0 e.state + 112#64).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have admH : ssz_hash_pair.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) mh
      (hpArgs a (tN e.state)) := by
    rw [← hmh]
    refine callee_adm (k := 144) (L := fun p => Ssz.Layout.Within (tN e.state) 32 p) A keepT c.linked c.running
      (by omega) spu (hp_stack _ _) (by omega)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (hs_args h0 x1 h2 h3) (hs_len _)
      (hs_fit ft.1 (by show tN e.state < 2 ^ 64; omega) ft.2.2.2.2 ft.2.2.2.2)
      ?_ ?_ ?_
    · intro p hp
      unfold Ssz.Layout.Within at hp
      rw [htN] at hp
      omega
    · intro p hp
      rw [hmh] at hp
      rcases rdH p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro p hp; rw [hmh] at hp; exact wrH p hp
  have callee := equal_at ssz_hash_pair.equal entH admH
  have AH : Admissible 0 (ssz_hash_pair.argList (hpArgs a (tN e.state))) 512
      (HashPair.readable mh (hpArgs a (tN e.state))) (HashPair.writable mh (hpArgs a (tN e.state)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) mh := by
    have h : Admissible 0 (ssz_hash_pair.argList (hpArgs a (tN e.state)))
        (HashPair.spec.stackBound .arm64 mh (hpArgs a (tN e.state)))
        (HashPair.readable mh (hpArgs a (tN e.state))) (HashPair.writable mh (hpArgs a (tN e.state)))
        (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) mh := admH
    rw [hp_stack] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, dwk⟩ := step_lcall_x (ret := ret) c pc (by decide) i2084 fl_kept admH callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrH p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AH.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) evs ≤ 512 := by
    have h := G.stack; rw [hp_stack] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff7dc#64) t 512) evs, c ∈ names := by
    intro c hc
    have h := G.calls c hc
    rw [hp_callees] at h
    simp only [List.mem_singleton] at h
    rw [h]; simp [names]
  have keep : ∀ p, ¬HashPair.writable mh (hpArgs a (tN e.state)) p → ¬(p.toNat < (S0 e.state).toNat ∧
      e.state.sp.toNat - Bnd m a ≤ p.toNat) → g.mem.read8 p = t.mem.read8 p := by
    intro p hw hs'
    exact unch p hw (fun h => hs' (by have := cstack p h; omega))
  have nsW : ∀ p, ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p →
      ¬(p.toNat < (S0 e.state).toNat ∧ e.state.sp.toNat - Bnd m a ≤ p.toNat) := by
    intro p hp hs'
    exact notStack A hp (by rw [stack_iff A]; omega)
  have nHW : ∀ p, (Ssz.Layout.Within a.level levelSize p ∨ Ssz.Layout.Within a.work 8 p) →
      ¬HashPair.writable mh (hpArgs a (tN e.state)) p := by
    intro p hp hw
    unfold Ssz.Layout.Apart at h11 h13
    have a2 := h16.2.2.1
    have a3 := h18.2.2.1
    unfold Ssz.Layout.Apart at a2 a3
    rcases hw with hw | hw
    · have hw' : Ssz.Layout.Within a.out 32 p := hw
      unfold Ssz.Layout.Within at hw'
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp
      · unfold levelSize at hp h13; omega
      · omega
    · have hw' : Ssz.Layout.Within (ctxSha mh a.ctx + 24) 64 p := hw
      rw [hsha] at hw'
      unfold Ssz.Layout.Within at hw'
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp
      · unfold levelSize at hp a3; omega
      · omega
  refine ⟨g, evs, sg, ⟨cg, by rw [gpc], fun j hj => gregs j hj, ?_, G.steps, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have d := S0_dist he A
    have gb : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl 0xfffffffffffff7dc#64) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [pcT, name_at 0 _ name0 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 144) (Bc := 512) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp hs'
        rcases hp with h | h
        · rcases rdH p h with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exact absurd (frame_within he A (c := 112) (k := 32) (by omega) (by
              have := lw_bv (S := S0 e.state + 112#64) (fitK he A (c := 112) (k := 32) (by omega) (by omega)) (by
                unfold Ssz.Layout.Within at h' ⊢; exact h')
              exact this)) hs'
        · exact Or.inr (wrH p h)
      · intro p hp _; exact wrH p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · have h := (resH _ _ G.result).2
    rw [← hmh] at h
    exact h
  · refine inv_of_same he I (fun p hp => ?_) ?_
    · exact keep p (nHW p (Or.inr hp)) (nsW p (Or.inr (Or.inr (Or.inl (by
        unfold Ssz.Layout.Within at hp ⊢; omega)))))
    · rw [show levelAt (fun p => g.mem.read8 p) a.level = levelAt (fun p => t.mem.read8 p) a.level from
        levelAt_same (fun i hi => keep _
          (nHW _ (Or.inl (byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega) hF)))
          (nsW _ (Or.inl (Or.inr (Or.inl (byte_addr (b := a.level) (n := levelSize) (i := i)
            (by unfold levelSize; omega) hF))))))]
      exact I.walk

  · intro i hi
    exact keep _ (nHW _ (Or.inl (byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega) hF)))
      (nsW _ (Or.inl (Or.inr (Or.inl (byte_addr (b := a.level) (n := levelSize) (i := i)
        (by unfold levelSize; omega) hF)))))
  · rw [hmh]; exact entH
  · rw [hmh]; exact admH
  · exact dwk
end

end Ssz.ARM64.ssz_progressive_root
