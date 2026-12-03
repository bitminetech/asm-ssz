import SszProofs.ARM64.ssz_subtree_root.PubBase

/-!
`hash_call_x`: `hash_call` that also gives the callee's contract entry, admissible
entry and walk, and the first 80 bytes of `level` kept, for the two-run proof. A copy
of `hash_call` with more conclusions.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem hash_call_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {s1 t : State} {ret : BitVec 64}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (c : Ctx e.base e.sha s1 FL (Wall e m a) t)
    {o : Nat} {off : BitVec 64} (pc : t.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some (.bl off))
    (pcT : t.pc + off = e.base + BitVec.ofNat 64 4704)
    {L R : Nat} (hl : Node m a L) (hr : Node m a R)
    (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx) (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 L)
    (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 R) (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (hN m a))
    {Fr : Frontier} (I : Inv e m a t Fr) :
    ∃ g evs, Seg e.base e.sha ret t g (mkEvent e.sha (.bl off) t :: evs) ∧ HashOut e m a s1 t g L R Fr o off evs ∧
      HashPair.entry (fun p => t.mem.read8 p) (hashArgs m a L R) ∧
      ssz_hash_pair.Adm (calleeEnv e.base e.sha (.bl off) t 512) (fun p => t.mem.read8 p) (hashArgs m a L R) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) t 512).state g evs ∧
      (∀ i, i < 80 → g.mem.read8 (addr (a.level + i)) = t.mem.read8 (addr (a.level + i))) := by
  have r := room he A
  have hb := bound he
  have al := A.spAligned
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := Ctx.trans c1 c fl18
  have hs : HashSetup m (fun p => t.mem.read8 p) a := HashSetup.of_kept he (kept_of_ctx he A c0)
  obtain ⟨entH, resH, rdH, wrH⟩ := hashPair_call he hs hl hr
  have nHW : ∀ p, (Ssz.Layout.Within a.level levelSize p ∨ Ssz.Layout.Within a.work (hN m a - a.work) p ∨
      Ssz.Layout.Within (lw m a) (lws m a) p) → ¬HashPair.writable (fun p => t.mem.read8 p) (hashArgs m a L R) p :=
    fun p hp => notHashW he hs hp
  generalize hmh : (fun p => t.mem.read8 p) = mh at hs entH resH rdH wrH nHW
  have tsp : t.sp = S0 e.state := c0.sp
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 128 := by rw [tsp, S0_eq]
  have keepT : Keep e.state.mem t.mem := (enter_keep _).trans c0.keep
  have ft := fit A
  have fL := node_lt he hl
  have fR := node_lt he hr
  have fN := node_lt he (p := hN m a) (Or.inr (Or.inl rfl))
  have admH : ssz_hash_pair.machine.admissible (calleeEnv e.base e.sha (.bl off) t 512) mh (hashArgs m a L R) := by
    rw [← hmh]
    refine callee_adm (k := 128) (L := fun _ => False) A keepT c.linked c.running
      (by omega) spu (hp_stack _ _) (by omega)
      (by rw [tsp]; exact S0_aligned al r.1) pcT (hs_args h0 h1 h2 h3) (hs_len _)
      (hs_fit ft.1 (show L < 2 ^ 64 by omega) (show R < 2 ^ 64 by omega)
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (n := hN m a) (k := 32) (by decide)) fN))
      (fun p hp => hp.elim) ?_ ?_
    · intro p hp
      rw [hmh] at hp
      rcases rdH p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro p hp; rw [hmh] at hp; exact wrH p hp
  have callee := equal_at ssz_hash_pair.equal entH admH
  have AH : Admissible 4704 (ssz_hash_pair.argList (hashArgs m a L R)) 512
      (HashPair.readable mh (hashArgs m a L R)) (HashPair.writable mh (hashArgs m a L R))
      (calleeEnv e.base e.sha (.bl off) t 512) mh := by
    have h : Admissible 4704 (ssz_hash_pair.argList (hashArgs m a L R))
        (HashPair.spec.stackBound .arm64 mh (hashArgs m a L R))
        (HashPair.readable mh (hashArgs m a L R)) (HashPair.writable mh (hashArgs m a L R))
        (calleeEnv e.base e.sha (.bl off) t 512) mh := admH
    rw [hp_stack] at h
    exact h
  have S0N := S0_toNat r.1
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) t 512) p →
      e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, tsp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl off) t 512) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, cwalk⟩ := step_lcall_x (ret := ret) c pc ho code fl_kept admH callee
    (fun p hp => by
      rcases hp with h | h
      · exact Or.inl (wrH p h)
      · exact Or.inr (Or.inl (cstack p h)))
  have hroom := AH.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl off) t 512) evs ≤ 512 := by
    have h := G.stack; rw [hp_stack] at h; exact h
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl off) t 512) evs, c ∈ names := by
    intro c hc
    have h := G.calls c hc
    rw [hp_callees] at h
    simp only [List.mem_singleton] at h
    rw [h]; simp [names]
  -- bytes the callee keeps: not written and not its stack
  have keep : ∀ p, ¬HashPair.writable mh (hashArgs m a L R) p → ¬(p.toNat < (S0 e.state).toNat ∧
      e.state.sp.toNat - Bnd m a ≤ p.toNat) → g.mem.read8 p = t.mem.read8 p := by
    intro p hw hs'
    exact unch p hw (fun h => hs' (by have := cstack p h; omega))
  have hF := level_fit he
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  -- contract bytes are not stack
  have nsW : ∀ p, SubtreeRoot.readable m a p ∨ SubtreeRoot.writable m a p →
      ¬(p.toNat < (S0 e.state).toNat ∧ e.state.sp.toNat - Bnd m a ≤ p.toNat) := by
    intro p hp hs'
    exact notStack A hp (by rw [stack_iff A]; omega)
  have wkR : ∀ p, Ssz.Layout.Within a.work (sz m a) p → SubtreeRoot.writable m a p := fun p hp => Or.inr (Or.inl hp)
  have lv80 : ∀ i, i < 80 → g.mem.read8 (addr (a.level + i)) = t.mem.read8 (addr (a.level + i)) := fun i hi =>
    keep _ (nHW _ (Or.inl (byte_addr (by unfold levelSize; omega) (by unfold levelSize; omega))))
      (nsW _ (Or.inl (Or.inr (Or.inl (byte_addr (by unfold levelSize; omega) (by unfold levelSize; omega))))))
  refine ⟨g, evs, sg, ⟨cg, by rw [gpc], fun j hj => gregs j hj, ?_, G.steps, ?_, ?_, ?_⟩,
    (by first | exact entH | (rw [← hmh]; exact entH) | (rw [hmh]; exact entH)),
    (by first | exact AH | (rw [← hmh]; exact AH) | (rw [hmh]; exact AH)), cwalk, lv80⟩
  · have d := S0_dist he A
    have gb : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [mkEvent e.sha (.bl off) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h128 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 128)).toNat = 128 := by bv_omega
        rw [h128]; omega
      · rw [pcT, name_at 4704 _ name4704 (local_ne_sha (by decide) A.placed)]; simp [names]
    have gc : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs := by
      refine Good.of_callee (k := 128) (Bc := 512) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp _
        rcases hp with h | h
        · exact rdH p h
        · exact Or.inr (wrH p h)
      · intro p hp _; exact wrH p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · have h := (resH _ _ G.result).2
    rw [← hmh] at h
    exact h
  · refine inv_of_same he I (fun p hp => ?_) ?_ ?_
    · rcases hp with hp | hp
      · exact keep p (nHW p (Or.inr (Or.inl hp))) (nsW p (Or.inr (wkR p (by
          unfold Ssz.Layout.Within at hp ⊢; rw [hhN] at hp; rw [hlw, hhN] at hlws; omega))))
      · have hs' : stack e p := local_stack he A (local_within (c := 112) (by omega) (by omega) hp)
        refine keep p (fun hw => notStack A (Or.inr (wrH p hw)) hs') ?_
        rw [stack_iff A] at hs'
        intro ⟨h1, _⟩
        have := frame_toNat r.1 (c := 112) (by omega)
        unfold Within at hp
        rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, BitVec.toNat_sub, this] at hp
        rw [S0N] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at hp
        omega
    · rw [levelAt_same (m₁ := fun p => t.mem.read8 p) (fun i hi => keep _
        (nHW _ (Or.inl (byte_addr (by unfold levelSize; omega) (by unfold levelSize; omega))))
        (nsW _ (Or.inl (Or.inr (Or.inl (byte_addr (by unfold levelSize; omega) (by unfold levelSize; omega)))))))]
      exact I.walk
    · intro hm
      have h := I.lwz hm
      refine ⟨h.1, ?_⟩
      rw [← h.2]
      apply u64At_same
      intro i hi
      have hg := lws_ge he hz hm
      unfold levelSize at hg
      have hb : Ssz.Layout.Within (lw m a) (lws m a) (addr (lw m a + i)) := byte_addr (by omega) (by omega)
      exact keep _ (nHW _ (Or.inr (Or.inr hb))) (nsW _ (Or.inr (wkR _ (by
        unfold Ssz.Layout.Within at hb ⊢; omega))))
  · intro p hp
    have hs' : stack e p := local_stack he A hp
    refine keep p (fun hw => notStack A (Or.inr (wrH p hw)) hs') ?_
    intro ⟨h1, _⟩
    have := frame_toNat r.1 (c := 96) (by omega)
    unfold Within at hp
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, BitVec.toNat_sub, this] at hp
    rw [S0N] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at hp
    omega

end

end Ssz.ARM64.ssz_subtree_root
