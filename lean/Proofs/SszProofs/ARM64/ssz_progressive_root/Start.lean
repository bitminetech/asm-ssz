import SszProofs.ARM64.ssz_progressive_root.Nums

/-!
`ssz_progressive_root` from its entry to the `b.hs` (1984) for an admissible entry, and
the guarantees of those events.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem head (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) e.state u
        (enterTrace e.base 1920 e.state.sp 144 ++ headTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u ∧ HeadOut e.base e.state u := by
  have r := room he A
  have ready : EnterReady e.base e.sha 1920 144 e.state :=
    ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, r.1,
      fun k hk => (A.stackPerm _ (frame_byte he A (by omega))).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs e.state 144
  have pc0 : (s0 e.state).pc = e.base + BitVec.ofNat 64 1948 := by
    rw [pc7, A.pc]; simp only [pc_next]
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) (s0 e.state) := Ctx.start l7 st7
  obtain ⟨u, sg, cu, ho⟩ := pre (ret := e.state.readReg64 (x 30)) c0 pc0 (range_rd he A (k := 0) (by omega))
    (range_rd he A (k := 8) (by omega)) (level_rd0 he A (k := 8) (by omega))
  exact ⟨u, (enter_seg enter_code ready).trans sg, cu, ho⟩

theorem pr_frame (he : ProgressiveRoot.entry m a) (A : Adm e m a) {w : Bool} : ∀ c, c + 16 ≤ 144 → ∀ p,
    Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨ Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p →
    stack e p ∨ image e p ∨ ((w = true → ProgressiveRoot.writable m a p) ∧
      (w = false → ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p)) := by
  intro c hc p hp
  left
  rcases hp with hp | hp
  · exact frame_within he A (by omega : c + 8 ≤ 144) hp
  · have e1 : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e1] at hp
    exact frame_within he A (by omega : c + 8 + 8 ≤ 144) hp

/-- An own load of 8 readable contract bytes at `N`. -/
theorem ownOk_rd (he : ProgressiveRoot.entry m a) (A : Adm e m a) {N o : Nat} {B : BitVec 64}
    (hB : B = BitVec.ofNat 64 N) (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → ProgressiveRoot.readable m a p) :
    OwnOk e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) (Bnd m a) (aev e.base o (S0 e.state) false B) := by
  apply ownOk_aev (S0_dist he A)
  intro p hp
  rw [hB, within_nat_iff hN] at hp
  right; right
  exact ⟨fun h => absurd h (by decide), fun _ => Or.inl (h p hp)⟩

/-- An own access of 8 frame bytes. -/
theorem ownOk_frame (he : ProgressiveRoot.entry m a) (A : Adm e m a) {c o : Nat} {w : Bool} (hc : c + 8 ≤ 144) :
    OwnOk e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) (Bnd m a)
      (aev e.base o (S0 e.state) w (S0 e.state + BitVec.ofNat 64 c)) :=
  ownOk_aev (S0_dist he A) fun p hp => Or.inl (frame_within he A hc hp)

theorem good_head (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
      (enterTrace e.base 1920 e.state.sp 144 ++ headTr e.base e.state) := by
  have d := S0_dist he A
  have fp : e.state.sp + (0 - BitVec.ofNat 64 144) = S0 e.state := (S0_eq' _).symm
  have pr0 := pr_frame he A (w := true) 0 (by omega)
  rw [BitVec.add_zero] at pr0
  have hR := range_fit he
  have hL := level_fit he
  apply good_of_own
  intro ev hev
  simp only [enterTrace, headTr, fp, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pairEvent (by simp) pr0
  · exact ownOk_plainEvent d
  · exact ownOk_pairEvent d (pr_frame he A 16 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 32 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 48 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 64 (by omega))
  · exact ownOk_pairEvent d (pr_frame he A 80 (by omega))
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_rd he A (N := a.range + 0) (by rw [← rR_add A 0]) (by omega)
      (fun p hp => Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))))
  · exact ownOk_rd he A (N := a.range + 8) (by rw [← rR_add A 8]) (by omega)
      (fun p hp => Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))))
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_rd he A (N := a.level + 8) (by rw [← rL_add A 8]) (by omega)
      (fun p hp => Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega)))
  · exact ownOk_pev d

end

end Ssz.ARM64.ssz_progressive_root
