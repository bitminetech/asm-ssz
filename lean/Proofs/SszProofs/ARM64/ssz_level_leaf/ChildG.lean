import SszProofs.ARM64.ssz_level_leaf.ChildB

/-!
The gap path of `ssz_level_leaf`: `ssz_child_level` returned `SSZ_PATH_INTO_GAP`, the CBNZ
(1124) jumps to 1168, the two STPs write 32 zero bytes to `out`, then the common tail (1176).
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem gap_path (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true)
    {f : State} {evs0 : List Event} (co : ClOut e m a f evs0) :
    ∃ fin evs, PathOut e m a f fin evs 12 := by
  have r := room he A
  have hO := out_fit he
  obtain ⟨_, _, _, _, _, _, _, hW, _, hOL, _⟩ := id he
  obtain ⟨_, hWO, _⟩ := hW hmode
  have x0ne := co.gapX hg
  obtain ⟨u1, s1, c1, j1⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1168) co.ctx co.pc
    (by decide) i1124 (by decide) x0ne
  have x23 : u1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out := by rw [j1.regs, co.x23]
  have wr : ∀ c' : Nat, c' + 8 ≤ 32 → u1.mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c') 8 = true := by
    intro c' hc
    exact canWrite_range u1.mem _ 32 c' 8 hc (fun k hk => by
      rw [(c1.keep _).2]; exact out_canWrite he A hk)
  have reg8 : ∀ c' : Nat, c' + 16 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c') 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c' + 8#64) 8 p → Wall e m a p := fun c' hc p hp =>
    Or.inl (out_w he (pair_in (c := c') hc hp))
  have e0 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 0 = BitVec.ofNat 64 a.out + 0#64 := rfl
  have e8 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 8 = BitVec.ofNat 64 a.out + 0#64 + 8#64 := by bv_omega
  have e16 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 16 = BitVec.ofNat 64 a.out + 16#64 := rfl
  have e24 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 24 = BitVec.ofNat 64 a.out + 16#64 + 8#64 := by bv_omega
  have r0 := reg8 0 (by omega)
  have r16 := reg8 16 (by omega)
  rw [e0] at r0
  rw [e16] at r16
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := step_stp (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1168 rfl
    (by rw [x23, ← e0]; exact wr 0 (by omega)) (by rw [x23, ← e8]; exact wr 8 (by omega)) (by rw [x23]; exact r0)
  have x23' : u2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out := by rw [g2, x23]
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := step_stp (ret := e.state.readReg64 (x 30)) c2 pc2 (by decide) i1172 rfl
    (by rw [x23', m2, canWrite_write64, canWrite_write64, ← e16]; exact wr 16 (by omega))
    (by rw [x23', m2, canWrite_write64, canWrite_write64, ← e24]; exact wr 24 (by omega)) (by rw [x23']; exact r16)
  have mem3 : u3.mem = zeroMem f.mem (BitVec.ofNat 64 a.out) := by
    rw [m3, m2, x23', x23, j1.mem]; rfl
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A
    (frame_notW he A (Wc := LevelLeaf.writable m a) (fun p hp => notStack A (Or.inr hp)) (Bnd m a)) c3 pc3
  have fk : ∀ p, ¬Ssz.Layout.Within a.out 32 p → fin.mem.read8 p = f.mem.read8 p := by
    intro p h
    rw [finMem, mem3]
    exact zeroMem_out _ _ _ (fun hw => h ((within_nat_iff hO p).mp hw))
  obtain ⟨c0, e2, _, _, wE, wF⟩ := LeafCall.work_facts he hmode
  have big : 104 ≤ workSize m a.work := by
    unfold leafChildLevelAt leafChildWorkAt levelSize at e2
    unfold leafChildWorkAt leafChildWorkSize levelSize at wE; omega
  obtain ⟨_, hWO, hWL, _⟩ := hW hmode
  have fkept : ∀ p, ¬LevelLeaf.writable m a p → ¬stack e p → fin.mem.read8 p = m p := by
    intro p hw hs
    rw [fk p (fun h => hw (Or.inl h)), co.kept p ?_ hs]
    rintro (h | h)
    · apply hw; right; left; refine ⟨hmode, ?_⟩
      unfold leafChildLevelAt at h; unfold Ssz.Layout.Within at h ⊢; unfold levelSize at h; omega
    · exact hw (Or.inr (Or.inr (Or.inl h)))
  have sb : ∀ N, N + 8 ≤ a.level + levelSize → a.level ≤ N → SameBytes (fun p => f.mem.read8 p) (fun p => fin.mem.read8 p) N 8 := by
    intro N h1 h2 i hi
    have hpn : (addr (N + i)).toNat = N + i := by
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold levelSize at h1; have := level_fit he; omega)]
    refine fk _ (fun hw => ?_)
    unfold Ssz.Layout.Within at hw; rw [hpn] at hw; unfold Ssz.Layout.Apart levelSize at hOL; unfold levelSize at h1; omega
  have fword : ∀ i, i < 8 → fin.mem.read8 (addr (a.work + i)) = m (addr (a.work + i)) := by
    intro i hi
    have hpn : (addr (a.work + i)).toNat = a.work + i := by
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw : Ssz.Layout.Within a.work (workSize m a.work) (addr (a.work + i)) := by
      unfold Ssz.Layout.Within; rw [hpn]; omega
    rw [fk _ (fun h => by
      unfold Ssz.Layout.Within at h; rw [hpn] at h; unfold Ssz.Layout.Apart at hWO; omega)]
    refine co.kept _ (fun h => ?_) (notStack A (Or.inr (Or.inr (Or.inl ⟨hmode, hw⟩))) )
    rcases h with h | h
    · unfold Ssz.Layout.Within at h; rw [hpn] at h; unfold leafChildLevelAt at h; omega
    · unfold walkBytes Ssz.Layout.Within at h; rw [hpn] at h
      unfold Ssz.Layout.Apart levelSize at hWL; omega
  have wsz : workSize (fun p => fin.mem.read8 p) a.work = workSize m a.work := by
    show u64At _ _ = u64At m a.work
    apply u64At_same
    intro i hi
    exact fword i hi
  have bytes : ∀ t, t < 32 → byteAt (fun p => fin.mem.read8 p) (a.out + t) = 0 := by
    intro t ht
    unfold byteAt
    have z := zeroMem_in f.mem (BitVec.ofNat 64 a.out) t ht
    rw [ofs] at z
    simp only [addr]
    rw [finMem, mem3]; exact z
  have d := S0_dist he A
  refine ⟨fin, _, (s1.trans (s2.trans s3)).walk wT, rt, x0, ?_, ?_, ?_, fkept⟩
  · have g1 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [pev e.base 1124 (S0 e.state)] :=
      good_of_own fun ev hev => by simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev d
    have g2 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [pairEv e.base 1168 (S0 e.state) true (u1.readReg64 (.gpr 23#5) + 0#64),
         pairEv e.base 1172 (S0 e.state) true (u2.readReg64 (.gpr 23#5) + 16#64)] := by
      rw [x23, x23']
      apply good_of_own
      intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl
      · exact ownOk_pairEvent d (fun p hp => Or.inr (Or.inr ⟨fun _ => out_w he (pair_in (c := 0) (by omega) hp), fun h => (by cases h)⟩))
      · exact ownOk_pairEvent d (fun p hp => Or.inr (Or.inr ⟨fun _ => out_w he (pair_in (c := 16) (by omega) hp),
          fun h => (by cases h)⟩))
    exact (g1.append g2).append (good_tail he A)
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · unfold LevelLeaf.result
    dsimp only
    rw [if_neg hmode]
    refine ⟨rfl, ?_, holdsU64_same (sb _ (by unfold levelSize; omega) (by omega)) co.w64,
      holdsU64_same (sb _ (by unfold levelSize; omega) (by omega)) co.w72, fun _ => wsz⟩
    rw [leafRoot_of_gap _ _ _ _ _ hmode hg]
    unfold rootAt bytesAt zeroNode
    rw [List.map_congr_left (fun t ht => bytes t (List.mem_range.mp ht))]

    rw [List.map_const', List.length_range]; rfl

end

end Ssz.ARM64.ssz_level_leaf
