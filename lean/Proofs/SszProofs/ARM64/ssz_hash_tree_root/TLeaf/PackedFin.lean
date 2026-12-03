import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.PackedRef
import SszProofs.ARM64.Copy32

/-!
The packed path of `ssz_level_leaf` from the CBNZ (5588) to its return: `out` zeroed,
the copy loop, LEAVE; its events, the contract result and the unchanged bytes.
The stretch writes only `out` (`Wp`).
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The bytes the packed path may change: `out`. -/
abbrev Wp (e : Env) (a : LevelLeaf.Args) : BitVec 64 → Prop :=
  Wl e.state (fun p => Ssz.ARM64.Within (BitVec.ofNat 64 a.out) 32 p) 0

/-- The facts at the end of a path, towards `leaf_finish`. -/
def PathOut (e : Env) (m : Bytes) (a : LevelLeaf.Args) (u fin : State) (evs : List Event) (n : Nat) : Prop :=
  Walk e.base e.sha (e.state.readReg64 (x 30)) u fin evs ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 ∧
    Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evs ∧ evs.length ≤ n ∧
    LevelLeaf.result m a Status.OK (fun p => fin.mem.read8 p) ∧
    ∀ p, ¬LevelLeaf.writable m a p → ¬stack e p → fin.mem.read8 p = m p

theorem ofs (N k : Nat) : BitVec.ofNat 64 N + BitVec.ofNat 64 k = BitVec.ofNat 64 (N + k) :=
  (BitVec.ofNat_add N k).symm

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem out_fit (he : LevelLeaf.entry m a) : a.out + 32 ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, h⟩, _⟩ := id he
  exact h

theorem out_w (he : LevelLeaf.entry m a) {p : BitVec 64} (h : Ssz.ARM64.Within (BitVec.ofNat 64 a.out) 32 p) :
    LevelLeaf.writable m a p := Or.inl ((within_nat_iff (out_fit he) p).mp h)

theorem notWp (he : LevelLeaf.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h : ¬Ssz.Layout.Within a.out 32 p) : ¬Wp e a p := by
  rintro (hw | ⟨h1, h2⟩)
  · exact h ((within_nat_iff (out_fit he) p).mp hw)
  · have := S0_toNat (room he A).1; omega

theorem out_byte (he : LevelLeaf.entry m a) {i : Nat} (hi : i < 32) :
    Ssz.ARM64.Within (BitVec.ofNat 64 a.out) 32 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 i) :=
  within_offset _ i 32 hi (by omega)

theorem out_canWrite (he : LevelLeaf.entry m a) (A : Adm e m a) {i : Nat} (hi : i < 32) :
    (s0 e.state).mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 i) 1 = true := by
  rw [m0_eq, enter_canWrite]; exact (A.writePerm _ (out_w he (out_byte he hi))).2

theorem pair_in {O p : BitVec 64} {c : Nat} (hc : c + 16 ≤ 32)
    (hp : Ssz.ARM64.Within (O + BitVec.ofNat 64 c) 8 p ∨ Ssz.ARM64.Within (O + BitVec.ofNat 64 c + 8#64) 8 p) :
    Ssz.ARM64.Within O 32 p := by
  rcases hp with hp | hp
  · exact within_shift_n hp (by omega) (by omega)
  · have e1 : O + BitVec.ofNat 64 c + 8#64 = O + BitVec.ofNat 64 (c + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e1] at hp
    exact within_shift_n hp (by omega) (by omega)

theorem level_in (he : LevelLeaf.entry m a) {k : Nat} (hk : k + 8 ≤ 96) {p : BitVec 64}
    (hp : Ssz.ARM64.Within (BitVec.ofNat 64 a.level + BitVec.ofNat 64 k) 8 p) : LevelLeaf.readable m a p := by
  have hF := level_fit he
  rw [ofs, within_nat_iff (by omega)] at hp
  exact Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))

/-- A packed leaf, from the CBNZ to the return. -/
theorem packed_path (he : LevelLeaf.entry m a) (A : Adm e m a) (hp : (LevelLeaf.L m a).mode = modePacked)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ fin evs, PathOut e m a u fin evs 182 := by
  have r := room he A
  have hO := out_fit he
  have hF := level_fit he
  obtain ⟨_, _, _, _, _, hIF, _, _, _, hOL, hOI, _, _, _, _, _⟩ := id he
  have cP : Ctx e.base e.sha (s0 e.state) F18 (Wp e a) u := c.widen (fun p hp => by
    rcases hp with h | h
    · exact h.elim
    · exact Or.inr h)
  have hm : u64At m a.level = 0 := hp
  have hv : (s0 e.state).mem.read64 (rL e.state + 0#64) = BitVec.ofNat 64 (u64At m (a.level + 0)) := by
    rw [show rL e.state + 0#64 = rL e.state + BitVec.ofNat 64 0 from rfl, rL_add A 0]
    exact level_val he A (by omega)
  have x9 : u.readReg64 (.gpr 9#5) = 0#64 := by rw [ho.x9, hv, Nat.add_zero, hm]
  obtain ⟨u1, s1, c1, j1⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) cP ho.pc (by decide) i5588 x9
  -- the reads before the loop
  have lvRd : ∀ k, k + 8 ≤ 64 → RdOk (s0 e.state) (Wp e a) (BitVec.ofNat 64 a.level + BitVec.ofNat 64 k) := by
    intro k hk
    rw [ofs]
    refine rdok0 A (by omega) (fun p hp => Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))) (fun p hp => notWp he A (fun hw => by
      unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart levelSize at hOL; omega))
  have ixRd : RdOk (s0 e.state) (Wp e a) (BitVec.ofNat 64 a.index + BitVec.ofNat 64 0) := by
    rw [ofs]
    refine rdok0 A (by unfold Fits at hIF; omega) (fun p hp => Or.inr (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hp ⊢; omega)))) (fun p hp => notWp he A (fun hw => by
      unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart at hOI; omega))
  obtain ⟨u2, s2, c2, pc2, m2, x10, x15, x13⟩ := pack_setup (ret := e.state.readReg64 (x 30))
    (L := BitVec.ofNat 64 a.level) (I := BitVec.ofNat 64 a.index) (O := BitVec.ofNat 64 a.out) c1 j1.pc
    (by rw [j1.regs, ho.x20]; exact reg1 A) (by rw [j1.regs, ho.x21]; exact reg2 A)
    (by rw [j1.regs, ho.x23]; exact reg4 A) (fun i hi => out_canWrite he A hi) (fun p hp => Or.inl hp)
    (lvRd 16 (by omega)) (lvRd 24 (by omega)) ixRd
  -- the values the code computed
  have vA : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.level + 16#64) = BitVec.ofNat 64 (LevelLeaf.L m a).a := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs]; exact level_val he A (by omega)
  have vB : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.level + 24#64) = BitVec.ofNat 64 (LevelLeaf.L m a).b := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ofs]; exact level_val he A (by omega)
  have vI : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.index + 0#64) = BitVec.ofNat 64 (LevelLeaf.idx m a) := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofs, Nat.add_zero]
    exact rd0 he A (by unfold Fits at hIF; omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl hp))))
  obtain ⟨cs1, cs2⟩ := copy_src m a he hp
  have bLt : (LevelLeaf.L m a).b < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 24)
  generalize hN : packedCopyCount (LevelLeaf.L m a) (LevelLeaf.idx m a) = N at cs2
  have N32 : N ≤ 32 := hN ▸ cnt_le _ _
  generalize hS : (LevelLeaf.L m a).a + 32 * LevelLeaf.idx m a = Sn at cs2
  have srcE : ∀ i, BitVec.ofNat 64 Sn + BitVec.ofNat 64 i = BitVec.ofNat 64 (Sn + i) := fun i => ofs _ _
  obtain ⟨f, evsL, sL, cf, fpc, fmem, flen, fev⟩ := copy_loop (ret := e.state.readReg64 (x 30))
    (zeroMem u1.mem (BitVec.ofNat 64 a.out)) (BitVec.ofNat 64 Sn) (BitVec.ofNat 64 a.out) N (by omega)
    (fun i hi => by
      rw [srcE, m0_eq]
      exact enter_canRead _ _ _ _ 1 (A.readPerm _ (Or.inr (Or.inr (Or.inr ((cs2 i hi).2))))))
    (fun i hi => out_canWrite he A (by omega)) (fun i hi => Or.inl (out_byte he (by omega)))
    N 0 u2 (by omega) c2 pc2
    (by rw [x10, vA, vI, src_eq _ _ (by omega), hS]; bv_omega)
    (by rw [x15]; bv_omega)
    (by rw [x13, vB, vI, cnt_eq _ _ bLt cs1, ← hN]; unfold packedCopyCount; rfl)
    (by rw [m2]; rfl)
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A (frame_notW he A (Wc := fun p => Ssz.ARM64.Within
    (BitVec.ofNat 64 a.out) 32 p) (fun p hp => notStack A (Or.inr (out_w he hp))) 0) cf fpc
  have d := S0_dist he A
  have finKeep : ∀ p, ¬Ssz.Layout.Within a.out 32 p → ¬stack e p → fin.mem.read8 p = m p := by
    intro p h hs
    rw [finMem, cf.same p (notWp he A h), m0_byte he A hs]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hVO, _⟩ := id he
  refine ⟨fin, _, (s1.trans (s2.trans sL)).walk wT, rt, x0, ?_, ?_, ?_, ?_⟩
  · have g1 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        [pev e.base 5588 (S0 e.state)] :=
      good_of_own fun ev hev => by simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev d
    have g2 : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a)
        (packTr e.base (S0 e.state) (BitVec.ofNat 64 a.level) (BitVec.ofNat 64 a.index) (BitVec.ofNat 64 a.out)) := by
      apply good_of_own
      intro ev hev
      simp only [packTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ownOk_pair d (fun p hp => Or.inr (Or.inr ⟨fun _ => out_w he (pair_in (c := 0) (by omega) hp),
          fun h => (by cases h)⟩))
      · exact ownOk_pair d (fun p hp => Or.inr (Or.inr ⟨fun _ => out_w he (pair_in (c := 16) (by omega) hp),
          fun h => (by cases h)⟩))
      · exact ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun h => (by cases h),
          fun _ => Or.inl (level_in he (k := 16) (by omega) hp)⟩))
      · exact ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun h => (by cases h),
          fun _ => Or.inl (level_in he (k := 24) (by omega) hp)⟩))
      · refine ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun h => (by cases h), fun _ => Or.inl ?_⟩))
        have hp' : Ssz.ARM64.Within (BitVec.ofNat 64 a.index + BitVec.ofNat 64 0) 8 p := hp
        rw [ofs, Nat.add_zero, within_nat_iff (by unfold Fits at hIF; omega)] at hp'
        exact Or.inr (Or.inr (Or.inl hp'))
      all_goals exact ownOk_pev d
    have gL : Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evsL := by
      apply good_of_own
      intro ev hev
      obtain ⟨h1, h2, h3⟩ := fev ev hev
      refine ⟨h1, by rw [h2]; exact d, fun acc hacc p hpa => ?_⟩
      obtain ⟨i, hi, hacc'⟩ := h3 acc hacc
      rcases hacc' with rfl | rfl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        obtain ⟨j, hj, rfl⟩ := hpa
        have j0 : j = 0 := by omega
        subst j0
        refine Or.inr (Or.inr ⟨fun h => (by cases h), fun _ => Or.inl ?_⟩)
        rw [srcE, ofs, Nat.add_zero]
        exact Or.inr (Or.inr (Or.inr (cs2 i hi).2))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        obtain ⟨j, hj, rfl⟩ := hpa
        have j0 : j = 0 := by omega
        subst j0
        refine Or.inr (Or.inr ⟨fun _ => ?_, fun h => (by cases h)⟩)
        rw [ofs, ofs, Nat.add_zero, ← ofs]
        exact out_w he (out_byte he (by omega))
    exact (g1.append (g2.append gL)).append (good_tail he A)
  · simp only [List.length_append, List.length_cons, List.length_nil, packTr, leaveTrace, flen]
    omega
  · have bytes : ∀ t, t < 32 → byteAt (fun p => fin.mem.read8 p) (a.out + t) =
        if t < N then byteAt m (Sn + t) else 0 := by
      intro t ht
      unfold byteAt
      simp only [addr]
      have rd := copyB_read (zeroMem u1.mem (BitVec.ofNat 64 a.out)) Sn a.out N (fun i hi => (cs2 i hi).1)
        (by omega) (fun i hi h => hVO _ (cs2 i hi).2 (by
          unfold Ssz.Layout.Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cs2 i hi).1]; omega))
        (BitVec.ofNat 64 (a.out + t))
      rw [finMem, fmem, rd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases tn : t < N
      · rw [if_pos ⟨by omega, by omega⟩, if_pos tn, show Sn + (a.out + t - a.out) = Sn + t by omega]
        have nso : ¬Ssz.ARM64.Within (BitVec.ofNat 64 a.out) 32 (BitVec.ofNat 64 (Sn + t)) := fun hw =>
          hVO _ (cs2 t tn).2 ((within_nat_iff hO _).mp hw)
        rw [zeroMem_out _ _ _ nso, j1.mem, ho.mem,
          m0_byte he A (notStack A (Or.inl (Or.inr (Or.inr (Or.inr (cs2 t tn).2)))))]
      · rw [if_neg (by omega), if_neg tn]
        have z := zeroMem_in u1.mem (BitVec.ofNat 64 a.out) t ht
        rw [ofs] at z
        exact z
    have key : rootAt (fun p => fin.mem.read8 p) a.out =
        packedLeafWalk m (LevelLeaf.L m a) (LevelLeaf.idx m a) := by
      unfold rootAt bytesAt packedLeafWalk
      rw [hN, hS]
      rw [List.map_congr_left (fun t ht => bytes t (List.mem_range.mp ht))]
    have wf : ∀ k, k + 8 ≤ 96 → u64At (fun p => fin.mem.read8 p) (a.level + k) = u64At m (a.level + k) := by
      intro k hk
      apply Ssz.Proofs.Reference.Frame.u64At_same
      intro i hi
      have hpn : (addr (a.level + k + i)).toNat = a.level + k + i := by
        unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hl : Ssz.Layout.Within a.level levelSize (addr (a.level + k + i)) := by
        unfold Ssz.Layout.Within; rw [hpn]; unfold levelSize; omega
      refine finKeep _ (fun hw => ?_) (notStack A (Or.inl (Or.inr (Or.inl hl))))
      unfold Ssz.Layout.Within at hw; rw [hpn] at hw; unfold Ssz.Layout.Apart levelSize at hOL; omega
    unfold LevelLeaf.result
    dsimp only
    rw [if_pos hp]
    refine ⟨rfl, ?_, ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 64), wf 64 (by omega)⟩,
      ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 72), wf 72 (by omega)⟩, fun h => absurd hp h⟩
    unfold leafRoot
    rw [if_pos hp, ← Ssz.Proofs.Reference.LevelWalk.packedLeafWalk_eq]
    exact key
  · intro p hw hs
    exact finKeep p (fun h => hw (Or.inl h)) hs

end

end Ssz.ARM64.ssz_level_leaf.T
