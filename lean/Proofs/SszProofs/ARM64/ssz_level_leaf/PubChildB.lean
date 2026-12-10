import SszProofs.ARM64.ssz_level_leaf.ChildB

/-!
`child_mid_x`: `child_mid` of `ssz_level_leaf` with its exact events `midTr` (a
function of the base, `S0` and `work`), for the two-run proof. A copy of `child_mid`.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The events between the two calls. -/
def midTr (base S Wk C : BitVec 64) : List Event :=
  [pev base 1128 S, aev base 1132 S false (Wk + 0#64), pev base 1136 S, aev base 1140 S true (C + 0#64),
   pev base 1144 S, pev base 1148 S, pev base 1152 S, pev base 1156 S]

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem child_mid_x (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false)
    {f : State} (co : ClOk e m a f) :
    ∃ t, Seg e.base e.sha (e.state.readReg64 (x 30)) f t
        (midTr e.base (S0 e.state) (BitVec.ofNat 64 a.work) (BitVec.ofNat 64 (leafChildWorkAt a.work))) ∧
      MidOut e m a t := by
  have r := room he A
  have d := S0_dist he A
  obtain ⟨big, wend⟩ := work_big he hmode hg
  obtain ⟨_, _, _, hLF, _, _, _, hW, _⟩ := id he
  obtain ⟨_, _, hWL, _⟩ := hW hmode
  generalize hsz : workSize m a.work = sz at big wend hWL
  have wsz0 : u64At m a.work = sz := hsz
  have hF := level_fit he
  -- the bytes of `work` are writable
  have wW : ∀ p, Ssz.Layout.Within a.work sz p → LevelLeaf.writable m a p := fun p hp =>
    Or.inr (Or.inl ⟨hmode, by rw [hsz]; exact hp⟩)
  have wNS : ∀ p, Ssz.Layout.Within a.work sz p → ¬stack e p := fun p hp => notStack A (Or.inr (wW p hp))
  have wbyte : ∀ k, k < sz → Ssz.Layout.Within a.work sz (BitVec.ofNat 64 a.work + BitVec.ofNat 64 k) :=
    fun k hk => within_offset_nat (by omega) hk
  obtain ⟨f1, s1, c1, r1⟩ := step_addi (ret := e.state.readReg64 (x 30)) co.ctx co.pc (by decide) i1128 (by decide)
    (by decide)
  have x25 : f1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (leafChildWorkAt a.work) := by
    rw [r1.val, co.x24]
    show _ + BitVec.ofNat 64 96 = _
    rw [ofs]; rfl
  -- the work's size word
  have hA0 : BitVec.ofNat 64 a.work + 0#64 = BitVec.ofNat 64 a.work := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofs, Nat.add_zero]
  have canR : f1.mem.canRead (f1.readReg64 (.gpr 22#5) + 0#64) 8 = true := by
    rw [r1.other _ (by decide), co.x22, hA0]
    apply caller_read_of_bytes
    intro i hi
    rw [r1.mem]
    apply (co.ctx.keep _).1
    rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.writePerm _ (wW _ (wbyte i (by omega)))).1
  obtain ⟨f2, s2, c2, r2⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c1 r1.pc (by decide) i1132 (by decide)
    (by decide) canR
  have fword : ∀ i, i < 8 → f.mem.read8 (BitVec.ofNat 64 a.work + BitVec.ofNat 64 i) =
      e.state.mem.read8 (BitVec.ofNat 64 a.work + BitVec.ofNat 64 i) := by
    intro i hi
    have hw := wbyte i (by omega)
    rw [A.memory]
    refine co.kept _ (fun h => ?_) (wNS _ hw)
    rcases h with h | h
    · unfold Ssz.Layout.Within at h hw; unfold leafChildLevelAt at h
      rw [ofs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · unfold walkBytes Ssz.Layout.Within at h; unfold Ssz.Layout.Within at hw
      unfold Ssz.Layout.Apart levelSize at hWL; omega
  have v9 : f2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 sz := by
    rw [r2.val, r1.other _ (by decide), co.x22, hA0, r1.mem, read64_congr fword,
      read64_u64At m _ A.memory, wsz0]
  obtain ⟨f3, s3, c3, r3⟩ := step_subi (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1136 (by decide)
    (by decide)
  have v9' : f3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (leafChildWorkSize sz) := by
    rw [r3.val, v9]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth, leafChildWorkSize, levelSize]
    omega
  have x25' : f3.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (leafChildWorkAt a.work) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), x25]
  have hW0 : BitVec.ofNat 64 (leafChildWorkAt a.work) + 0#64 = BitVec.ofNat 64 a.work + BitVec.ofNat 64 104 := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofs, ofs]; rfl
  have canW : f3.mem.canWrite (f3.readReg64 (.gpr 25#5) + 0#64) 8 = true := by
    rw [x25', hW0]
    apply canWrite_range f3.mem _ sz 104 8 (by omega)
    intro k hk
    rw [r3.mem, r2.mem, r1.mem, (co.ctx.keep _).2, m0_eq, enter_canWrite]
    exact (A.writePerm _ (wW _ (wbyte k hk))).2
  have wIn : ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 a.work + BitVec.ofNat 64 104) 8 p →
      Ssz.Layout.Within a.work sz p := by
    intro p hp
    rw [ofs, within_nat_iff (by omega)] at hp
    unfold Ssz.Layout.Within at hp ⊢; omega
  obtain ⟨f4, s4, c4, pc4, m4, g4, _⟩ := step_str (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1140 canW
    (fun p hp => by rw [x25', hW0] at hp; exact Or.inl (wW p (wIn p hp)))
  obtain ⟨f5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 pc4 (by decide) i1144 (by decide) (by decide)
  obtain ⟨f6, s6, c6, r6⟩ := step_mov (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1148 (by decide) (by decide)
  obtain ⟨f7, s7, c7, r7⟩ := step_mov (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1152 (by decide) (by decide)
  obtain ⟨t, s8, c8, r8⟩ := step_mov (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1156 (by decide) (by decide)
  have g4' : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 25#5 → f4.readReg64 (.gpr j) = f.readReg64 (.gpr j) := fun j h9 h25 => by
    rw [g4, r3.other _ h9, r2.other _ h9, r1.other _ h25]
  have tmem : t.mem = f.mem.write64 (BitVec.ofNat 64 a.work + BitVec.ofNat 64 104)
      (BitVec.ofNat 64 (leafChildWorkSize sz)) := by
    rw [r8.mem, r7.mem, r6.mem, r5.mem, m4, x25', hW0, v9', r3.mem, r2.mem, r1.mem]
  have Ae : (BitVec.ofNat 64 a.work + BitVec.ofNat 64 104).toNat = a.work + 104 := by
    rw [ofs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have same : ∀ N n, N + n ≤ 2 ^ 64 → (N + n ≤ a.work + 104 ∨ a.work + 112 ≤ N) →
      SameBytes (fun p => f.mem.read8 p) (fun p => t.mem.read8 p) N n := by
    intro N n h1 h2
    rw [tmem]
    exact same_w64 _ _ _ N n h1 (by rw [Ae]; omega) (by rw [Ae]; omega)
  have x22 : f1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.work := by rw [r1.other _ (by decide), co.x22]
  refine ⟨t, ?_, ⟨c8, r8.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
    rw [x22, x25'] at h
    simp only [List.cons_append, List.nil_append] at h
    exact h
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val,
      g4' _ (by decide) (by decide), co.x19]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.val, r5.other _ (by decide),
      g4' _ (by decide) (by decide), co.x24]
  · rw [r8.other _ (by decide), r7.val, r6.other _ (by decide), r5.other _ (by decide), g4, x25']
  · rw [r8.val, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      g4' _ (by decide) (by decide), co.x23]
  · intro p h1 h2 hs
    rw [hsz] at h1
    rw [tmem, read8_write64_out _ _ _ _ (fun hw => h1 (wIn p hw))]
    refine co.kept p (fun h => ?_) hs
    rcases h with h | h
    · apply h1; unfold Ssz.Layout.Within at h ⊢; unfold leafChildLevelAt levelSize at h; omega
    · exact h2 h
  · have := co.child
    exact holdsLevel_same (same _ 80 (by unfold leafChildLevelAt; omega)
      (Or.inl (by unfold leafChildLevelAt; omega))) this
  · rw [hsz]
    refine ⟨by unfold leafChildWorkSize; omega, ?_⟩
    rw [u64At_read64 _ t.mem (fun _ => rfl), tmem]
    have ea : BitVec.ofNat 64 (leafChildWorkAt a.work) = BitVec.ofNat 64 a.work + BitVec.ofNat 64 104 := by
      rw [ofs]; rfl
    rw [ea, read64_write64_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold leafChildWorkSize; omega)]
  · exact holdsU64_same (same _ 8 (by omega) (by
      unfold Ssz.Layout.Apart levelSize at hWL; omega)) co.w64
  · exact holdsU64_same (same _ 8 (by omega) (by
      unfold Ssz.Layout.Apart levelSize at hWL; omega)) co.w72
  · rw [hsz]
    have hs := same a.work 8 (by omega) (Or.inl (by omega))
    rw [u64At_same hs]
    rw [← wsz0]
    apply u64At_same
    intro i hi
    have hw := wbyte i (by omega)
    show f.mem.read8 _ = m _
    have e1 : addr (a.work + i) = BitVec.ofNat 64 a.work + BitVec.ofNat 64 i := (ofs _ _).symm
    rw [e1, fword i hi, A.memory]

end

end Ssz.ARM64.ssz_level_leaf
