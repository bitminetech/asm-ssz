import SszProofs.ARM64.ssz_level_leaf.ChildA

/-!
The child path of `ssz_level_leaf` between its two calls (1128 to 1156): X25 :=
work + 104, the child work's size word := work.size − 104, the arguments of
`ssz_level_root`.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- A write of 8 bytes at `A` keeps a range it does not meet. -/
theorem same_w64 (M : Arm64.Memory) (A v : BitVec 64) (N n : Nat) (hN : N + n ≤ 2 ^ 64)
    (hA8 : A.toNat + 8 ≤ 2 ^ 64) (hd : N + n ≤ A.toNat ∨ A.toNat + 8 ≤ N) :
    SameBytes (fun p => M.read8 p) (fun p => (M.write64 A v).read8 p) N n := by
  intro i hi
  apply read8_write64_out
  intro hw
  have hA := A.isLt
  have p64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [Ssz.ARM64.Within, BitVec.toNat_sub, addr, BitVec.toNat_ofNat, p64] at hw hA hN hd hA8
  rw [Nat.mod_eq_of_lt (a := N + i) (by omega)] at hw
  omega

theorem holdsU64_same {m m' : Bytes} {N v : Nat} (h : SameBytes m m' N 8) (H : HoldsU64 m N v) : HoldsU64 m' N v :=
  ⟨H.1, by rw [u64At_same h]; exact H.2⟩

theorem holdsLevel_same {m m' : Bytes} {N : Nat} {l : Level} (h : SameBytes m m' N 80) (H : HoldsLevel m N l) :
    HoldsLevel m' N l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have s : ∀ k, k + 8 ≤ 80 → SameBytes m m' (N + k) 8 := fun k hk => sb_sub h (by omega) (by omega)
  have s0 : SameBytes m m' N 8 := sb_sub h (by omega) (by omega)
  exact ⟨holdsU64_same s0 h0, holdsU64_same (s 8 (by omega)) h1, holdsU64_same (s 16 (by omega)) h2,
    holdsU64_same (s 24 (by omega)) h3, holdsU64_same (s 32 (by omega)) h4, holdsU64_same (s 40 (by omega)) h5,
    holdsU64_same (s 48 (by omega)) h6, holdsU64_same (s 56 (by omega)) h7, holdsU64_same (s 64 (by omega)) h8,
    holdsU64_same (s 72 (by omega)) h9⟩

/-- The facts at the second BL. -/
structure MidOut (e : Env) (m : Bytes) (a : LevelLeaf.Args) (t : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 1160
  x0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx
  x1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (leafChildLevelAt a.work)
  x2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (leafChildWorkAt a.work)
  x3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out
  kept : ∀ p, ¬Ssz.Layout.Within a.work (workSize m a.work) p → ¬walkBytes a.level p → ¬stack e p →
    t.mem.read8 p = m p
  child : HoldsLevel (fun p => t.mem.read8 p) (leafChildLevelAt a.work)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).1
  cwork : HoldsU64 (fun p => t.mem.read8 p) (leafChildWorkAt a.work) (leafChildWorkSize (workSize m a.work))
  w64 : HoldsU64 (fun p => t.mem.read8 p) (a.level + 64)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.1
  w72 : HoldsU64 (fun p => t.mem.read8 p) (a.level + 72)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.2
  wsz : u64At (fun p => t.mem.read8 p) a.work = workSize m a.work

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

/-- The child slot of a leaf that is not packed and not a gap is valid. -/
theorem child_valid (he : LevelLeaf.entry m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false) :
    SlotValid (descriptorAt m a.desc) m (LeafCall.childOf m a).1 (LeafCall.childOf m a).2 := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := id he
  by_cases hmp : (LevelLeaf.L m a).mode = modePositions
  · obtain ⟨f, hf⟩ := Ssz.Proofs.Reference.ChildSlot.positionField_of_not_gap (descriptorAt m a.desc)
      (LevelLeaf.L m a) (LevelLeaf.idx m a) hmp hg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := Ssz.Proofs.Reference.ChildPositions.pos_record m a.desc a.node
      a.slot _ _ f hv hL hmp hf
    have h := Ssz.Proofs.Reference.ChildSlot.childSlot_pos (descriptorAt m a.desc) m (LevelLeaf.L m a)
      (LevelLeaf.idx m a) hmp f hf
    show SlotValid _ _ (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (LevelLeaf.L m a)
      (LevelLeaf.idx m a)).1 (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (LevelLeaf.L m a)
      (LevelLeaf.idx m a)).2
    rw [h]; exact hs
  · exact (Ssz.Proofs.Reference.ChildMain.child_slot m a.desc a.node a.slot _ _ hv hL hmode hmp hk).2.1

/-- The work facts of the child path. -/
theorem work_big (he : LevelLeaf.entry m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false) :
    176 ≤ workSize m a.work ∧ a.work + workSize m a.work < 2 ^ 64 := by
  obtain ⟨_, e2, _, _, wE, wF⟩ := LeafCall.work_facts he hmode
  have wN := LeafCall.work_need he hmode hg
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := id he
  have hcv := child_valid he hmode hg
  have own := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc (LeafCall.childOf m a).1 hv hcv.1
  unfold Ssz.Reference.subtreeOwnBytes at own
  have hw := (leaf_shaWork he).2 hmode
  have wN' : workNeed (descriptorAt m a.desc) (LeafCall.childOf m a).1 ≤ leafChildWorkSize (workSize m a.work) := wN
  unfold leafChildWorkSize levelSize at wN'
  omega

/-- The facts after the call of `ssz_child_level` and the untaken CBNZ (1124) at a leaf that is not a gap. -/
structure ClOk (e : Env) (m : Bytes) (a : LevelLeaf.Args) (f : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 1128
  x19 : f.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x22 : f.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.work
  x23 : f.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out
  x24 : f.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (leafChildLevelAt a.work)
  child : HoldsLevel (fun p => f.mem.read8 p) (leafChildLevelAt a.work)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).1
  w64 : HoldsU64 (fun p => f.mem.read8 p) (a.level + 64)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.1
  w72 : HoldsU64 (fun p => f.mem.read8 p) (a.level + 72)
    (childLevel (LevelLeaf.D m a) m (LevelLeaf.L m a) (LevelLeaf.idx m a)).2.2
  kept : ∀ p, ¬(Ssz.Layout.Within (leafChildLevelAt a.work) levelSize p ∨ walkBytes a.level p) → ¬stack e p →
    f.mem.read8 p = m p

theorem cl_ok (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false)
    {f : State} {evs0 : List Event} (co : ClOut e m a f evs0) :
    ∃ f0, Seg e.base e.sha (e.state.readReg64 (x 30)) f f0 [pev e.base 1124 (S0 e.state)] ∧ ClOk e m a f0 := by
  obtain ⟨f0, s0', c0', j0⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) co.ctx co.pc (by decide) i1124
    (co.okX hg)
  refine ⟨f0, s0', ⟨c0', j0.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [j0.regs]; exact co.x19
  · rw [j0.regs]; exact co.x22
  · rw [j0.regs]; exact co.x23
  · rw [j0.regs]; exact co.x24
  · have := co.child hg; rw [show (fun p => f0.mem.read8 p) = fun p => f.mem.read8 p by rw [j0.mem]]; exact this
  · rw [show (fun p => f0.mem.read8 p) = fun p => f.mem.read8 p by rw [j0.mem]]; exact co.w64
  · rw [show (fun p => f0.mem.read8 p) = fun p => f.mem.read8 p by rw [j0.mem]]; exact co.w72
  · intro p h1 h2; rw [j0.mem]; exact co.kept p h1 h2

theorem child_mid (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false)
    {f : State} (co : ClOk e m a f) :
    ∃ t evs, Seg e.base e.sha (e.state.readReg64 (x 30)) f t evs ∧ evs.length = 8 ∧
      Good e (LevelLeaf.readable m a) (LevelLeaf.writable m a) names (Bnd m a) evs ∧ MidOut e m a t := by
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
  refine ⟨t, _, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))), rfl, ?_,
    ⟨c8, r8.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply good_of_own
    intro ev hev
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ownOk_pev d
    · refine ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun h => (by cases h), fun _ => Or.inr (wW p ?_)⟩))
      rw [r1.other _ (by decide), co.x22, hA0, within_nat_iff (by omega)] at hp
      unfold Ssz.Layout.Within at hp ⊢; omega
    · exact ownOk_pev d
    · refine ownOk_aev d (fun p hp => Or.inr (Or.inr ⟨fun _ => wW p ?_, fun h => (by cases h)⟩))
      rw [x25', hW0] at hp
      exact wIn p hp
    all_goals exact ownOk_pev d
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
