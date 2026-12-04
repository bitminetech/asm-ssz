import SszProofs.ARM64.ssz_level_leaf.PackedFin

/-!
The packed path of `ssz_level_leaf` with its exact events, for the two-run proof:
`copy_loop_x` (the copy loop's events `loopTr`, a function of the source, target
and trip count) and `packed_x` (the walk from the CBNZ to the return, events
`pkTr`, a function of the base, `S0`, the arguments, `level.a + 32 × index` and the
copy count).
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The events of the copy loop from turn `k` with `r` turns left. -/
def loopTr (base Sp S O : BitVec 64) : Nat → Nat → List Event
  | _, 0 => [pev base 5640 Sp]
  | k, r + 1 => pev base 5640 Sp :: bev base 5644 Sp false (S + BitVec.ofNat 64 k) 1 ::
      bev base 5648 Sp true (O + BitVec.ofNat 64 k) 1 :: pev base 5652 Sp :: pev base 5656 Sp ::
      loopTr base Sp S O (k + 1) r

/-- The events of the packed path from the CBNZ to the return. -/
def pkTr (base S L I O Src : BitVec 64) (N : Nat) : List Event :=
  pev base 5588 S :: (packTr base S L I O ++ (loopTr base S Src O 0 N ++
    (pev base 5720 S :: leaveTrace base 5724 S 96)))

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem copy_loop_x (M : Arm64.Memory) (S O : BitVec 64) (N : Nat) (hN : N < 2 ^ 63)
    (rd : ∀ i, i < N → s.mem.canRead (S + BitVec.ofNat 64 i) 1 = true)
    (wr : ∀ i, i < N → s.mem.canWrite (O + BitVec.ofNat 64 i) 1 = true)
    (inW : ∀ i, i < N → W (O + BitVec.ofNat 64 i)) :
    ∀ r k (t : State), k + r = N → Ctx base sha s F18 W t → t.pc = base + BitVec.ofNat 64 5640 →
      t.readReg64 (.gpr 10#5) = S + BitVec.ofNat 64 k → t.readReg64 (.gpr 15#5) = O + BitVec.ofNat 64 k →
      t.readReg64 (.gpr 13#5) = BitVec.ofNat 64 r → t.mem = copyB M S O k →
      ∃ fin, Seg base sha ret t fin (loopTr base s.sp S O k r) ∧ Ctx base sha s F18 W fin ∧
        fin.pc = base + BitVec.ofNat 64 5720 := by
  intro r
  induction r with
  | zero =>
    intro k t hk c pc _ _ x13 mem
    obtain ⟨u, sg, cu, j⟩ := step_cbz_taken (ret := ret) (d := 5720) c pc (by decide) i5640 (by decide)
      (by rw [x13])
    exact ⟨u, sg, cu, j.pc⟩
  | succ r ih =>
    intro k t hk c pc x10 x15 x13 mem
    have nz : t.readReg64 (.gpr 13#5) ≠ 0#64 := by
      rw [x13]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i5640 nz
    have r1 : u1.readReg64 (.gpr 10#5) = S + BitVec.ofNat 64 k := by rw [j1.regs, x10]
    have rk : u1.mem.canRead (u1.readReg64 (.gpr 10#5)) 1 = true := by
      rw [r1]; exact (c1.keep _).1 (rd k (by omega))
    obtain ⟨u2, s2, c2, m2, o2⟩ := step_ldrb_post (ret := ret) c1 j1.pc (by decide) i5644 (by decide) (by decide)
      (by decide) (by decide) (by decide) rk
    have r15 : u2.readReg64 (.gpr 15#5) = O + BitVec.ofNat 64 k := by
      rw [o2.other _ (by decide) (by decide), j1.regs, x15]
    have wk : u2.mem.canWrite (u2.readReg64 (.gpr 15#5)) 1 = true := by
      rw [r15, (c2.keep _).2]; exact wr k (by omega)
    obtain ⟨u3, s3, c3, m3, pc3, v3, o3, _⟩ := step_strb_post (ret := ret) c2 o2.pc (by decide) i5648 (by decide)
      (by decide) wk (by rw [r15]; exact inW k (by omega))
    have x13' : u3.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (r + 1) := by
      rw [o3 _ (by decide), o2.other _ (by decide) (by decide), j1.regs, x13]
    obtain ⟨u4, s4, c4, r4⟩ := step_subi (ret := ret) c3 pc3 (by decide) i5652 (by decide) (by decide)
    obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret) (d := 5640) c4 r4.pc (by decide) i5656 (by decide)
    have e1 : S + BitVec.ofNat 64 k + 1#64 = S + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have e2 : O + BitVec.ofNat 64 k + 1#64 = O + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    obtain ⟨fin, sg, cf, fpc⟩ := ih (k + 1) u5 (by omega) c5 j5.pc
      (by rw [j5.regs, r4.other _ (by decide), o3 _ (by decide), o2.val2, r1, e1])
      (by rw [j5.regs, r4.other _ (by decide), v3, r15, e2])
      (by rw [j5.regs, r4.val, x13', ofNat_succ_sub r (by omega)])
      (by
        rw [j5.mem, r4.mem, m3, r15, o2.val1, r1, trunc_byte, m2, j1.mem, mem]
        rfl)
    refine ⟨fin, ?_, cf, fpc⟩
    have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans sg))))
    rw [r1, r15] at h
    simp only [List.cons_append, List.nil_append] at h
    exact h

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

/-- A packed leaf, from the CBNZ to the return, with its exact events. -/
theorem packed_x (he : LevelLeaf.entry m a) (A : Adm e m a) (hp : (LevelLeaf.L m a).mode = modePacked)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) u fin
      (pkTr e.base (S0 e.state) (BitVec.ofNat 64 a.level) (BitVec.ofNat 64 a.index) (BitVec.ofNat 64 a.out)
        (BitVec.ofNat 64 ((LevelLeaf.L m a).a + 32 * LevelLeaf.idx m a))
        (packedCopyCount (LevelLeaf.L m a) (LevelLeaf.idx m a))) := by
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
  have vA : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.level + 16#64) = BitVec.ofNat 64 (LevelLeaf.L m a).a := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs]; exact level_val he A (by omega)
  have vB : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.level + 24#64) = BitVec.ofNat 64 (LevelLeaf.L m a).b := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ofs]; exact level_val he A (by omega)
  have vI : (s0 e.state).mem.read64 (BitVec.ofNat 64 a.index + 0#64) = BitVec.ofNat 64 (LevelLeaf.idx m a) := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofs, Nat.add_zero]
    exact rd0 he A (by unfold Fits at hIF; omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl hp))))
  obtain ⟨cs1, cs2⟩ := copy_src m a he hp
  have bLt : (LevelLeaf.L m a).b < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 24)
  generalize hN : packedCopyCount (LevelLeaf.L m a) (LevelLeaf.idx m a) = N at cs2 ⊢
  have N32 : N ≤ 32 := hN ▸ cnt_le _ _
  generalize hS : (LevelLeaf.L m a).a + 32 * LevelLeaf.idx m a = Sn at cs2 ⊢
  have srcE : ∀ i, BitVec.ofNat 64 Sn + BitVec.ofNat 64 i = BitVec.ofNat 64 (Sn + i) := fun i => ofs _ _
  obtain ⟨f, sL, cf, fpc⟩ := copy_loop_x (ret := e.state.readReg64 (x 30))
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
  obtain ⟨fin, wT, -, -, -⟩ := tail he A (frame_notW he A (Wc := fun p => Ssz.ARM64.Within
    (BitVec.ofNat 64 a.out) 32 p) (fun p hp => notStack A (Or.inr (out_w he hp))) 0) cf fpc
  refine ⟨fin, ?_⟩
  have h := (s1.trans (s2.trans sL)).walk wT
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h
  unfold pkTr
  exact h

end

end Ssz.ARM64.ssz_level_leaf
