import SszProofs.ARM64.ssz_build_proof.PubCallS3
import SszProofs.ARM64.ssz_build_proof.PubCallP2
import SszProofs.ARM64.ssz_build_proof.PubMixL
import SszProofs.ARM64.ssz_build_proof.MixR
import SszProofs.Reference.FrameProof

/-!
`ssz_build_proof` public trace: the right mixin turn (3736 to 3804) with exact events
(`mix_right_x`, up to the BL), the final B (`mixB_x`) and the pair `Pr.mixRight`.
The tree turn calls `ssz_subtree_root` (3788); at depth 64 the spine turn calls
`ssz_progressive_root` (3800).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of the right mixin turn up to the pass word test. -/
def mr0Tr (base : BitVec 64) (s : State) : List Event :=
  [pev base 3736 (S0 s), aev base 3740 (S0 s) false (S0 s + 0x98#64), pev base 3744 (S0 s)]

/-- The own events of the right mixin turn in pass 1 up to the depth branch. -/
def mrATr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  mr0Tr base s ++ [aev base 3748 (S0 s) true (S0 s + 0x80#64),
    aev base 3752 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 40),
    pev base 3756 (S0 s), pev base 3760 (S0 s), pev base 3764 (S0 s), pev base 3768 (S0 s), pev base 3772 (S0 s),
    pev base 3776 (S0 s), pev base 3780 (S0 s)]

/-- Up to the BL of the tree turn. -/
def mrTTr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  mrATr base s lv ++ [aev base 3784 (S0 s) true (S0 s + 0x88#64)]

/-- Up to the BL of the spine turn. -/
def mrSTr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  mrATr base s lv ++ [aev base 3796 (S0 s) true (S0 s + 0x88#64)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The right mixin turn up to the call: the exact events and the state at the BL. -/
theorem mix_right_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 3736) :
    (dN m a - used - 1 ≠ 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g [pev e.base 3736 (S0 e.state)] ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 4448) ∨
      (dN m a - used - 1 = 0 ∧
        ((P = 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g (mr0Tr e.base e.state) ∧
            (∀ acc', Cr e m a P lv w i s (used + 1) acc' g) ∧ g.pc = e.base + BitVec.ofNat 64 4364 ∧ g.mem = t0.mem) ∨
          (P = 1 ∧ (((refL m a i s).depth ≠ Ssz.Layout.depthSpine ∧ ∃ g, Seg e.base e.sha (ret e) u g (mrTTr e.base e.state lv) ∧
            AtS e m a lv w i s used acc 0 (refL m a i s).depth t0 g ∧ g.pc = e.base + BitVec.ofNat 64 3788) ∨
            ((refL m a i s).depth = Ssz.Layout.depthSpine ∧ ∃ g, Seg e.base e.sha (ret e) u g (mrSTr e.base e.state lv) ∧
            AtP e m a lv w i s used acc 0 0 t0 g ∧ g.pc = e.base + BitVec.ofNat 64 3800))))) := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  have ud := h.ult
  have dl := dN_lt h0
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  by_cases ht : dN m a - used - 1 = 0
  swap
  · obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_taken (ret := ret e) (d := 4448) h.ctx pc (by decide) i3736 (by decide)
      (by rw [h.x9]; exact fun q => ht ((ofNat_eq0 (by omega)).mp q))
    exact Or.inl ⟨ht, u1, s1, c1, j1.pc⟩
  refine Or.inr ⟨ht, ?_⟩
  obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_next (ret := ret e) h.ctx pc (by decide) i3736
    (by rw [h.x9, ht])
  have mx1 := h.step c1 (fun j _ => j1.regs j) j1.mem
  have hsp1 : u1.sp = S0 e.state := c1.sp
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ldr_sp (ret := ret e) c1 j1.pc (by decide) i3740 (by decide) (by decide)
    (by rw [hsp1]; exact al0 A) (by rw [hsp1]; exact (fperm A c1 (k := 152) (by omega)).1)
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 P := by
    rw [r2.val, hsp1, mx1.mem]; exact c0.pass
  rw [hsp1] at s2
  have mx2 := mx1.step c2 (fun j hj => r2.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r2.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_taken (ret := ret e) (d := 4364) c2 r2.pc (by decide) i3744 (by decide)
      (by rw [v13])
    have mxx := mx2.step c3 (fun j _ => j3.regs j) j3.mem
    exact Or.inl ⟨rfl, u3, s1.trans (s2.trans s3), fun acc' => mxx.cr0 he acc', j3.pc, mxx.mem⟩
  obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_next (ret := ret e) c2 r2.pc (by decide) i3744 (by rw [v13]; decide)
  have mx3 := mx2.step c3 (fun j _ => j3.regs j) j3.mem
  have hsp3 : u3.sp = S0 e.state := c3.sp
  -- range lo := 0
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := hstep_str_sp (ret := ret e) c3 j3.pc (by decide) i3748
    (by rw [hsp3]; exact al0 A) (by rw [hsp3]; exact (fperm A c3 (k := 128) (by omega)).2)
    (by rw [hsp3]; exact fwall A (k := 128) (by omega) (by omega))
  rw [hsp3, xzr0] at m4
  rw [hsp3] at s4
  have x20 : u4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [g4, mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  have prot4 : ∀ p, Prot e m a 1 lv w used p → u4.mem.read8 p = t0.mem.read8 p := fun p hp => by
    rw [m4, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 128) (by omega) (by omega) hp), mx3.mem]
  -- the depth
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ldr (ret := ret e) c4 pc4 (by decide) i3752 (by decide) (by decide)
    (by rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
        exact (perm8 A c4 (scr_hi he (N := lv + 40) (by omega) (by omega))).1)
  have v14 : u5.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r5.val, x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, lv_read,
      u64At_same (m := fun p => t0.mem.read8 p) (sameBytes_of_agree (fun p hp => prot4 p (Or.inr (Or.inl (by
        unfold Ssz.Layout.Within at hp ⊢; omega)))) (by omega)), (lv_fields c0.st).2.2.1]
  have hsp5 : u5.sp = S0 e.state := c5.sp
  -- the arguments
  obtain ⟨u6, s6, c6, r6⟩ := hstep_mov (ret := ret e) c5 r5.pc (by decide) i3756 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := hstep_mov (ret := ret e) c6 r6.pc (by decide) i3760 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_addi (ret := ret e) c7 r7.pc (by decide) i3764 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_mov (ret := ret e) c8 r8.pc (by decide) i3768 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := hstep_mov (ret := ret e) c9 r9.pc (by decide) i3772 (by decide) (by decide)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  have rg10 : ∀ j : BitVec 5, 19 ≤ j.toNat → u10.readReg64 (.gpr j) = u5.readReg64 (.gpr j) := fun j h1 => by
    rw [r10.other j (ne _ (by decide) j h1), r9.other j (ne _ (by decide) j h1), r8.other j (ne _ (by decide) j h1),
      r7.other j (ne _ (by decide) j h1), r6.other j (ne _ (by decide) j h1)]
  have rg5 : ∀ j : BitVec 5, (j = 12#5 ∨ 19 ≤ j.toNat) → u5.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := by
    intro j hj
    rw [r5.other j (by rintro rfl; rcases hj with q | q <;> revert q <;> decide), g4]
  have mem10 : u10.mem = u4.mem := by rw [r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem]
  have x14 : u10.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r10.other 14#5 (by decide), r9.other 14#5 (by decide), r8.other 14#5 (by decide),
      r7.other 14#5 (by decide), r6.other 14#5 (by decide), v14]
  have dlt : (refL m a i s).depth < 2 ^ 64 := by
    rw [← (lv_fields c0.st).2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u11, s11, c11, f11⟩ := hstep_cmpi (ret := ret e) c10 r10.pc (by decide) i3776
  have hsp10 : u10.sp = S0 e.state := c10.sp
  have x14' : u11.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).depth := by rw [f11.regs, x14]
  have mem11 : u11.mem = u4.mem := by rw [f11.mem, mem10]
  have rg11 : ∀ j : BitVec 5, u11.readReg64 (.gpr j) = u10.readReg64 (.gpr j) := f11.regs
  -- the registers at the call
  have mkx0 : u10.readReg64 (.gpr 0#5) = cA e.state := by
    rw [r10.other 0#5 (by decide), r9.other 0#5 (by decide), r8.other 0#5 (by decide), r7.other 0#5 (by decide),
      r6.val, rg5 19#5 (Or.inr (by decide)), mx3.rg 19#5 (by decide) (by decide) (by decide), c0.x19]
  have mkx1 : u10.readReg64 (.gpr 1#5) = BitVec.ofNat 64 lv := by
    rw [r10.other 1#5 (by decide), r9.other 1#5 (by decide), r8.other 1#5 (by decide), r7.val,
      r6.other 20#5 (by decide), rg5 20#5 (Or.inr (by decide)), mx3.rg 20#5 (by decide) (by decide) (by decide),
      c0.x20]
  have mkx2 : u10.readReg64 (.gpr 2#5) = S0 e.state + BitVec.ofNat 64 128 := by
    rw [r10.other 2#5 (by decide), r9.other 2#5 (by decide), r8.val,
      show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
    show u7.sp + _ = _
    rw [c7.sp]
  have mkx3 : u10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 w := by
    rw [r10.other 3#5 (by decide), r9.val, r8.other 28#5 (by decide), r7.other 28#5 (by decide),
      r6.other 28#5 (by decide), rg5 28#5 (Or.inr (by decide)), mx3.rg 28#5 (by decide) (by decide) (by decide),
      c0.x28]
  have mkx4 : u10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r10.val, r9.other 12#5 (by decide), r8.other 12#5 (by decide), r7.other 12#5 (by decide),
      r6.other 12#5 (by decide), rg5 12#5 (Or.inl rfl), mx3.x12]
  have mkrg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 →
      u10.readReg64 (.gpr j) = t0.readReg64 (.gpr j) := fun j h1 h2 h3 => by
    rw [rg10 j h1, rg5 j (Or.inr h1), mx3.rg j h1 h2 h3]
  have mk27 : u10.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [rg10 27#5 (by decide), rg5 27#5 (Or.inr (by decide)), mx3.x27]
  have loW10 : u4.mem.read64 (S0 e.state + BitVec.ofNat 64 128) = BitVec.ofNat 64 0 := by
    rw [m4]
    show (u3.mem.write64 (S0 e.state + 0x80#64) 0#64).read64 (S0 e.state + BitVec.ofNat 64 128) = _
    exact read64_write64_same _ _ _
  rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at s5
  have tA := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans s11)))))))))
  by_cases hd64 : (refL m a i s).depth = Ssz.Layout.depthSpine
  · -- the spine: label 331 (3796)
    obtain ⟨u12, s12, c12, j12⟩ := hstep_bcond_taken (ret := ret e) (d := 3796) c11 f11.pc (by decide) i3780 (by decide)
      (by rw [f11.pstate, x14, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
            eq_iff _ _ dlt (by decide), hd64]; decide)
    have hsp12 : u12.sp = S0 e.state := c12.sp
    obtain ⟨u13, s13, c13, pc13, m13, g13, sp13⟩ := hstep_str_sp (ret := ret e) c12 j12.pc (by decide) i3796
      (by rw [hsp12]; exact al0 A) (by rw [hsp12]; exact (fperm A c12 (k := 136) (by omega)).2)
      (by rw [hsp12]; exact fwall A (k := 136) (by omega) (by omega))
    rw [hsp12, xzr0] at m13
    rw [hsp12] at s13
    have mem13 : u13.mem = (u4.mem).write64 (S0 e.state + 0x88#64) 0#64 := by rw [m13, j12.mem, mem11]
    have prot13 : ∀ p, Prot e m a 1 lv w used p → u13.mem.read8 p = t0.mem.read8 p := fun p hp => by
      rw [mem13, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp)]
      exact prot4 p hp
    have rg13 : ∀ j : BitVec 5, u13.readReg64 (.gpr j) = u10.readReg64 (.gpr j) := fun j => by
      rw [g13, j12.regs, rg11]
    have at13 : AtP e m a lv w i s used acc 0 0 t0 u13 := {
      cr := c0
      ctx := c13
      rg := fun j h1 h2 h3 => by rw [rg13, mkrg j h1 h2 h3]
      x27 := by rw [rg13, mk27]
      x0 := by rw [rg13, mkx0]
      x1 := by rw [rg13, mkx1]
      x2 := by rw [rg13, mkx2]
      x3 := by rw [rg13, mkx3]
      x4 := by rw [rg13, mkx4]
      mem := prot13
      loW := by
        rw [mem13, read64_write64_sep _ _ _ _ (by
          have e1 := S0_add A (k := 136) (by omega)
          have e2 := S0_add A (k := 128) (by omega)
          apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;>
            (have := e.state.sp.isLt; omega)), loW10]
      dpW := by rw [mem13]; exact read64_write64_same _ _ _
      lof := by decide
      hd := hd64
      hst := ⟨0, by omega, rfl, rfl⟩
      ult := ud }
    have tr := ((tA.trans s12).trans s13)
    refine Or.inr ⟨rfl, Or.inr ⟨hd64, u13, ?_, at13, pc13⟩⟩
    simpa [mrSTr, mrATr, mr0Tr, List.append_assoc] using tr
  · -- the bounded tree: label 33 (3784)
    obtain ⟨u12, s12, c12, j12⟩ := hstep_bcond_next (ret := ret e) c11 f11.pc (by decide) i3780
      (by rw [f11.pstate, x14, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
            eq_iff _ _ dlt (by decide)]; exact decide_eq_false hd64)
    have hsp12 : u12.sp = S0 e.state := c12.sp
    obtain ⟨u13, s13, c13, pc13, m13, g13, sp13⟩ := hstep_str_sp (ret := ret e) c12 j12.pc (by decide) i3784
      (by rw [hsp12]; exact al0 A) (by rw [hsp12]; exact (fperm A c12 (k := 136) (by omega)).2)
      (by rw [hsp12]; exact fwall A (k := 136) (by omega) (by omega))
    rw [hsp12, j12.regs, rg11, x14] at m13
    rw [hsp12] at s13
    have mem13 : u13.mem = (u4.mem).write64 (S0 e.state + 0x88#64) (BitVec.ofNat 64 (refL m a i s).depth) := by
      rw [m13, j12.mem, mem11]
    have prot13 : ∀ p, Prot e m a 1 lv w used p → u13.mem.read8 p = t0.mem.read8 p := fun p hp => by
      rw [mem13, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp)]
      exact prot4 p hp
    have rg13 : ∀ j : BitVec 5, u13.readReg64 (.gpr j) = u10.readReg64 (.gpr j) := fun j => by
      rw [g13, j12.regs, rg11]
    have at13 : AtS e m a lv w i s used acc 0 (refL m a i s).depth t0 u13 := {
      cr := c0
      ctx := c13
      rg := fun j h1 h2 h3 => by rw [rg13, mkrg j h1 h2 h3]
      x27 := by rw [rg13, mk27]
      x0 := by rw [rg13, mkx0]
      x1 := by rw [rg13, mkx1]
      x2 := by rw [rg13, mkx2]
      x3 := by rw [rg13, mkx3]
      x4 := by rw [rg13, mkx4]
      mem := prot13
      loW := by
        rw [mem13, read64_write64_sep _ _ _ _ (by
          have e1 := S0_add A (k := 136) (by omega)
          have e2 := S0_add A (k := 128) (by omega)
          apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;>
            (have := e.state.sp.isLt; omega)), loW10]
      dpW := by rw [mem13]; exact read64_write64_same _ _ _
      lof := by decide
      dpLe := le_refl _
      rs := Or.inl (Nat.zero_mod _)
      ult := ud }
    have tr := ((tA.trans s12).trans s13)
    refine Or.inr ⟨rfl, Or.inl ⟨hd64, u13, ?_, at13, pc13⟩⟩
    simpa [mrTTr, mrATr, mr0Tr, List.append_assoc] using tr

end

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The final B of the right mixin turn (at 3792 or 3804). -/
theorem mixB_x (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {g : State} (c : Cr e m a P lv w i s used acc g) {j : Nat} (hj : HPlain j) {d : BitVec 64}
    (code : instrAt j = some (.b d)) (tgt : BitVec.ofNat 64 j + d = BitVec.ofNat 64 4364)
    (pc : g.pc = e.base + BitVec.ofNat 64 j) :
    ∃ g2, Seg e.base e.sha (ret e) g g2 [pev e.base j (S0 e.state)] ∧ Cr e m a P lv w i s used acc g2 ∧
      g2.pc = e.base + BitVec.ofNat 64 4364 ∧ g2.mem = g.mem := by
  obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 4364) c.ctx pc hj code tgt
  exact ⟨g2, sg2, Cr.jump he A c cg2 jg2, jg2.pc, jg2.mem⟩

end

end Ssz.ARM64.ssz_build_proof
