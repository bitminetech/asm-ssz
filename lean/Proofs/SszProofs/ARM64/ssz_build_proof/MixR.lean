import SszProofs.ARM64.ssz_build_proof.MixL

/-!
`ssz_build_proof`: the right mixin turn (7532 to 7580). With bits left after this turn it
refuses at label 83 (7916, PATH_INTO_MIXIN); else in pass 0 it ends the pass (label 70,
7832) and in pass 1 the node of the turn is `ssz_subtree_root(level, (0, depth))`, then
label 70 (`mix_right`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A local other than the pass word holds no byte of `Prot`. -/
theorem prot_fs (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 : State}
    (c : Cr e m a P lv w i s used acc t0) {k : Nat} (hk : k + 8 ≤ 192) (hk2 : k + 8 ≤ 152 ∨ 160 ≤ k)
    {p : BitVec 64} (hp : Prot e m a P lv w used p) : ¬Within (S0 e.state + BitVec.ofNat 64 k) 8 p := by
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  intro hw
  rcases hp with hp | hp | hp
  · exact prot_frame he A big c.head c.usedLe hk hk2 hw hp
  · exact notStack A (Or.inr (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))
      (frame_within A hk hw)
  · exact notStack A (Or.inr (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))
      (frame_within A hk hw)

/-- The right mixin turn. -/
theorem mix_right (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 7532) :
    (dN m a - used - 1 ≠ 0 ∧ ∃ g, Piece e m a 1 u g ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧
        g.pc = e.base + BitVec.ofNat 64 7916) ∨
      (dN m a - used - 1 = 0 ∧ ∃ g, Piece e m a (14 + subB) u g ∧
        Cr e m a P lv w i s (used + 1) (acc ++ [sibRoot m a i s 0 (refL m a i s).depth]) g ∧
        g.pc = e.base + BitVec.ofNat 64 7832) := by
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
  · obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_taken (ret := ret e) (d := 7916) h.ctx pc (by decide) i7532 (by decide)
      (by rw [h.x9]; exact fun q => ht ((ofNat_eq0 (by omega)).mp q))
    exact Or.inl ⟨ht, u1, Piece.one s1 (ok_pev A), c1, j1.pc⟩
  refine Or.inr ⟨ht, ?_⟩
  obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_next (ret := ret e) h.ctx pc (by decide) i7532
    (by rw [h.x9, ht]; rfl)
  have mx1 := h.step c1 (fun j _ => j1.regs j) j1.mem
  have hsp1 : u1.sp = S0 e.state := c1.sp
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ldr_sp (ret := ret e) c1 j1.pc (by decide) i7536 (by decide) (by decide)
    (by rw [hsp1]; exact al0 A) (by rw [hsp1]; exact (fperm A c1 (k := 152) (by omega)).1)
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 P := by
    rw [r2.val, hsp1, mx1.mem]; exact c0.pass
  rw [hsp1] at s2
  have p2 : Piece e m a 2 u u2 := (Piece.one s1 (ok_pev A)).trans (Piece.one s2 (ok_frame A (c := 152) (by omega)))
  have mx2 := mx1.step c2 (fun j hj => r2.other j (mxne (by decide) (by decide) (by decide) j hj)) r2.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_taken (ret := ret e) (d := 7832) c2 r2.pc (by decide) i7540 (by decide)
      (by rw [v13]; rfl)
    exact ⟨u3, (p2.trans (Piece.one s3 (ok_pev A))).mono (by omega),
      (mx2.step c3 (fun j _ => j3.regs j) j3.mem).cr0 he _, j3.pc⟩
  obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_next (ret := ret e) c2 r2.pc (by decide) i7540 (by rw [v13]; decide)
  have mx3 := mx2.step c3 (fun j _ => j3.regs j) j3.mem
  have hsp3 : u3.sp = S0 e.state := c3.sp
  -- range lo := 0
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := hstep_str_sp (ret := ret e) c3 j3.pc (by decide) i7544
    (by rw [hsp3]; exact al0 A) (by rw [hsp3]; exact (fperm A c3 (k := 128) (by omega)).2)
    (by rw [hsp3]; exact fwall A (k := 128) (by omega) (by omega))
  rw [hsp3, xzr0] at m4
  rw [hsp3] at s4
  have x20 : u4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [g4, mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  have prot4 : ∀ p, Prot e m a 1 lv w used p → u4.mem.read8 p = t0.mem.read8 p := fun p hp => by
    rw [m4, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 128) (by omega) (by omega) hp), mx3.mem]
  -- the depth
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ldr (ret := ret e) c4 pc4 (by decide) i7548 (by decide) (by decide)
    (by rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
        exact (perm8 A c4 (scr_hi he (N := lv + 40) (by omega) (by omega))).1)
  have v14 : u5.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r5.val, x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, lv_read,
      u64At_same (m := fun p => t0.mem.read8 p) (sameBytes_of_agree (fun p hp => prot4 p (Or.inr (Or.inl (by
        unfold Ssz.Layout.Within at hp ⊢; omega)))) (by omega)), (lv_fields c0.st).2.2.1]
  have p5 : Piece e m a 5 u u5 := ((p2.trans (Piece.one s3 (ok_pev A))).trans
    (Piece.one s4 (ok_frame A (c := 128) (by omega)))).trans (Piece.one s5 (by
      rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
      exact ok_rdw A (by omega) fun p hp => by
        right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega))
  have hsp5 : u5.sp = S0 e.state := c5.sp
  -- range depth := depth
  obtain ⟨u6, s6, c6, pc6, m6, g6, sp6⟩ := hstep_str_sp (ret := ret e) c5 r5.pc (by decide) i7552
    (by rw [hsp5]; exact al0 A) (by rw [hsp5]; exact (fperm A c5 (k := 136) (by omega)).2)
    (by rw [hsp5]; exact fwall A (k := 136) (by omega) (by omega))
  rw [hsp5, v14] at m6
  rw [hsp5] at s6
  have prot6 : ∀ p, Prot e m a 1 lv w used p → u6.mem.read8 p = t0.mem.read8 p := fun p hp => by
    rw [m6, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp), r5.mem]
    exact prot4 p hp
  -- the arguments
  obtain ⟨u7, s7, c7, r7⟩ := hstep_mov (ret := ret e) c6 pc6 (by decide) i7556 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_mov (ret := ret e) c7 r7.pc (by decide) i7560 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_addi (ret := ret e) c8 r8.pc (by decide) i7564 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := hstep_mov (ret := ret e) c9 r9.pc (by decide) i7568 (by decide) (by decide)
  obtain ⟨u11, s11, c11, r11⟩ := hstep_mov (ret := ret e) c10 r10.pc (by decide) i7572 (by decide) (by decide)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  -- registers at the BL, from `u5`
  have rg11 : ∀ j : BitVec 5, 19 ≤ j.toNat → u11.readReg64 (.gpr j) = u5.readReg64 (.gpr j) := fun j h1 => by
    rw [r11.other j (ne _ (by decide) j h1), r10.other j (ne _ (by decide) j h1), r9.other j (ne _ (by decide) j h1),
      r8.other j (ne _ (by decide) j h1), r7.other j (ne _ (by decide) j h1), g6]
  have rg5 : ∀ j : BitVec 5, (j = 12#5 ∨ 19 ≤ j.toNat) → u5.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := by
    intro j hj
    rw [r5.other j (by rintro rfl; rcases hj with q | q <;> revert q <;> decide), g4]
  have mem11 : u11.mem = u6.mem := by rw [r11.mem, r10.mem, r9.mem, r8.mem, r7.mem]
  have hsp11 : u11.sp = S0 e.state := c11.sp
  have at11 : AtS e m a lv w i s used acc 0 (refL m a i s).depth t0 u11 := {
    cr := c0
    ctx := c11
    rg := fun j h1 h2 h3 => by rw [rg11 j h1, rg5 j (Or.inr h1), mx3.rg j h1 h2 h3]
    x27 := by rw [rg11 27#5 (by decide), rg5 27#5 (Or.inr (by decide)), mx3.x27]
    x0 := by
      rw [r11.other 0#5 (by decide), r10.other 0#5 (by decide), r9.other 0#5 (by decide), r8.other 0#5 (by decide),
        r7.val, g6, rg5 19#5 (Or.inr (by decide)), mx3.rg 19#5 (by decide) (by decide) (by decide), c0.x19]
    x1 := by
      rw [r11.other 1#5 (by decide), r10.other 1#5 (by decide), r9.other 1#5 (by decide), r8.val,
        r7.other 20#5 (by decide), g6, rg5 20#5 (Or.inr (by decide)), mx3.rg 20#5 (by decide) (by decide) (by decide),
        c0.x20]
    x2 := by
      rw [r11.other 2#5 (by decide), r10.other 2#5 (by decide), r9.val,
        show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
      show u8.sp + _ = _
      rw [c8.sp]
    x3 := by
      rw [r11.other 3#5 (by decide), r10.val, r9.other 28#5 (by decide), r8.other 28#5 (by decide),
        r7.other 28#5 (by decide), g6, rg5 28#5 (Or.inr (by decide)), mx3.rg 28#5 (by decide) (by decide) (by decide),
        c0.x28]
    x4 := by
      rw [r11.val, r10.other 12#5 (by decide), r9.other 12#5 (by decide), r8.other 12#5 (by decide),
        r7.other 12#5 (by decide), g6, rg5 12#5 (Or.inl rfl), mx3.x12]
    mem := fun p hp => by rw [mem11]; exact prot6 p hp
    loW := by
      rw [mem11, m6, read64_write64_sep _ _ _ _ (by
        have e1 := S0_add A (k := 136) (by omega)
        have e2 := S0_add A (k := 128) (by omega)
        apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;>
          (have := e.state.sp.isLt; omega)), r5.mem, m4]
      show (u3.mem.write64 (S0 e.state + 0x80#64) 0#64).read64 (S0 e.state + BitVec.ofNat 64 128) = _
      exact read64_write64_same _ _ _
    dpW := by rw [mem11, m6]; exact read64_write64_same _ _ _
    lof := by decide
    dpLe := le_refl _
    loAl := Nat.zero_mod _
    ult := ud }
  have p11 : Piece e m a 11 u u11 := (((((p5.trans (Piece.one s6 (ok_frame A (c := 136) (by omega)))).trans
    (Piece.one s7 (ok_pev A))).trans (Piece.one s8 (ok_pev A))).trans (Piece.one s9 (ok_pev A))).trans
    (Piece.one s10 (ok_pev A))).trans (Piece.one s11 (ok_pev A))
  obtain ⟨g, pg, cg, gpc, _⟩ := call_sub he A big b8 (j := 7576) (by decide) i7576 (by decide) at11 r11.pc
  obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 7832) cg.ctx gpc (by decide) i7580 (by decide)
  exact ⟨g2, ((p11.trans pg).trans (Piece.one sg2 (ok_pev A))).mono (by omega), Cr.jump he A cg cg2 jg2, jg2.pc⟩

end

end Ssz.ARM64.ssz_build_proof
