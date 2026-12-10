import SszProofs.ARM64.ssz_build_proof.Next

/-!
`ssz_build_proof`: the head of one turn on a spine (label 41, 4132 to 4172). `SpIn`: the state
at 4132 with the first leaf `lo` of the spine level at SP + 192 and its depth `d` at SP + 200.
`spine_head`: no bits left ends the pass (4364); `count ≤ lo` is `SSZ_PATH_PAST_SPINE` (4472);
else the turn takes the next bit and the state `SpM` branches on it (right to 4272, left on at
4176).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The first leaf of the spine level, in the frame (`lw`) and in the reference (`lo`): the same, or after a
right turn at depth 64 the frame holds `2 ^ 64 - 1` while the reference `lo` is past the count. -/
def SpRel (count lw lo d : Nat) : Prop :=
  (lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k) ∨ (lw = 2 ^ 64 - 1 ∧ count ≤ lo)

/-- The state at label 41 (4132): the frame holds `lw` at SP + 192 and the depth `d` at SP + 200. -/
structure SpIn (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (lw lo d : Nat) (u : State) : Prop where
  cr : Cr e m a P lv w i s used acc u
  pc : u.pc = e.base + BitVec.ofNat 64 4132
  wLo : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw
  wD : u.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d
  hd : (refL m a i s).depth = Ssz.Layout.depthSpine
  lf : lw < 2 ^ 64
  df : d < 2 ^ 64
  rel : SpRel (refL m a i s).count lw lo d

/-- The state of a spine turn after its head: `Cr` at `t0`, X27 = `used + 1`, X10 = `lw`,
X13 = `d`, the memory of `t0`. -/
structure SpM (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (lw lo d : Nat) (t0 u : State) : Prop where
  cr : Cr e m a P lv w i s used acc t0
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u
  rg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u.readReg64 (.gpr j) = t0.readReg64 (.gpr j)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1)
  x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw
  x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d
  mem : u.mem = t0.mem
  ult : used < dN m a
  hd : (refL m a i s).depth = Ssz.Layout.depthSpine
  lf : lw < 2 ^ 64
  df : d < 2 ^ 64
  rel : SpRel (refL m a i s).count lw lo d

theorem spineLo_lt64 (k : Nat) (hk : k ≤ 32) : Ssz.Reference.spineLo k < 2 ^ 64 := by
  have hm : Ssz.Reference.spineLo k ≤ Ssz.Reference.spineLo 32 := Ssz.Reference.spineLo_mono hk
  have h32 := Ssz.Reference.spineLo_spec 32
  have p3 : (4 : Nat) ^ 32 = 2 ^ 64 := by norm_num
  omega

section
variable {e : Env} {m : Bytes} {a : Args}

theorem SpM.step {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {t0 u u' : State}
    (h : SpM e m a P lv w i s used acc lw lo d t0 u) (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u')
    (rg : ∀ j : BitVec 5, (j = 10#5 ∨ j = 13#5 ∨ 19 ≤ j.toNat) → u'.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (mem : u'.mem = u.mem) : SpM e m a P lv w i s used acc lw lo d t0 u' :=
  ⟨h.cr, cu, fun j h1 h2 h3 => by rw [rg j (Or.inr (Or.inr h1)), h.rg j h1 h2 h3],
    by rw [rg 27#5 (Or.inr (Or.inr (by decide))), h.x27], by rw [rg 10#5 (Or.inl rfl), h.x10],
    by rw [rg 13#5 (Or.inr (Or.inl rfl)), h.x13], by rw [mem, h.mem], h.ult, h.hd, h.lf, h.df, h.rel⟩

/-- The head of a spine turn. -/
theorem spine_head (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : State} (h : SpIn e m a P lv w i s used acc lw lo d u) :
    (used = dN m a ∧ ∃ g, Piece e m a 2 u g ∧ Cr e m a P lv w i s used acc g ∧
        g.pc = e.base + BitVec.ofNat 64 4364) ∨
      (used < dN m a ∧ (refL m a i s).count ≤ lw ∧ ∃ g, Piece e m a 6 u g ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 4472) ∨
      (used < dN m a ∧ lw < (refL m a i s).count ∧ ∃ g, Piece e m a 11 u g ∧ SpM e m a P lv w i s used acc lw lo d u g ∧
        ((Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1 ∧ g.pc = e.base + BitVec.ofNat 64 4272) ∨
          (Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 0 ∧ g.pc = e.base + BitVec.ofNat 64 4176))) := by
  have c := h.cr
  have dl := dN_lt h0
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have lo64 : lw < 2 ^ 64 := h.lf
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  -- X9 := D - used
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx h.pc (by decide) i4132 (by decide) (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  by_cases hz : used = dN m a
  · left
    obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4364) c1 r1.pc (by decide) i4136 (by decide)
      (by rw [v9, hz, Nat.sub_self])
    exact ⟨hz, u2, (Piece.one s1 (ok_pev A)).trans (Piece.one s2 (ok_pev A)), Cr.jump he A cr1 c2 j2, j2.pc⟩
  right
  have hlt : used < dN m a := by omega
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i4136
    (by rw [v9]; intro q; exact hz (by have := (ofNat_eq0 (by omega)).mp q; omega))
  have cr2 := Cr.jump he A cr1 c2 j2
  -- lo and the count
  obtain ⟨u3, p3, c3, r3⟩ := fload A c2 (k := 192) (by decide) i4140 rfl (by decide) (by decide) j2.pc (by omega)
  have m3 : u3.mem = u.mem := by rw [r3.mem, j2.mem, r1.mem]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by
    rw [r3.val, j2.mem, r1.mem, h.wLo]
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  have x20 : u3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr3.x20
  obtain ⟨pr8, okr8⟩ := lv_perm he A cr3 (k := 8) (by omega)
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ldr (ret := ret e) c3 r3.pc (by decide) i4144 (by decide) (by decide)
    (by rw [x20, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]; exact pr8)
  rw [x20, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] at s4 r4
  have cr4 := Cr.regOut he A cr3 c4 r4 (by decide)
  have v11 : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (refL m a i s).count := by
    rw [r4.val, lv_read, (lv_fields cr3.st).2.1]
  have clt : (refL m a i s).count < 2 ^ 64 := by
    rw [← (lv_fields cr3.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v10' : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by rw [r4.other 10#5 (by decide), v10]
  obtain ⟨u5, s5, c5, f5⟩ := hstep_cmp (ret := ret e) c4 r4.pc (by decide) i4148
  have cr5 := Cr.flag he A cr4 c5 f5
  have p5 : Piece e m a 5 u u5 := ((((Piece.one s1 (ok_pev A)).trans (Piece.one s2 (ok_pev A))).trans p3).trans
    (Piece.one s4 (by rw [ofNat_add64]; exact okr8 _ _))).trans (Piece.one s5 (ok_pev A))
  by_cases hc : (refL m a i s).count ≤ lw
  · obtain ⟨u6, s6, c6, j6⟩ := hstep_bcond_taken (ret := ret e) (d := 4472) c5 f5.pc (by decide) i4152 (by decide)
      (by rw [f5.pstate, v10', v11, cs_iff _ _ lo64 clt]; exact decide_eq_true hc)
    exact Or.inl ⟨hlt, hc, u6, p5.trans (Piece.one s6 (ok_pev A)), c6, j6.pc⟩
  right
  have hlc : lw < (refL m a i s).count := by omega
  obtain ⟨u6, s6, c6, j6⟩ := hstep_bcond_next (ret := ret e) c5 f5.pc (by decide) i4152
    (by rw [f5.pstate, v10', v11, cs_iff _ _ lo64 clt]; exact decide_eq_false hc)
  have cr6 := Cr.jump he A cr5 c6 j6
  have m6 : u6.mem = u.mem := by rw [j6.mem, f5.mem, r4.mem, m3]
  -- the bit
  obtain ⟨u7, s7, c7, r7⟩ := hstep_subi (ret := ret e) c6 j6.pc (by decide) i4156 (by decide) (by decide)
  have v9a : u7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r7.val, j6.regs, f5.regs, r4.other 9#5 (by decide), r3.other 9#5 (by decide), j2.regs, v9,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u8, s8, c8, r8⟩ := hstep_lsrv (ret := ret e) c7 r7.pc (by decide) i4160 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_addi (ret := ret e) c8 r8.pc (by decide) i4164 (by decide) (by decide)
  have v27 : u9.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r9.val, r8.other 27#5 (by decide), r7.other 27#5 (by decide), j6.regs, f5.regs, r4.other 27#5 (by decide),
      r3.other 27#5 (by decide), j2.regs, r1.other 27#5 (by decide), c.x27,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have v12 : u9.readReg64 (.gpr 12#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r9.other 12#5 (by decide), r8.val, r7.other 24#5 (by decide), j6.regs, f5.regs, r4.other 24#5 (by decide),
      r3.other 24#5 (by decide), j2.regs, r1.other 24#5 (by decide), c.x24, v9a]
  have v10'' : u9.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by
    rw [r9.other 10#5 (by decide), r8.other 10#5 (by decide), r7.other 10#5 (by decide), j6.regs, f5.regs, v10']
  obtain ⟨u10, p10, c10, r10⟩ := fload A c9 (k := 200) (by decide) i4168 rfl (by decide) (by decide) r9.pc (by omega)
  have m9 : u9.mem = u.mem := by rw [r9.mem, r8.mem, r7.mem, m6]
  have v13 : u10.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by
    rw [r10.val, r9.mem, r8.mem, r7.mem, j6.mem, f5.mem, r4.mem, r3.mem, j2.mem, r1.mem, h.wD]
  have v10c : u10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by rw [r10.other 10#5 (by decide), v10'']
  have v12c : u10.readReg64 (.gpr 12#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r10.other 12#5 (by decide), v12]
  have v27c : u10.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by rw [r10.other 27#5 (by decide), v27]
  have keep10 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2 h3
    rw [r10.other j (ne _ (by decide) j h1), r9.other j h3, r8.other j (ne _ (by decide) j h1),
      r7.other j (ne _ (by decide) j h1), j6.regs, f5.regs, r4.other j (ne _ (by decide) j h1),
      r3.other j (ne _ (by decide) j h1), j2.regs, r1.other j (ne _ (by decide) j h1)]
  have m10 : u10.mem = u.mem := by rw [r10.mem, m9]
  have sp : SpM e m a P lv w i s used acc lw lo d u u10 := ⟨c, c10, keep10, v27c, v10c, v13, m10, hlt, h.hd, h.lf, h.df, h.rel⟩
  have p10' : Piece e m a 10 u u10 := (((((p5.trans (Piece.one s6 (ok_pev A))).trans (Piece.one s7 (ok_pev A))).trans
    (Piece.one s8 (ok_pev A))).trans (Piece.one s9 (ok_pev A))).trans p10)
  have hb := idxBit_lt (index m a) (dN m a - used - 1)
  by_cases hbit : Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1
  · obtain ⟨u11, s11, c11, j11⟩ := hstep_tbnz_taken (ret := ret e) (d := 4272) c10 r10.pc (by decide) i4172 (by decide)
      (by rw [v12c]; exact (bit_idx he A (by omega)).mpr hbit)
    exact ⟨hlt, hlc, u11, p10'.trans (Piece.one s11 (ok_pev A)), sp.step c11 (fun j _ => j11.regs j) j11.mem,
      Or.inl ⟨hbit, j11.pc⟩⟩
  · obtain ⟨u11, s11, c11, j11⟩ := hstep_tbnz_next (ret := ret e) c10 r10.pc (by decide) i4172
      (by
        rw [v12c]
        cases q : (gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64)).getLsbD 0
        · rfl
        · exact absurd ((bit_idx he A (by omega)).mp q) hbit)
    exact ⟨hlt, hlc, u11, p10'.trans (Piece.one s11 (ok_pev A)), sp.step c11 (fun j _ => j11.regs j) j11.mem,
      Or.inr ⟨by omega, j11.pc⟩⟩

end

end Ssz.ARM64.ssz_build_proof
