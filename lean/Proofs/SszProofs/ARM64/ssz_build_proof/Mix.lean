import SszProofs.ARM64.ssz_build_proof.FrameS

/-!
`ssz_build_proof`: the head of the mixin turn (3652 to 3676). `t` = `D − used` bits are
left; the turn takes bit `t − 1`, counts the turn (X27 = `used + 1`), puts the branch node
of the turn in X12 and branches on the bit: left to 3680, right to 3736 (`mix_head`). `Mx`:
the state of the turn, before any store.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem shl5 {k : Nat} (hk : 32 * k < 2 ^ 64) : BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt hk, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The state of a turn before its node is written: `Cr` at `t0` before the turn, X27 =
`used + 1`, X9 = `t − 1`, X12 = the node of the turn, the memory of `t0`. -/
structure Mx (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (t0 u : State) : Prop where
  cr : Cr e m a P lv w i s used acc t0
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u
  rg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u.readReg64 (.gpr j) = t0.readReg64 (.gpr j)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1)
  x9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1)
  x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin
  x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used)
  mem : u.mem = t0.mem
  ult : used < dN m a

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A step that keeps X9, X12, X19 to X28 and the memory keeps `Mx`. -/
theorem Mx.step {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u u' : State}
    (h : Mx e m a P lv w i s used acc t0 u) (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u')
    (rg : ∀ j : BitVec 5, (j = 9#5 ∨ j = 10#5 ∨ j = 12#5 ∨ 19 ≤ j.toNat) → u'.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (mem : u'.mem = u.mem) : Mx e m a P lv w i s used acc t0 u' :=
  ⟨h.cr, cu, fun j h1 h2 h3 => by rw [rg j (Or.inr (Or.inr (Or.inr h1))), h.rg j h1 h2 h3],
    by rw [rg 27#5 (Or.inr (Or.inr (Or.inr (by decide)))), h.x27], by rw [rg 9#5 (Or.inl rfl), h.x9],
    by rw [rg 10#5 (Or.inr (Or.inl rfl)), h.x10],
    by rw [rg 12#5 (Or.inr (Or.inr (Or.inl rfl))), h.x12], by rw [mem, h.mem], h.ult⟩

/-- In pass 0 the turn is counted with no node written. -/
theorem Mx.cr0 (he : entry m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a 0 lv w i s used acc t0 u) (acc' : List ByteArray) : Cr e m a 0 lv w i s (used + 1) acc' u := by
  have st := h.cr.st
  have hm : (fun p => u.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [h.mem]
  rw [← hm] at st
  exact Cr.build he h.cr h.ctx (fun j h1 h2 _ => h.rg j h1 (by omega) (fun q => by subst q; simp at h2))
    (by rw [h.rg 20#5 (by decide) (by decide) (by decide), h.cr.x20]) h.x27
    (by rw [h.rg 28#5 (by decide) (by decide) (by decide), h.cr.x28]) (fun p _ => by rw [h.mem]) st
    (by have := h.ult; omega) (fun q => absurd q (by decide)) (fun q => absurd q (by decide))

/-- Bit `k` of the index from X24. -/
theorem bit_idx (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k < 64) :
    (gW e.state >>> ((BitVec.ofNat 64 k).toNat % 64)).getLsbD 0 = true ↔ Ssz.Reference.idxBit (index m a) k = 1 := by
  rw [Ssz.ARM64.ssz_verify_merkle_proof.shift_bit _ k hk, gW_val he A, toNat_ofNat_lt (index_lt m a),
    Ssz.Proofs.Reference.BuildProofWalk.idxBit_one]
  exact Iff.rfl

theorem ne_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .NE (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x ≠ y) := by
  have hz : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro q; have := congrArg BitVec.toNat q; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
    · intro q; rw [q]
  rw [ConditionHolds, flags_z]
  by_cases q : x = y
  · subst q; simp
  · have q' : ¬(BitVec.ofNat 64 x = BitVec.ofNat 64 y) := fun h => q (hz.mp h)
    simp [q, q']

theorem idxBit_lt (index k : Nat) : Ssz.Reference.idxBit index k < 2 := by
  unfold Ssz.Reference.idxBit; omega

/-- The head of the mixin turn: 3652 to the TBNZ at 3676. -/
theorem mix_head (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used : Nat} {acc : List ByteArray} {u : State} (c : Cr e m a P lv w i s used acc u)
    (pc : u.pc = e.base + BitVec.ofNat 64 3652) (x9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used))
    (hlt : used < dN m a) (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin) :
    ∃ g, Piece e m a 7 u g ∧ Mx e m a P lv w i s used acc u g ∧
      ((Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1 ∧ g.pc = e.base + BitVec.ofNat 64 3736) ∨
        (Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 0 ∧ g.pc = e.base + BitVec.ofNat 64 3680)) := by
  have dl := dN_lt h0
  have bf := br_fit he
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subi (ret := ret e) c.ctx pc (by decide) i3652 (by decide) (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r1.val, x9, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u2, s2, c2, r2⟩ := hstep_lsrv (ret := ret e) c1 r1.pc (by decide) i3656 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_addi (ret := ret e) c2 r2.pc (by decide) i3660 (by decide) (by decide)
  have v27 : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r3.val, r2.other 27#5 (by decide), r1.other 27#5 (by decide), c.x27,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_subr (ret := ret e) c3 r3.pc (by decide) i3664 (by decide) (by decide)
  have v12a : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used + 1)) := by
    rw [r4.val, v27, r3.other 26#5 (by decide), r2.other 26#5 (by decide), r1.other 26#5 (by decide), c.x26,
      dW_val he A h0, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u5, s5, c5, r5⟩ := hstep_addl (ret := ret e) c4 r4.pc (by decide) i3668 (by decide) (by decide) (by decide)
  have v12b : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used + 1))) := by
    rw [r5.val, v12a, r4.other 22#5 (by decide), r3.other 22#5 (by decide), r2.other 22#5 (by decide),
      r1.other 22#5 (by decide), c.x22, reg4 A, shl5 (by omega), ofNat_add64]
  obtain ⟨u6, s6, c6, r6⟩ := hstep_addi (ret := ret e) c5 r5.pc (by decide) i3672 (by decide) (by decide)
  have v12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r6.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
      show a.branch + 32 * (dN m a - (used + 1)) + 24 = brNode m a used by unfold brNode; omega]
  have v11 : u6.readReg64 (.gpr 11#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r6.other 11#5 (by decide), r5.other 11#5 (by decide), r4.other 11#5 (by decide), r3.other 11#5 (by decide),
      r2.val, r1.other 24#5 (by decide), c.x24, v9]
  have keep6 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2 h3
    rw [r6.other j (ne _ (by decide) j h1), r5.other j (ne _ (by decide) j h1), r4.other j (ne _ (by decide) j h1),
      r3.other j h3, r2.other j (ne _ (by decide) j h1), r1.other j (ne _ (by decide) j h1)]
  have v9' : u6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r6.other 9#5 (by decide), r5.other 9#5 (by decide), r4.other 9#5 (by decide), r3.other 9#5 (by decide),
      r2.other 9#5 (by decide), v9]
  have v27' : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r6.other 27#5 (by decide), r5.other 27#5 (by decide), r4.other 27#5 (by decide), v27]
  have mem6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have v10' : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin := by
    rw [r6.other 10#5 (by decide), r5.other 10#5 (by decide), r4.other 10#5 (by decide), r3.other 10#5 (by decide),
      r2.other 10#5 (by decide), r1.other 10#5 (by decide), x10]
  have mx6 : Mx e m a P lv w i s used acc u u6 := ⟨c, c6, keep6, v27', v9', v10', v12, mem6, hlt⟩
  have p6 : Piece e m a 6 u u6 :=
    (((((Piece.one s1 (ok_pev A)).trans (Piece.one s2 (ok_pev A))).trans (Piece.one s3 (ok_pev A))).trans
      (Piece.one s4 (ok_pev A))).trans (Piece.one s5 (ok_pev A))).trans (Piece.one s6 (ok_pev A))
  have hb := idxBit_lt (index m a) (dN m a - used - 1)
  by_cases hbit : Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_tbnz_taken (ret := ret e) (d := 3736) c6 r6.pc (by decide) i3676 (by decide)
      (by rw [v11]; exact (bit_idx he A (by omega)).mpr hbit)
    exact ⟨u7, p6.trans (Piece.one s7 (ok_pev A)), mx6.step c7 (fun j _ => j7.regs j) j7.mem, Or.inl ⟨hbit, j7.pc⟩⟩
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_tbnz_next (ret := ret e) c6 r6.pc (by decide) i3676
      (by
        rw [v11]
        cases q : (gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64)).getLsbD 0
        · rfl
        · exact absurd ((bit_idx he A (by omega)).mp q) hbit)
    exact ⟨u7, p6.trans (Piece.one s7 (ok_pev A)), mx6.step c7 (fun j _ => j7.regs j) j7.mem,
      Or.inr ⟨by omega, j7.pc⟩⟩

end

end Ssz.ARM64.ssz_build_proof
