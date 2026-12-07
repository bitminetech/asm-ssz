import SszProofs.ARM64.ssz_build_proof.Tree3

/-!
`ssz_build_proof` label 38 (3032 to 3092): `T ≤ depth` ends the pass (label 70, 3128);
else the path goes into leaf `q`: a packed level refuses at label 84 (3220,
PATH_INTO_PACKED), `q ≥ count` at label 85 (3228, PATH_INTO_GAP), else the index word
`q` at SP + 144 and the arguments of `ssz_child_level` up to its BL (3096, `AtC`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem ls_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .LS (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x ≤ y) := by
  have hz : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro q; have := congrArg BitVec.toNat q; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
    · intro q; rw [q]
  rw [ConditionHolds, flags_c, flags_z, toNat_ofNat_lt hx, toNat_ofNat_lt hy]
  by_cases q : x = y
  · subst q; simp
  · have q' : ¬(BitVec.ofNat 64 x = BitVec.ofNat 64 y) := fun h => q (hz.mp h)
    simp only [q', decide_false, Bool.or_false]
    by_cases r : y ≤ x
    · simp only [r, decide_true, Bool.not_true]; exact (decide_eq_false (by omega)).symm
    · simp only [r, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm

theorem cs_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (y ≤ x) := by
  rw [ConditionHolds, flags_c, toNat_ofNat_lt hx, toNat_ofNat_lt hy]

/-- The state at the BL to `ssz_child_level` (3096): `Cr` at `t0`, the arguments, the index
word `q` at SP + 144. -/
structure AtC (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (q : Nat) (t0 u : State) : Prop where
  cr : Cr e m a P lv w i s used acc t0
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u
  pc : u.pc = e.base + BitVec.ofNat 64 3096
  rg : ∀ j : BitVec 5, 19 ≤ j.toNat → u.readReg64 (.gpr j) = t0.readReg64 (.gpr j)
  x0 : u.readReg64 (.gpr 0#5) = cA e.state
  x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 lv
  x2 : u.readReg64 (.gpr 2#5) = S0 e.state + BitVec.ofNat 64 144
  x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (w + 8)
  mem : u.mem = t0.mem
  idxW : u.mem.read64 (S0 e.state + BitVec.ofNat 64 144) = BitVec.ofNat 64 q
  hmode : (refL m a i s).mode ≠ modePacked
  hq : q < (refL m a i s).count

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 38. -/
theorem seg38 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0 : List ByteArray} {T step q : Nat}
    {accT : List ByteArray} {t : State} (h : At38 e m a P lv w i s used0 acc0 T step q accT t) :
    (T ≤ (refL m a i s).depth ∧ used0 + step = dN m a ∧ ∃ g, Piece e m a 4 t g ∧
        Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) g ∧ g.pc = e.base + BitVec.ofNat 64 3128) ∨
      ((refL m a i s).depth < T ∧ (refL m a i s).mode = modePacked ∧ ∃ g, Piece e m a 6 t g ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 3220) ∨
      ((refL m a i s).depth < T ∧ (refL m a i s).mode ≠ modePacked ∧ (refL m a i s).count ≤ q ∧
        ∃ g, Piece e m a 10 t g ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧
          g.pc = e.base + BitVec.ofNat 64 3228) ∨
      ((refL m a i s).depth < T ∧ step = (refL m a i s).depth ∧ ∃ t0 g, Piece e m a 16 t g ∧
        AtC e m a P lv w i s (used0 + step) (acc0 ++ accT) q t0 g) := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have dD := refL_depth m a i s
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have stop := h.stop
  have qlt := h.qlt
  have p64 : 2 ^ step ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := h.sD; omega)
  obtain ⟨u1, p1, c1, r1⟩ := fload A c.ctx (k := 176) (by decide) i3032 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload A c1 (k := 184) (by decide) i3036 rfl (by decide) (by decide) r1.pc (by omega)
  have v9 : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by rw [r2.other 9#5 (by decide), r1.val, h.wT]
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).depth := by rw [r2.val, r1.mem, h.wD]
  have cr2 := Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)
  obtain ⟨u3, s3, c3, f3⟩ := hstep_cmp (ret := ret e) c2 r2.pc (by decide) i3040
  have cr3 := Cr.flag he A cr2 c3 f3
  have p3 : Piece e m a 3 t u3 := (p1.trans p2).trans (Piece.one s3 (ok_pev A))
  by_cases hTD : T ≤ (refL m a i s).depth
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_bcond_taken (ret := ret e) (d := 3128) c3 f3.pc (by decide) i3044 (by decide)
      (by rw [f3.pstate, v9, v10, ls_iff _ _ (by omega) (by omega)]; exact decide_eq_true hTD)
    exact Or.inl ⟨hTD, by have := h.sT; omega, u4, p3.trans (Piece.one s4 (ok_pev A)), Cr.jump he A cr3 c4 j4, j4.pc⟩
  have hsD : step = (refL m a i s).depth := by have := h.sD; omega
  obtain ⟨u4, s4, c4, j4⟩ := hstep_bcond_next (ret := ret e) c3 f3.pc (by decide) i3044
    (by rw [f3.pstate, v9, v10, ls_iff _ _ (by omega) (by omega)]; exact decide_eq_false hTD)
  have cr4 := Cr.jump he A cr3 c4 j4
  have x20 : u4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr4.x20
  -- the mode
  obtain ⟨pr0, okr0⟩ := lv_perm he A cr4 (k := 0) (by omega)
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ldr (ret := ret e) c4 j4.pc (by decide) i3048 (by decide) (by decide)
    (by rw [x20, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofNat_add64]; exact pr0)
  rw [x20, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] at s5 r5
  have cr5 := Cr.regOut he A cr4 c5 r5 (by decide)
  have v11 : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (refL m a i s).mode := by
    rw [r5.val, lv_read, Nat.add_zero, (lv_fields cr4.st).1]
  have mlt : (refL m a i s).mode < 2 ^ 64 := by
    rw [← (lv_fields cr4.st).1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have p5 : Piece e m a 5 t u5 := (p3.trans (Piece.one s4 (ok_pev A))).trans
    (Piece.one s5 (by rw [ofNat_add64]; exact okr0 _ _))
  by_cases hm : (refL m a i s).mode = modePacked
  · obtain ⟨u6, s6, c6, j6⟩ := hstep_cbz_taken (ret := ret e) (d := 3220) c5 r5.pc (by decide) i3052 (by decide)
      (by rw [v11, hm]; rfl)
    exact Or.inr (Or.inl ⟨by omega, hm, u6, p5.trans (Piece.one s6 (ok_pev A)), c6, j6.pc⟩)
  obtain ⟨u6, s6, c6, j6⟩ := hstep_cbz_next (ret := ret e) c5 r5.pc (by decide) i3052
    (by rw [v11]; exact fun q' => hm (by have := (ofNat_eq0 mlt).mp q'; unfold modePacked; exact this))
  have cr6 := Cr.jump he A cr5 c6 j6
  -- q and the count
  obtain ⟨u7, p7, c7, r7⟩ := fload A c6 (k := 160) (by decide) i3056 rfl (by decide) (by decide) j6.pc (by omega)
  have v13 : u7.readReg64 (.gpr 13#5) = BitVec.ofNat 64 q := by
    rw [r7.val, j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem, h.wq]
  have cr7 := Cr.regOut he A cr6 c7 r7 (by decide)
  have x20' : u7.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr7.x20
  obtain ⟨pr8, okr8⟩ := lv_perm he A cr7 (k := 8) (by omega)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_ldr (ret := ret e) c7 r7.pc (by decide) i3060 (by decide) (by decide)
    (by rw [x20', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]; exact pr8)
  rw [x20', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] at s8 r8
  have cr8 := Cr.regOut he A cr7 c8 r8 (by decide)
  have v12 : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (refL m a i s).count := by
    rw [r8.val, lv_read, (lv_fields cr7.st).2.1]
  have clt : (refL m a i s).count < 2 ^ 64 := by
    rw [← (lv_fields cr7.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v13' : u8.readReg64 (.gpr 13#5) = BitVec.ofNat 64 q := by rw [r8.other 13#5 (by decide), v13]
  obtain ⟨u9, s9, c9, f9⟩ := hstep_cmp (ret := ret e) c8 r8.pc (by decide) i3064
  have cr9 := Cr.flag he A cr8 c9 f9
  have p9 : Piece e m a 9 t u9 := (((p5.trans (Piece.one s6 (ok_pev A))).trans p7).trans
    (Piece.one s8 (by rw [ofNat_add64]; exact okr8 _ _))).trans (Piece.one s9 (ok_pev A))
  by_cases hc : (refL m a i s).count ≤ q
  · obtain ⟨u10, s10, c10, j10⟩ := hstep_bcond_taken (ret := ret e) (d := 3228) c9 f9.pc (by decide) i3068
      (by decide) (by rw [f9.pstate, v13', v12, cs_iff _ _ (by omega) clt]; exact decide_eq_true hc)
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, hc, u10, p9.trans (Piece.one s10 (ok_pev A)), c10, j10.pc⟩))
  obtain ⟨u10, s10, c10, j10⟩ := hstep_bcond_next (ret := ret e) c9 f9.pc (by decide) i3068
    (by rw [f9.pstate, v13', v12, cs_iff _ _ (by omega) clt]; exact decide_eq_false hc)
  have cr10 := Cr.jump he A cr9 c10 j10
  -- the index word and the arguments
  obtain ⟨u11, p11, cr11, pc11, m11, g11⟩ := fstore he A big cr10 (k := 144) (by decide) i3072 rfl j10.pc
    (by omega) (by omega) (by omega)
  rw [j10.regs, f9.regs, v13'] at m11
  obtain ⟨u12, s12, c12, r12⟩ := hstep_addi (ret := ret e) cr11.ctx pc11 (by decide) i3076 (by decide) (by decide)
  obtain ⟨u13, s13, c13, r13⟩ := hstep_mov (ret := ret e) c12 r12.pc (by decide) i3080 (by decide) (by decide)
  obtain ⟨u14, s14, c14, r14⟩ := hstep_mov (ret := ret e) c13 r13.pc (by decide) i3084 (by decide) (by decide)
  obtain ⟨u15, s15, c15, r15⟩ := hstep_addi (ret := ret e) c14 r14.pc (by decide) i3088 (by decide) (by decide)
  obtain ⟨u16, s16, c16, r16⟩ := hstep_mov (ret := ret e) c15 r15.pc (by decide) i3092 (by decide) (by decide)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  have rg16 : ∀ j : BitVec 5, 19 ≤ j.toNat → u16.readReg64 (.gpr j) = u11.readReg64 (.gpr j) := fun j h1 => by
    rw [r16.other j (ne _ (by decide) j h1), r15.other j (ne _ (by decide) j h1), r14.other j (ne _ (by decide) j h1),
      r13.other j (ne _ (by decide) j h1), r12.other j (ne _ (by decide) j h1)]
  have mem16 : u16.mem = u11.mem := by rw [r16.mem, r15.mem, r14.mem, r13.mem, r12.mem]
  have hsp14 : u14.sp = S0 e.state := c14.sp
  refine Or.inr (Or.inr (Or.inr ⟨by omega, hsD, u11, u16, (((((((p9.trans (Piece.one s10 (ok_pev A))).trans p11).trans
    (Piece.one s12 (ok_pev A))).trans (Piece.one s13 (ok_pev A))).trans (Piece.one s14 (ok_pev A))).trans
    (Piece.one s15 (ok_pev A))).trans (Piece.one s16 (ok_pev A))).mono (by omega), ?_⟩))
  exact {
    cr := cr11
    ctx := c16
    pc := r16.pc
    rg := rg16
    x0 := by
      rw [r16.other 0#5 (by decide), r15.other 0#5 (by decide), r14.other 0#5 (by decide), r13.val,
        r12.other 19#5 (by decide), cr11.x19]
    x1 := by
      rw [r16.other 1#5 (by decide), r15.other 1#5 (by decide), r14.val, r13.other 20#5 (by decide),
        r12.other 20#5 (by decide), cr11.x20]
    x2 := by
      rw [r16.other 2#5 (by decide), r15.val, show ((0x090#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 144 from rfl]
      show u14.sp + _ = _
      rw [hsp14]
    x3 := by
      rw [r16.val, r15.other 14#5 (by decide), r14.other 14#5 (by decide), r13.other 14#5 (by decide), r12.val,
        cr11.x28, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]
    mem := mem16
    idxW := by rw [mem16, m11, read64_write64_same]
    hmode := hm
    hq := by omega }

end

end Ssz.ARM64.ssz_build_proof
