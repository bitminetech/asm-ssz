import SszProofs.ARM64.ssz_decode_value.Step2

/-!
The `COPY_IN` macro of `ssz_decode_value` at any of its three places (text offsets 6676,
6976 and 7176): when `ctx.write` (X19 + 16) is not 0, copy the bytes from X11 to the
destination register, as many as the count register says.

- `CopyIn c d n`: the ten words at `c` (destination X`d`, count X`n`).
- `cbyteTr`: the events of the byte loop (`c + 20` to `c + 40`); `cbyte_loop` runs it.
- `cinTr`: the events of the macro; `copy_in` runs it.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The ten words of `COPY_IN` at `c`: destination X`d`, count X`n`, source X11. -/
structure CopyIn (c : Nat) (d n : BitVec 5) : Prop where
  plain : 6448 ≤ c ∧ c + 40 ≤ 8496 ∧ c % 4 = 0
  w0 : instrAt c = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 19#5) 16#64))
  w1 : instrAt (c + 4) = some (.cbz .W64 false (.gpr 16#5) 36#64)
  w2 : instrAt (c + 8) = some (.logicalShift .W64 .ORR (.gpr 15#5) .xzr (.gpr d) .LSL 0)
  w3 : instrAt (c + 12) = some (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 11#5) .LSL 0)
  w4 : instrAt (c + 16) = some (.logicalShift .W64 .ORR (.gpr 17#5) .xzr (.gpr n) .LSL 0)
  w5 : instrAt (c + 20) = some (.cbz .W64 false (.gpr 17#5) 20#64)
  w6 : instrAt (c + 24) = some (.ldr .W32 .B8 false (.gpr 14#5) (.PostIndex (.gpr 16#5) 1#64))
  w7 : instrAt (c + 28) = some (.str .B8 (.gpr 14#5) (.PostIndex (.gpr 15#5) 1#64))
  w8 : instrAt (c + 32) = some (.addSubImm .W64 .SUB (.gpr 17#5) (.gpr 17#5) 1#12 false)
  w9 : instrAt (c + 36) = some (.b 0xfffffffffffffff0#64)

theorem copyIn5428 : CopyIn 6676 22#5 10#5 :=
  ⟨by decide, i6676, i6680, i6684, i6688, i6692, i6696, i6700, i6704, i6708, i6712⟩
theorem copyIn5728 : CopyIn 6976 26#5 25#5 :=
  ⟨by decide, i6976, i6980, i6984, i6988, i6992, i6996, i7000, i7004, i7008, i7012⟩
theorem copyIn5928 : CopyIn 7176 28#5 27#5 :=
  ⟨by decide, i7176, i7180, i7184, i7188, i7192, i7196, i7200, i7204, i7208, i7212⟩

/-- The events of the byte loop with `k` bytes left after `i` copied. -/
def cbyteTr (base : BitVec 64) (c : Nat) (S src dst : BitVec 64) : Nat → Nat → List Event
  | 0, _ => [pev base (c + 20) S]
  | k + 1, i => [pev base (c + 20) S, bev base (c + 24) S false (src + BitVec.ofNat 64 i) 1,
      bev base (c + 28) S true (dst + BitVec.ofNat 64 i) 1, pev base (c + 32) S, pev base (c + 36) S] ++
      cbyteTr base c S src dst k (i + 1)

theorem cbyteTr_length (base : BitVec 64) (c : Nat) (S src dst : BitVec 64) :
    ∀ k i, (cbyteTr base c S src dst k i).length = 5 * k + 1
  | 0, _ => rfl
  | k + 1, i => by
    simp only [cbyteTr, List.length_append, List.length_cons, List.length_nil, cbyteTr_length base c S src dst k]
    omega

/-- The events of `COPY_IN` at `c`: `Ctx` `X`, `n` bytes from `src` to `dst`, copied when `w`. -/
def cinTr (base : BitVec 64) (c : Nat) (S X src dst : BitVec 64) (n : Nat) (w : Bool) : List Event :=
  if w then [aev base c S false (X + 16#64), pev base (c + 4) S, pev base (c + 8) S, pev base (c + 12) S,
      pev base (c + 16) S] ++ cbyteTr base c S src dst n 0
  else [aev base c S false (X + 16#64), pev base (c + 4) S]

theorem cinTr_length (base : BitVec 64) (c : Nat) (S X src dst : BitVec 64) (n : Nat) (w : Bool) :
    (cinTr base c S X src dst n w).length ≤ 5 * n + 6 := by
  unfold cinTr
  cases w
  · simp only [Bool.false_eq_true, if_false, List.length_cons, List.length_nil]; omega
  · simp only [if_true, List.length_append, List.length_cons, List.length_nil, cbyteTr_length]; omega

theorem cplain {c d : Nat} {r n : BitVec 5} (cc : CopyIn c r n) (hd : d ≤ 36) (h4 : d % 4 = 0) : Plain (c + d) :=
  ⟨by have := cc.plain.1; omega, by have := cc.plain.2.1; omega, by have := cc.plain.2.2; omega⟩

theorem cofNat_succ_sub (k : Nat) :
    BitVec.ofNat 64 (k + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 k := by
  have e : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := by decide
  rw [e, show BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 by rw [BitVec.ofNat_add],
    BitVec.add_sub_cancel]

theorem cofNat_succ_ne (k : Nat) (hk : k + 1 < 2 ^ 64) : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
  simp at this

theorem cadd_succ (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i + 1#64 = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ctrunc8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by bv_omega

theorem cback16 {c : Nat} (h : c + 40 ≤ 8496) :
    BitVec.ofNat 64 (c + 36) + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (c + 20) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The byte loop: `k` bytes left after `i` copied, from `src` to `dst`. -/
theorem cbyte_loop {c : Nat} {r n : BitVec 5} (cc : CopyIn c r n) {src dst : BitVec 64} (f14 : F 14 = false)
    (f15 : F 15 = false) (f16 : F 16 = false) (f17 : F 17 = false) :
    ∀ k (t : State) (i : Nat), Ctx base sha s F W t → t.pc = base + BitVec.ofNat 64 (c + 20) →
      t.readReg64 (.gpr 17#5) = BitVec.ofNat 64 k → k < 2 ^ 64 →
      t.readReg64 (.gpr 16#5) = src + BitVec.ofNat 64 i → t.readReg64 (.gpr 15#5) = dst + BitVec.ofNat 64 i →
      (∀ j, j < k → s.mem.canRead (src + BitVec.ofNat 64 (i + j)) 1 = true ∧
        s.mem.canWrite (dst + BitVec.ofNat 64 (i + j)) 1 = true ∧ W (dst + BitVec.ofNat 64 (i + j))) →
      (∀ j j', j < k → j' < k → src + BitVec.ofNat 64 (i + j) ≠ dst + BitVec.ofNat 64 (i + j')) →
      ∃ u, Seg base sha ret t u (cbyteTr base c s.sp src dst k i) ∧ Ctx base sha s F W u ∧
        u.pc = base + BitVec.ofNat 64 (c + 40) ∧
        (∀ j, j < k → u.mem.read8 (dst + BitVec.ofNat 64 (i + j)) = t.mem.read8 (src + BitVec.ofNat 64 (i + j))) ∧
        (∀ p, (∀ j, j < k → p ≠ dst + BitVec.ofNat 64 (i + j)) → u.mem.read8 p = t.mem.read8 p) ∧
        (∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  intro k
  induction k with
  | zero =>
    intro t i c0 pc h2 _ _ _ _ _
    obtain ⟨u, s1, c1, j1⟩ := step_cbz_taken (d := c + 40) (ret := ret) c0 pc (cplain cc (by omega) (by omega))
      cc.w5 (by rw [← BitVec.ofNat_add]) (by rw [h2])
    exact ⟨u, s1, c1, j1.pc, fun j hj => absurd hj (by omega), fun p _ => by rw [j1.mem],
      fun j _ _ _ _ => j1.regs j⟩
  | succ k ih =>
    intro t i c0 pc h2 hk h1 h9 ok apart
    have p0 := cplain cc (d := 20) (by omega) (by omega)
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c0 pc p0 cc.w5 (by rw [h2]; exact cofNat_succ_ne k hk)
    obtain ⟨r0, w0, W0⟩ := ok 0 (by omega)
    rw [Nat.add_zero] at r0 w0 W0
    have pc1 : u1.pc = base + BitVec.ofNat 64 (c + 24) := by rw [j1.pc]
    have rd1 : u1.mem.canRead (u1.readReg64 (.gpr 16#5)) 1 = true := by
      rw [j1.regs, h1]; exact (c1.keep _).1 r0
    obtain ⟨u2, s2, c2, m2, r2⟩ := step_ldrb_post (ret := ret) c1 pc1 (cplain cc (by omega) (by omega)) cc.w6
      f14 f16 (by decide) (by decide) (by decide) rd1
    have pc2 : u2.pc = base + BitVec.ofNat 64 (c + 28) := by rw [r2.pc]
    have wr2 : u2.mem.canWrite (u2.readReg64 (.gpr 15#5)) 1 = true := by
      rw [r2.other _ (by decide) (by decide), j1.regs, h9, ← w0]; exact (c2.keep _).2
    have W2 : W (u2.readReg64 (.gpr 15#5)) := by rw [r2.other _ (by decide) (by decide), j1.regs, h9]; exact W0
    obtain ⟨u3, s3, c3, m3, pc3, v3, o3, ps3⟩ := step_strb_post (ret := ret) c2 pc2 (cplain cc (by omega) (by omega))
      cc.w7 f15 (by decide) wr2 W2
    obtain ⟨u4, s4, c4, r4⟩ := step_subi (o := c + 32) (ret := ret) c3 pc3 (cplain (d := 32) cc (by omega) (by omega))
      cc.w8 f17 (by decide)
    obtain ⟨u5, s5, c5, j5⟩ := step_b (o := c + 36) (d := c + 20) (ret := ret) c4 r4.pc
      (cplain (d := 36) cc (by omega) (by omega)) cc.w9 (cback16 cc.plain.2.1)
    have e1 : u5.readReg64 (.gpr 16#5) = src + BitVec.ofNat 64 (i + 1) := by
      rw [j5.regs, r4.other _ (by decide), o3 _ (by decide), r2.val2, j1.regs, h1, cadd_succ]
    have e9 : u5.readReg64 (.gpr 15#5) = dst + BitVec.ofNat 64 (i + 1) := by
      rw [j5.regs, r4.other _ (by decide), v3, r2.other _ (by decide) (by decide), j1.regs, h9, cadd_succ]
    have e2 : u5.readReg64 (.gpr 17#5) = BitVec.ofNat 64 k := by
      rw [j5.regs, r4.val, o3 _ (by decide), r2.other _ (by decide) (by decide), j1.regs, h2, cofNat_succ_sub]
    have ok' : ∀ j, j < k → s.mem.canRead (src + BitVec.ofNat 64 (i + 1 + j)) 1 = true ∧
        s.mem.canWrite (dst + BitVec.ofNat 64 (i + 1 + j)) 1 = true ∧ W (dst + BitVec.ofNat 64 (i + 1 + j)) := by
      intro j hj; have := ok (j + 1) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have apart' : ∀ j j', j < k → j' < k → src + BitVec.ofNat 64 (i + 1 + j) ≠ dst + BitVec.ofNat 64 (i + 1 + j') := by
      intro j j' hj hj'; have := apart (j + 1) (j' + 1) (by omega) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega, show i + (j' + 1) = i + 1 + j' by omega] at this
    obtain ⟨u, sr, cu, pcu, cop, oth, regs⟩ := ih u5 (i + 1) c5 j5.pc e2 (by omega) e1 e9 ok' apart'
    have m5 : u5.mem = t.mem.write8 (dst + BitVec.ofNat 64 i) (t.mem.read8 (src + BitVec.ofNat 64 i)) := by
      rw [j5.mem, r4.mem, m3, r2.other _ (by decide) (by decide), r2.val1, m2, j1.mem, j1.regs, j1.regs, h9, h1,
        ctrunc8]
    have e9' : u2.readReg64 (.gpr 15#5) = dst + BitVec.ofNat 64 i := by
      rw [r2.other _ (by decide) (by decide), j1.regs, h9]
    have ne0 : ∀ j', j' < k → dst + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 (i + 1 + j') := by
      intro j' hj' h
      rw [BitVec.add_right_inj] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
    · have := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans sr))))
      simpa only [cbyteTr, List.cons_append, List.nil_append, Nat.add_zero, h1, e9', j1.regs] using this
    · intro j hj
      rcases j with _ | j
      · rw [Nat.add_zero, oth _ (fun j' hj' => ne0 j' hj'), m5, read8_write8, if_pos rfl]
      · rw [show i + (j + 1) = i + 1 + j by omega, cop j (by omega), m5, read8_write8,
          if_neg (by have := apart (j + 1) 0 (by omega) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega,
            Nat.add_zero] at this)]
    · intro p hp
      rw [oth p (fun j' hj' => by have := hp (j' + 1) (by omega); rwa [show i + (j' + 1) = i + 1 + j' by omega] at this),
        m5, read8_write8, if_neg (by have := hp 0 (by omega); rwa [Nat.add_zero] at this)]
    · intro j a1 a2 a9 a12
      rw [regs j a1 a2 a9 a12, j5.regs, r4.other _ a12, o3 _ a2, r2.other _ a1 a9, j1.regs]

/-- `COPY_IN` at `c`: from `c` to `c + 40`. `X` is X19, the `ctx.write` word at `X + 16` is
`wv`; when it is not 0 the `n` bytes from `src` (X11) are copied to `dst` (X`r`). -/
theorem copy_in {c : Nat} {r n : BitVec 5} (cc : CopyIn c r n) (hr : r ≠ 15#5 ∧ r ≠ 16#5)
    (hn : n ≠ 15#5 ∧ n ≠ 16#5) {X src dst : BitVec 64} {k : Nat} {wv : BitVec 64}
    (f14 : F 14 = false) (f15 : F 15 = false) (f16 : F 16 = false) (f17 : F 17 = false)
    {t : State} (c0 : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 c)
    (x19 : t.readReg64 (.gpr 19#5) = X) (rX : t.mem.canRead (X + 16#64) 8 = true)
    (vX : t.mem.read64 (X + 16#64) = wv)
    (x11 : t.readReg64 (.gpr 11#5) = src) (xr : t.readReg64 (.gpr r) = dst)
    (xn : t.readReg64 (.gpr n) = BitVec.ofNat 64 k) (hk : k < 2 ^ 64)
    (ok : wv ≠ 0#64 → ∀ j, j < k → s.mem.canRead (src + BitVec.ofNat 64 j) 1 = true ∧
        s.mem.canWrite (dst + BitVec.ofNat 64 j) 1 = true ∧ W (dst + BitVec.ofNat 64 j))
    (apart : wv ≠ 0#64 → ∀ j j', j < k → j' < k → src + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 j') :
    ∃ u, Seg base sha ret t u (cinTr base c s.sp X src dst k (wv != 0#64)) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (c + 40) ∧
      (wv ≠ 0#64 → ∀ j, j < k → u.mem.read8 (dst + BitVec.ofNat 64 j) = t.mem.read8 (src + BitVec.ofNat 64 j)) ∧
      (∀ p, (wv ≠ 0#64 → ∀ j, j < k → p ≠ dst + BitVec.ofNat 64 j) → u.mem.read8 p = t.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret) c0 pc (cplain (d := 0) cc (by omega) (by omega)) cc.w0 f16
    (by decide) (by rw [x19]; exact rX)
  rw [x19] at s1
  have v1 : u1.readReg64 (.gpr 16#5) = wv := by rw [r1.val, x19, vX]
  by_cases hw : wv = 0#64
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (d := c + 40) (ret := ret) c1 r1.pc
      (cplain (d := 4) cc (by omega) (by omega)) cc.w1 (by rw [← BitVec.ofNat_add]) (by rw [v1, hw])
    refine ⟨u2, ?_, c2, j2.pc, fun h => absurd hw h, fun p _ => by rw [j2.mem, r1.mem], ?_⟩
    · have := s1.trans s2
      simpa only [cinTr, hw, bne_self_eq_false, Bool.false_eq_true, if_false, List.cons_append,
        List.nil_append] using this
    · intro j a1 a2 a3 a4; rw [j2.regs, r1.other _ a3]
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_next (ret := ret) c1 r1.pc (cplain (d := 4) cc (by omega) (by omega)) cc.w1
      (by rw [v1]; exact hw)
    obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 j2.pc (cplain (d := 8) cc (by omega) (by omega)) cc.w2 f15
      (by decide)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret) c3 r3.pc (cplain (d := 12) cc (by omega) (by omega)) cc.w3 f16
      (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c4 r4.pc (cplain (d := 16) cc (by omega) (by omega)) cc.w4 f17
      (by decide)
    have e17 : u5.readReg64 (.gpr 17#5) = BitVec.ofNat 64 k := by
      rw [r5.val, r4.other _ hn.2, r3.other _ hn.1, j2.regs, r1.other _ hn.2, xn]
    have e16 : u5.readReg64 (.gpr 16#5) = src + BitVec.ofNat 64 0 := by
      rw [r5.other _ (by decide), r4.val, r3.other _ (by decide), j2.regs, r1.other _ (by decide), x11]
      simp
    have e15 : u5.readReg64 (.gpr 15#5) = dst + BitVec.ofNat 64 0 := by
      rw [r5.other _ (by decide), r4.other _ (by decide), r3.val, j2.regs, r1.other _ hr.2, xr]
      simp
    obtain ⟨u, sl, cu, pcu, cop, oth, regs⟩ := cbyte_loop (ret := ret) cc f14 f15 f16 f17 k u5 0 c5 r5.pc e17 hk
      e16 e15 (fun j hj => by rw [Nat.zero_add]; exact ok hw j hj)
      (fun j j' hj hj' => by rw [Nat.zero_add, Nat.zero_add]; exact apart hw j j' hj hj')
    have m5 : u5.mem = t.mem := by rw [r5.mem, r4.mem, r3.mem, j2.mem, r1.mem]
    refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
    · have := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans sl))))
      have hb : (wv != 0#64) = true := by simpa using hw
      rw [cinTr, if_pos hb]
      simpa only [List.cons_append, List.nil_append] using this
    · intro _ j hj
      have := cop j hj
      rw [Nat.zero_add, m5] at this; exact this
    · intro p hp
      rw [oth p (fun j hj => by rw [Nat.zero_add]; exact hp hw j hj), m5]
    · intro j a1 a2 a3 a4
      rw [regs j a1 a2 a3 a4, r5.other _ a4, r4.other _ a3, r3.other _ a2, j2.regs, r1.other _ a3]

end Ssz.ARM64.ssz_decode_value
