import SszProofs.ARM64.ssz_encode_value.Step2

/-!
The `COPY_OUT` macro of `ssz_encode_value` at any of its four places (text
offsets 112, 228, 292 and 692): append X2 bytes from X1 at the cursor X21; the
bytes are written when `ctx.write` (X19 + 16) is not 0.

`CopyCode c`: the ten words at `c`. `byteTr` is the events of the byte loop,
`copyTr` the events of the whole macro. `byte_loop` runs the loop from label 97
(`c + 20`) to label 98 (`c + 40`); `copy_out` runs the macro.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The ten words of `COPY_OUT` at `c`. -/
structure CopyCode (c : Nat) : Prop where
  plain : 3632 ≤ c ∧ c + 40 ≤ 4608 ∧ c % 4 = 0
  w0 : instrAt c = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0#64))
  w1 : instrAt (c + 4) = some (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 9#5) (.gpr 2#5) .LSL 0)
  w2 : instrAt (c + 8) = some (.str .X64 (.gpr 10#5) (.Offset (.gpr 21#5) 0#64))
  w3 : instrAt (c + 12) = some (.ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 19#5) 16#64))
  w4 : instrAt (c + 16) = some (.cbz .W64 false (.gpr 11#5) 24#64)
  w5 : instrAt (c + 20) = some (.cbz .W64 false (.gpr 2#5) 20#64)
  w6 : instrAt (c + 24) = some (.ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 1#5) 1#64))
  w7 : instrAt (c + 28) = some (.str .B8 (.gpr 12#5) (.PostIndex (.gpr 9#5) 1#64))
  w8 : instrAt (c + 32) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 1#12 false)
  w9 : instrAt (c + 36) = some (.b 0xfffffffffffffff0#64)

theorem copyCode112 : CopyCode 3752 := ⟨by decide, i3752, i3756, i3760, i3764, i3768, i3772, i3776, i3780, i3784, i3788⟩
theorem copyCode228 : CopyCode 3868 := ⟨by decide, i3868, i3872, i3876, i3880, i3884, i3888, i3892, i3896, i3900, i3904⟩
theorem copyCode292 : CopyCode 3932 := ⟨by decide, i3932, i3936, i3940, i3944, i3948, i3952, i3956, i3960, i3964, i3968⟩
theorem copyCode692 : CopyCode 4348 := ⟨by decide, i4348, i4352, i4356, i4360, i4364, i4368, i4372, i4376, i4380, i4384⟩

/-- The events of the byte loop with `k` bytes left after `i` copied. -/
def byteTr (base : BitVec 64) (c : Nat) (S src dst : BitVec 64) : Nat → Nat → List Event
  | 0, _ => [pev base (c + 20) S]
  | k + 1, i => [pev base (c + 20) S, bev base (c + 24) S false (src + BitVec.ofNat 64 i) 1,
      bev base (c + 28) S true (dst + BitVec.ofNat 64 i) 1, pev base (c + 32) S, pev base (c + 36) S] ++
      byteTr base c S src dst k (i + 1)

theorem byteTr_length (base : BitVec 64) (c : Nat) (S src dst : BitVec 64) :
    ∀ k i, (byteTr base c S src dst k i).length = 5 * k + 1
  | 0, _ => rfl
  | k + 1, i => by
    simp only [byteTr, List.length_append, List.length_cons, List.length_nil, byteTr_length base c S src dst k]
    omega

theorem plain_of {c d : Nat} (cc : CopyCode c) (hd : d ≤ 36) (h4 : d % 4 = 0) : Plain (c + d) :=
  ⟨by have := cc.plain.1; omega, by have := cc.plain.2.1; omega, by have := cc.plain.2.2; omega⟩

theorem pc_add (base : BitVec 64) (c d : Nat) :
    base + BitVec.ofNat 64 c + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ofNat_succ_sub (k : Nat) :
    BitVec.ofNat 64 (k + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 k := by
  have e : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := by decide
  rw [e, show BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 by rw [BitVec.ofNat_add],
    BitVec.add_sub_cancel]

theorem ofNat_succ_ne (k : Nat) (hk : k + 1 < 2 ^ 64) : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
  simp at this

theorem add_succ (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i + 1#64 = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem trunc8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by bv_omega

theorem back16 {c : Nat} (h : c + 40 ≤ 4608) :
    BitVec.ofNat 64 (c + 36) + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (c + 20) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The byte loop: `k` bytes left after `i` copied, from `src` to `dst`. -/
theorem byte_loop {c : Nat} (cc : CopyCode c) {src dst : BitVec 64} (f1 : F 1 = false) (f2 : F 2 = false)
    (f9 : F 9 = false) (f12 : F 12 = false) :
    ∀ k (t : State) (i : Nat), Ctx base sha s F W t → t.pc = base + BitVec.ofNat 64 (c + 20) →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k → k < 2 ^ 64 →
      t.readReg64 (.gpr 1#5) = src + BitVec.ofNat 64 i → t.readReg64 (.gpr 9#5) = dst + BitVec.ofNat 64 i →
      (∀ j, j < k → s.mem.canRead (src + BitVec.ofNat 64 (i + j)) 1 = true ∧
        s.mem.canWrite (dst + BitVec.ofNat 64 (i + j)) 1 = true ∧ W (dst + BitVec.ofNat 64 (i + j))) →
      (∀ j j', j < k → j' < k → src + BitVec.ofNat 64 (i + j) ≠ dst + BitVec.ofNat 64 (i + j')) →
      ∃ u, Seg base sha ret t u (byteTr base c s.sp src dst k i) ∧ Ctx base sha s F W u ∧
        u.pc = base + BitVec.ofNat 64 (c + 40) ∧
        (∀ j, j < k → u.mem.read8 (dst + BitVec.ofNat 64 (i + j)) = t.mem.read8 (src + BitVec.ofNat 64 (i + j))) ∧
        (∀ p, (∀ j, j < k → p ≠ dst + BitVec.ofNat 64 (i + j)) → u.mem.read8 p = t.mem.read8 p) ∧
        (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 12#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  intro k
  induction k with
  | zero =>
    intro t i c0 pc h2 _ _ _ _ _
    obtain ⟨u, s1, c1, j1⟩ := step_cbz_taken (d := c + 40) (ret := ret) c0 pc (plain_of cc (by omega) (by omega))
      cc.w5 (by rw [← BitVec.ofNat_add]) (by rw [h2])
    exact ⟨u, s1, c1, j1.pc, fun j hj => absurd hj (by omega), fun p _ => by rw [j1.mem],
      fun j _ _ _ _ => j1.regs j⟩
  | succ k ih =>
    intro t i c0 pc h2 hk h1 h9 ok apart
    have p0 := plain_of cc (d := 3652) (by omega) (by omega)
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c0 pc p0 cc.w5 (by rw [h2]; exact ofNat_succ_ne k hk)
    obtain ⟨r0, w0, W0⟩ := ok 0 (by omega)
    rw [Nat.add_zero] at r0 w0 W0
    have pc1 : u1.pc = base + BitVec.ofNat 64 (c + 24) := by rw [j1.pc]
    have rd1 : u1.mem.canRead (u1.readReg64 (.gpr 1#5)) 1 = true := by
      rw [j1.regs, h1]; exact (c1.keep _).1 r0
    obtain ⟨u2, s2, c2, m2, r2⟩ := step_ldrb_post (ret := ret) c1 pc1 (plain_of cc (by omega) (by omega)) cc.w6
      f12 f1 (by decide) (by decide) (by decide) rd1
    have pc2 : u2.pc = base + BitVec.ofNat 64 (c + 28) := by rw [r2.pc]
    have wr2 : u2.mem.canWrite (u2.readReg64 (.gpr 9#5)) 1 = true := by
      rw [r2.other _ (by decide) (by decide), j1.regs, h9, ← w0]; exact (c2.keep _).2
    have W2 : W (u2.readReg64 (.gpr 9#5)) := by rw [r2.other _ (by decide) (by decide), j1.regs, h9]; exact W0
    obtain ⟨u3, s3, c3, m3, pc3, v3, o3, ps3⟩ := step_strb_post (ret := ret) c2 pc2 (plain_of cc (by omega) (by omega))
      cc.w7 f9 (by decide) wr2 W2
    obtain ⟨u4, s4, c4, r4⟩ := step_subi (o := c + 32) (ret := ret) c3 pc3 (plain_of (d := 32) cc (by omega) (by omega))
      cc.w8 f2 (by decide)
    obtain ⟨u5, s5, c5, j5⟩ := step_b (o := c + 36) (d := c + 20) (ret := ret) c4 r4.pc
      (plain_of (d := 36) cc (by omega) (by omega)) cc.w9 (back16 cc.plain.2.1)
    -- the state at label 97 again
    have e1 : u5.readReg64 (.gpr 1#5) = src + BitVec.ofNat 64 (i + 1) := by
      rw [j5.regs, r4.other _ (by decide), o3 _ (by decide), r2.val2, j1.regs, h1, add_succ]
    have e9 : u5.readReg64 (.gpr 9#5) = dst + BitVec.ofNat 64 (i + 1) := by
      rw [j5.regs, r4.other _ (by decide), v3, r2.other _ (by decide) (by decide), j1.regs, h9, add_succ]
    have e2 : u5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k := by
      rw [j5.regs, r4.val, o3 _ (by decide), r2.other _ (by decide) (by decide), j1.regs, h2, ofNat_succ_sub]
    have ok' : ∀ j, j < k → s.mem.canRead (src + BitVec.ofNat 64 (i + 1 + j)) 1 = true ∧
        s.mem.canWrite (dst + BitVec.ofNat 64 (i + 1 + j)) 1 = true ∧ W (dst + BitVec.ofNat 64 (i + 1 + j)) := by
      intro j hj; have := ok (j + 1) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have apart' : ∀ j j', j < k → j' < k → src + BitVec.ofNat 64 (i + 1 + j) ≠ dst + BitVec.ofNat 64 (i + 1 + j') := by
      intro j j' hj hj'; have := apart (j + 1) (j' + 1) (by omega) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega, show i + (j' + 1) = i + 1 + j' by omega] at this
    obtain ⟨u, sr, cu, pcu, cop, oth, regs⟩ := ih u5 (i + 1) c5 j5.pc e2 (by omega) e1 e9 ok' apart'
    -- the memory after this iteration
    have m5 : u5.mem = t.mem.write8 (dst + BitVec.ofNat 64 i) (t.mem.read8 (src + BitVec.ofNat 64 i)) := by
      rw [j5.mem, r4.mem, m3, r2.other _ (by decide) (by decide), r2.val1, m2, j1.mem, j1.regs, j1.regs, h9, h1,
        trunc8]
    have e9' : u2.readReg64 (.gpr 9#5) = dst + BitVec.ofNat 64 i := by
      rw [r2.other _ (by decide) (by decide), j1.regs, h9]
    have ne0 : ∀ j', j' < k → dst + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 (i + 1 + j') := by
      intro j' hj' h
      rw [BitVec.add_right_inj] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
    · have := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans sr))))
      simpa only [byteTr, List.cons_append, List.nil_append, Nat.add_zero, h1, e9', j1.regs] using this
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
      rw [regs j a1 a2 a9 a12, j5.regs, r4.other _ a2, o3 _ a9, r2.other _ a12 a1, j1.regs]

/-- The events of `COPY_OUT` at `c`: cursor `K`, `Ctx` `X`, `n` bytes from `src` to `O`;
the byte loop runs when `ctx.write` (`wr`) is not 0. -/
def copyTr (base : BitVec 64) (c : Nat) (S K X src O : BitVec 64) (n : Nat) (wr : BitVec 64) : List Event :=
  [aev base c S false (K + 0#64), pev base (c + 4) S, aev base (c + 8) S true (K + 0#64),
    aev base (c + 12) S false (X + 16#64), pev base (c + 16) S] ++
    (if wr = 0#64 then [] else byteTr base c S src O n 0)

theorem copyTr_length (base : BitVec 64) (c : Nat) (S K X src O : BitVec 64) (n : Nat) (wr : BitVec 64) :
    (copyTr base c S K X src O n wr).length = 5 + (if wr = 0#64 then 0 else 5 * n + 1) := by
  unfold copyTr
  split <;> simp [byteTr_length] <;> omega

/-- `COPY_OUT` at `c` from state `t`: cursor X21 = `K` holding `O`, X2 = `n` bytes from X1 = `src`, `Ctx` X19 = `X`
with `ctx.write` = `wr`. -/
theorem copy_out {c : Nat} (cc : CopyCode c) (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false)
    (f10 : F 10 = false) (f11 : F 11 = false) (f12 : F 12 = false) {t : State} {K X src n O wr : BitVec 64}
    (c0 : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 c)
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X) (h2 : t.readReg64 (.gpr 2#5) = n)
    (h1 : t.readReg64 (.gpr 1#5) = src) (hO : t.mem.read64 (K + 0#64) = O) (hwr : t.mem.read64 (X + 16#64) = wr)
    (rK : t.mem.canRead (K + 0#64) 8 = true) (wK : t.mem.canWrite (K + 0#64) 8 = true)
    (WK : ∀ p, Within (K + 0#64) 8 p → W p) (rX : t.mem.canRead (X + 16#64) 8 = true)
    (XK : ∀ k, k < 8 → ¬Within (K + 0#64) 8 (X + 16#64 + BitVec.ofNat 64 k))
    (bytes : wr ≠ 0#64 → ∀ j, j < n.toNat → s.mem.canRead (src + BitVec.ofNat 64 j) 1 = true ∧
      s.mem.canWrite (O + BitVec.ofNat 64 j) 1 = true ∧ W (O + BitVec.ofNat 64 j) ∧
      ¬Within (K + 0#64) 8 (src + BitVec.ofNat 64 j) ∧ ¬Within (K + 0#64) 8 (O + BitVec.ofNat 64 j))
    (apart : wr ≠ 0#64 → ∀ j j', j < n.toNat → j' < n.toNat → src + BitVec.ofNat 64 j ≠ O + BitVec.ofNat 64 j') :
    ∃ u, Seg base sha ret t u (copyTr base c s.sp K X src O n.toNat wr) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (c + 40) ∧ u.mem.read64 (K + 0#64) = O + n ∧
      (wr ≠ 0#64 → ∀ j, j < n.toNat → u.mem.read8 (O + BitVec.ofNat 64 j) = t.mem.read8 (src + BitVec.ofNat 64 j)) ∧
      (∀ p, ¬Within (K + 0#64) 8 p → (wr ≠ 0#64 → ∀ j, j < n.toNat → p ≠ O + BitVec.ofNat 64 j) →
        u.mem.read8 p = t.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (o := c) (ret := ret) c0 pc (plain_of (d := 0) cc (by omega) (by omega)) cc.w0
    f9 (by decide) (by rw [h21]; exact rK)
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (o := c + 4) (ret := ret) c1 r1.pc (plain_of (d := 4) cc (by omega) (by omega))
    cc.w1 f10 (by decide)
  have e21 : u2.readReg64 (.gpr 21#5) = K := by rw [r2.other _ (by decide), r1.other _ (by decide), h21]
  have e10 : u2.readReg64 (.gpr 10#5) = O + n := by
    rw [r2.val, r1.val, r1.other _ (by decide), h21, hO, h2]
  obtain ⟨u3, s3, c3, pc3, m3, g3, p3⟩ := step_str (o := c + 8) (ret := ret) c2 r2.pc
    (plain_of (d := 8) cc (by omega) (by omega)) cc.w2 (by rw [e21, r2.mem, r1.mem]; exact wK) (by rw [e21]; exact WK)
  have e19 : u3.readReg64 (.gpr 19#5) = X := by
    rw [g3, r2.other _ (by decide), r1.other _ (by decide), h19]
  have mem3 : u3.mem = t.mem.write64 (K + 0#64) (O + n) := by rw [m3, e21, e10, r2.mem, r1.mem]
  have mX : u3.mem.read64 (X + 16#64) = wr := by
    rw [mem3, ← hwr]
    exact read64_congr (fun k hk => read8_write64_out _ _ _ _ (XK k hk))
  obtain ⟨u4, s4, c4, r4⟩ := step_ldr (o := c + 12) (ret := ret) c3 pc3 (plain_of (d := 12) cc (by omega) (by omega))
    cc.w3 f11 (by decide) (by rw [e19, mem3]; exact canRead_write64 _ _ _ _ _ rX)
  have e11 : u4.readReg64 (.gpr 11#5) = wr := by rw [r4.val, e19, mX]
  have regs4 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j a9 a10 a11
    rw [r4.other _ a11, g3, r2.other _ a10, r1.other _ a9]
  have mem4 : u4.mem = t.mem.write64 (K + 0#64) (O + n) := by rw [r4.mem, mem3]
  have pre := s1.trans (s2.trans (s3.trans s4))
  rw [h21, e21, e19] at pre
  by_cases hw : wr = 0#64
  · obtain ⟨u5, s5, c5, j5⟩ := step_cbz_taken (o := c + 16) (d := c + 40) (ret := ret) c4 r4.pc
      (plain_of (d := 16) cc (by omega) (by omega)) cc.w4 (by rw [← BitVec.ofNat_add]) (by rw [e11, hw])
    refine ⟨u5, ?_, c5, j5.pc, ?_, fun h => absurd hw h, ?_, ?_⟩
    · have := pre.trans s5
      simpa only [copyTr, if_pos hw, List.append_nil, List.cons_append, List.nil_append] using this
    · rw [j5.mem, mem4, read64_write64_same]
    · intro p hp _
      rw [j5.mem, mem4, read8_write64_out _ _ _ _ hp]
    · intro j a1 a2 a9 a10 a11 a12
      rw [j5.regs, regs4 j a9 a10 a11]
  · obtain ⟨u5, s5, c5, j5⟩ := step_cbz_next (o := c + 16) (ret := ret) c4 r4.pc
      (plain_of (d := 16) cc (by omega) (by omega)) cc.w4 (by rw [e11]; exact hw)
    have bs := bytes hw
    have e2 : u5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 n.toNat := by
      rw [j5.regs, regs4 _ (by decide) (by decide) (by decide), h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e1 : u5.readReg64 (.gpr 1#5) = src + BitVec.ofNat 64 0 := by
      rw [j5.regs, regs4 _ (by decide) (by decide) (by decide), h1]; simp
    have e9 : u5.readReg64 (.gpr 9#5) = O + BitVec.ofNat 64 0 := by
      rw [j5.regs, r4.other _ (by decide), g3, r2.other _ (by decide), r1.val, h21, hO]; simp
    obtain ⟨u6, s6, c6, pc6, cop, oth, regs6⟩ := byte_loop (ret := ret) cc (src := src) (dst := O) f1 f2 f9 f12
      n.toNat u5 0 c5 (by rw [j5.pc]) e2 n.isLt e1 e9
      (fun j hj => by rw [Nat.zero_add]; exact ⟨(bs j hj).1, (bs j hj).2.1, (bs j hj).2.2.1⟩)
      (fun j j' hj hj' => by rw [Nat.zero_add, Nat.zero_add]; exact apart hw j j' hj hj')
    have mem5 : u5.mem = t.mem.write64 (K + 0#64) (O + n) := by rw [j5.mem, mem4]
    refine ⟨u6, ?_, c6, pc6, ?_, fun _ j hj => ?_, ?_, ?_⟩
    · have := pre.trans (s5.trans s6)
      simpa only [copyTr, if_neg hw, List.cons_append, List.nil_append] using this
    · rw [read64_congr (m := u5.mem) (m' := u6.mem) (fun k hk => oth _ (fun j hj => by
        rw [Nat.zero_add]; intro e; apply (bs j hj).2.2.2.2; rw [← e]; exact within_offset _ _ _ hk (by omega))), mem5,
        read64_write64_same]
    · rw [← Nat.zero_add j, cop j hj, mem5, Nat.zero_add, read8_write64_out _ _ _ _ (bs j hj).2.2.2.1]
    · intro p hK hO'
      rw [oth p (fun j hj => by rw [Nat.zero_add]; exact hO' hw j hj), mem5, read8_write64_out _ _ _ _ hK]
    · intro j a1 a2 a9 a10 a11 a12
      rw [regs6 j a1 a2 a9 a12, j5.regs, regs4 j a9 a10 a11]

end Ssz.ARM64.ssz_encode_value
