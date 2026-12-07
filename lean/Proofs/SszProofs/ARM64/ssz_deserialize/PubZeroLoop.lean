import SszProofs.ARM64.ssz_deserialize.ZeroLoop

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Bridge
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The byte-tail loop's fetches and write addresses, in execution order. -/
def zeroByteEvents (base sp : BitVec 64) : Nat → Nat → List Event
  | _, 0 => [pev base 8112 sp, pev base 8116 sp]
  | a, n + 1 =>
    [pev base 8112 sp, pev base 8116 sp, bev base 8120 sp true (BitVec.ofNat 64 a) 1,
      pev base 8124 sp] ++ zeroByteEvents base sp (a + 1) n

/-- The word loop's fetches and write addresses, in execution order. -/
def zeroWordEvents (base sp : BitVec 64) : Nat → Nat → List Event
  | _, 0 => [pev base 8092 sp, pev base 8096 sp, pev base 8100 sp]
  | a, n + 1 =>
    [pev base 8092 sp, pev base 8096 sp, pev base 8100 sp, aev base 8104 sp true (BitVec.ofNat 64 a),
      pev base 8108 sp] ++ zeroWordEvents base sp (a + 8) n

def clearEvents (base sp : BitVec 64) (a v N : Nat) : List Event :=
  let n := v + N - a
  ([pev base 8088 sp] ++ zeroWordEvents base sp a (n / 8)) ++
    zeroByteEvents base sp (a + 8 * (n / 8)) (n % 8)

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

/-- The byte loop. -/
theorem zero1_trace (hp : ∀ o, P (pev base o (S0 s))) :
    ∀ (n : Nat) (u : State) (a : Nat), a + n < 2 ^ 64 →
    Ctx base sha (s0 s) F18 W u → u.pc = base + BitVec.ofNat 64 8112 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a → u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a + n) →
    (∀ x, a ≤ x → x < a + n → P (bev base 8120 (S0 s) true (BitVec.ofNat 64 x) 1)) →
    (∀ x, a ≤ x → x < a + n → W (BitVec.ofNat 64 x)) →
    (∀ x, a ≤ x → x < a + n → (s0 s).mem.canWrite (BitVec.ofNat 64 x) 1 = true) →
    ∃ t, PcTrace base sha ret P (4 * n + 2) u t (zeroByteEvents base (S0 s) a n) ∧ Ctx base sha (s0 s) F18 W t ∧
      t.pc = base + BitVec.ofNat 64 8128 ∧ t.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (a + n) ∧
      t.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a + n) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧ ZF u.mem t.mem a n := by
  intro n
  induction n with
  | zero =>
    intro u a hlt c pc x11 x12 _ _ _
    obtain ⟨u1, s1, c1, f1⟩ := qstep_cmp (ret := ret) c pc (by decide) i8112
    obtain ⟨u2, s2, c2, j2⟩ := qstep_bcond_taken (ret := ret) (d := 8128) c1 f1.pc (by decide) i8116 (by decide)
      (by
        rw [f1.pstate, cs_sub, x11, x12, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp)
    refine ⟨u2, ((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))), c2, j2.pc, ?_, ?_, fun j _ => ?_, ?_⟩
    · rw [j2.regs, f1.regs, x11]; rfl
    · rw [j2.regs, f1.regs, x12]
    · rw [j2.regs, f1.regs]
    · rw [j2.mem, f1.mem]; simpa using ZF.refl u.mem a
  | succ n ih =>
    intro u a hlt c pc x11 x12 hP hW hcw
    obtain ⟨u1, s1, c1, f1⟩ := qstep_cmp (ret := ret) c pc (by decide) i8112
    obtain ⟨u2, s2, c2, j2⟩ := qstep_bcond_next (ret := ret) c1 f1.pc (by decide) i8116
      (by
        rw [f1.pstate, cs_sub, x11, x12, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp)
    have x11_2 : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a := by rw [j2.regs, f1.regs, x11]
    have cw : u2.mem.canWrite (u2.readReg64 (.gpr 11#5)) 1 = true := by
      rw [x11_2, (c2.keep _).2]; exact hcw a (by omega) (by omega)
    obtain ⟨u3, s3, c3, m3, pc3, x11_3, g3, ps3⟩ := qstep_strb_post_r (ret := ret) c2 j2.pc (by decide) i8120
      (by decide) (by decide) cw (by rw [x11_2]; exact hW a (by omega) (by omega))
    rw [x11_2] at s3 m3 x11_3
    obtain ⟨u4, s4, c4, j4⟩ := qstep_b (ret := ret) (d := 8112) c3 pc3 (by decide) i8124 (by decide)
    have x11_4 : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (a + 1) := by
      rw [j4.regs, x11_3, ← BitVec.ofNat_add]
    have x12_4 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((a + 1) + n) := by
      rw [j4.regs, g3 _ (by decide), j2.regs, f1.regs, x12, show a + 1 + n = a + (n + 1) by omega]
    obtain ⟨t, pt, ct, tpc, t11, t12, tk, tz⟩ := ih u4 (a + 1) (by omega) c4 j4.pc x11_4 x12_4
      (fun x h1 h2 => hP x (by omega) (by omega)) (fun x h1 h2 => hW x (by omega) (by omega))
      (fun x h1 h2 => hcw x (by omega) (by omega))
    have z4 : ZF u.mem u4.mem a 1 := by
      have e : u4.mem = u.mem.write8 (BitVec.ofNat 64 a) 0#8 := by
        rw [j4.mem, m3, j2.mem, f1.mem]
        rfl
      rw [e]; exact zf_write8 _ (by omega)
    refine ⟨t, ((((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hP a (by omega) (by omega)))).trans
      (PcTrace.one s4 (hp _))).trans pt |>.mono (by omega), ct, tpc, ?_, ?_, fun j hj => ?_, ?_⟩
    · rw [t11]; congr 1; omega
    · rw [t12]; congr 1; omega
    · rw [tk j hj, j4.regs, g3 j hj, j2.regs, f1.regs]
    · have := z4.trans tz
      rwa [Nat.add_comm 1 n] at this

/-- The 64-bit loop. -/
theorem zero8_trace (hp : ∀ o, P (pev base o (S0 s))) :
    ∀ (m : Nat) (u : State) (a r : Nat), a + 8 * m + r < 2 ^ 64 → r < 8 →
    Ctx base sha (s0 s) F18 W u → u.pc = base + BitVec.ofNat 64 8092 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a → u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a + 8 * m + r) →
    (∀ x, a ≤ x → x + 8 ≤ a + 8 * m → P (aev base 8104 (S0 s) true (BitVec.ofNat 64 x))) →
    (∀ x, a ≤ x → x < a + 8 * m → W (BitVec.ofNat 64 x)) →
    (∀ x, a ≤ x → x < a + 8 * m → (s0 s).mem.canWrite (BitVec.ofNat 64 x) 1 = true) →
    ∃ t, PcTrace base sha ret P (5 * m + 3) u t (zeroWordEvents base (S0 s) a m) ∧ Ctx base sha (s0 s) F18 W t ∧
      t.pc = base + BitVec.ofNat 64 8112 ∧ t.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (a + 8 * m) ∧
      t.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a + 8 * m + r) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 13#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      ZF u.mem t.mem a (8 * m) := by
  intro m
  induction m with
  | zero =>
    intro u a r hlt hr c pc x11 x12 _ _ _
    obtain ⟨u1, s1, c1, r1⟩ := qstep_subr (ret := ret) c pc (by decide) i8092 (by decide) (by decide)
    obtain ⟨u2, s2, c2, f2⟩ := qstep_cmpi (ret := ret) c1 r1.pc (by decide) i8096
    have x13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 r := by
      rw [r1.val, x11, x12, ofNat_sub_nat (by omega) (by omega)]
      congr 1; omega
    obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_taken (ret := ret) (d := 8112) c2 f2.pc (by decide) i8100 (by decide)
      (by
        rw [f2.pstate, cc_sub, x13, eight_imm, toNat_ofNat_lt (by omega)]
        simp; omega)
    refine ⟨u3, ((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hp _)) |>.mono (by omega), c3, j3.pc,
      ?_, ?_, fun j h11 h13 => ?_, ?_⟩
    · rw [j3.regs, f2.regs, r1.other 11#5 (by decide), x11]; rfl
    · rw [j3.regs, f2.regs, r1.other 12#5 (by decide), x12]
    · rw [j3.regs, f2.regs, r1.other j h13]
    · rw [j3.mem, f2.mem, r1.mem]; simpa using ZF.refl u.mem a
  | succ m ih =>
    intro u a r hlt hr c pc x11 x12 hP hW hcw
    obtain ⟨u1, s1, c1, r1⟩ := qstep_subr (ret := ret) c pc (by decide) i8092 (by decide) (by decide)
    obtain ⟨u2, s2, c2, f2⟩ := qstep_cmpi (ret := ret) c1 r1.pc (by decide) i8096
    have x13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (8 * (m + 1) + r) := by
      rw [r1.val, x11, x12, ofNat_sub_nat (by omega) (by omega)]
      congr 1; omega
    obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_next (ret := ret) c2 f2.pc (by decide) i8100
      (by
        rw [f2.pstate, cc_sub, x13, eight_imm, toNat_ofNat_lt (by omega)]
        simp; omega)
    have x11_3 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a := by
      rw [j3.regs, f2.regs, r1.other 11#5 (by decide), x11]
    have cw : u3.mem.canWrite (u3.readReg64 (.gpr 11#5)) 8 = true := by
      rw [x11_3]
      apply cw8 _ _ (by omega)
      intro k hk
      rw [(c3.keep _).2]; exact hcw (a + k) (by omega) (by omega)
    obtain ⟨u4, s4, c4, m4, pc4, x11_4, g4, ps4⟩ := qstep_str_post64 (ret := ret) c3 j3.pc (by decide) i8104
      (by decide) (by decide) cw (by rw [x11_3]; exact region8 (by omega) (fun x h1 h2 => hW x (by omega) (by omega)))
    rw [x11_3] at s4 m4 x11_4
    obtain ⟨u5, s5, c5, j5⟩ := qstep_b (ret := ret) (d := 8092) c4 pc4 (by decide) i8108 (by decide)
    have x11_5 : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (a + 8) := by
      rw [j5.regs, x11_4, ← BitVec.ofNat_add]
    have x12_5 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((a + 8) + 8 * m + r) := by
      rw [j5.regs, g4 _ (by decide), j3.regs, f2.regs, r1.other 12#5 (by decide), x12,
        show a + 8 + 8 * m + r = a + 8 * (m + 1) + r by omega]
    obtain ⟨t, pt, ct, tpc, t11, t12, tk, tz⟩ := ih u5 (a + 8) r (by omega) hr c5 j5.pc x11_5 x12_5
      (fun x h1 h2 => hP x (by omega) (by omega)) (fun x h1 h2 => hW x (by omega) (by omega))
      (fun x h1 h2 => hcw x (by omega) (by omega))
    have z5 : ZF u.mem u5.mem a 8 := by
      have e : u5.mem = u.mem.write64 (BitVec.ofNat 64 a) 0#64 := by
        rw [j5.mem, m4, j3.mem, f2.mem, r1.mem]
        rfl
      rw [e]; exact zf_write64 _ (by omega)
    refine ⟨t, ((((((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hp _))).trans
      (PcTrace.one s4 (hP a (by omega) (by omega)))).trans (PcTrace.one s5 (hp _))).trans pt).mono (by omega),
      ct, tpc, ?_, ?_, fun j h11 h13 => ?_, ?_⟩
    · rw [t11]; congr 1; omega
    · rw [t12]; congr 1; omega
    · rw [tk j h11 h13, j5.regs, g4 j h11, j3.regs, f2.regs, r1.other j h13]
    · have := z5.trans tz
      rwa [show 8 + 8 * m = 8 * (m + 1) by omega] at this

/-- The whole fill, 8088 to 8128: `x11 = a`, `x22 = v`, `x26 = N`, `a ≤ v + N`: `[a, v + N)` becomes 0. -/
theorem zero_all_trace (hp : ∀ o, P (pev base o (S0 s))) (u : State) (a v N : Nat) (hlt : v + N < 2 ^ 64)
    (hav : a ≤ v + N) (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 8088)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a) (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v)
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 N)
    (hP8 : ∀ x, a ≤ x → x + 8 ≤ v + N → P (aev base 8104 (S0 s) true (BitVec.ofNat 64 x)))
    (hP1 : ∀ x, a ≤ x → x < v + N → P (bev base 8120 (S0 s) true (BitVec.ofNat 64 x) 1))
    (hW : ∀ x, a ≤ x → x < v + N → W (BitVec.ofNat 64 x))
    (hcw : ∀ x, a ≤ x → x < v + N → (s0 s).mem.canWrite (BitVec.ofNat 64 x) 1 = true) :
    ∃ t, PcTrace base sha ret P (v + N - a + 27) u t (clearEvents base (S0 s) a v N) ∧ Ctx base sha (s0 s) F18 W t ∧
      t.pc = base + BitVec.ofNat 64 8128 ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      ZF u.mem t.mem a (v + N - a) := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_addr (ret := ret) c pc (by decide) i8088 (by decide) (by decide)
  have x12 : u1.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (v + N) := by
    rw [r1.val, x22, x26, ← BitVec.ofNat_add]
  have x11_1 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 a := by rw [r1.other 11#5 (by decide), x11]
  have hn : v + N - a = 8 * ((v + N - a) / 8) + (v + N - a) % 8 := by omega
  obtain ⟨u2, pt2, c2, pc2, x11_2, x12_2, k2, z2⟩ := zero8_trace (ret := ret) hp ((v + N - a) / 8) u1 a ((v + N - a) % 8)
    (by omega) (by omega) c1 r1.pc x11_1 (by rw [x12]; exact congrArg (BitVec.ofNat 64) (by omega))
    (fun x h1 h2 => hP8 x h1 (by omega)) (fun x h1 h2 => hW x h1 (by omega)) (fun x h1 h2 => hcw x h1 (by omega))
  obtain ⟨u3, pt3, c3, pc3, x11_3, x12_3, k3, z3⟩ := zero1_trace (ret := ret) hp ((v + N - a) % 8) u2 (a + 8 * ((v + N - a) / 8))
    (by omega) c2 pc2 x11_2 (by rw [x12_2])
    (fun x h1 h2 => hP1 x (by omega) (by omega)) (fun x h1 h2 => hW x (by omega) (by omega))
    (fun x h1 h2 => hcw x (by omega) (by omega))
  refine ⟨u3, ((PcTrace.one s1 (hp _)).trans pt2).trans pt3 |>.mono (by omega), c3, pc3, fun j h11 h12 h13 => ?_, ?_⟩
  · rw [k3 j h11, k2 j h11 h13, r1.other j h12]
  · have := z2.trans z3
    rw [r1.mem] at this
    rwa [← hn] at this

end Ssz.ARM64.ssz_deserialize
