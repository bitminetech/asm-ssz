import SszProofs.ARM64.ssz_deserialize_size.Head

/-!
`ssz_deserialize_size` from the size check's fall-through (7324) to the end of SETUP_CTX
(7400): the `Ctx` at scratch + 96 (`nodes`, `fields`, `write` 0, `end` 0, `sha`, `zero`)
and the `sha` ByteList header at scratch + 8. Machine level; the memory after it is `memA`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The `Ctx` address. -/
abbrev cA (s : State) : BitVec 64 := rS s + (0x060#12 : BitVec 12).zeroExtend 64
/-- The `sha` ByteList address. -/
abbrev hA (s : State) : BitVec 64 := rS s + (0x008#12 : BitVec 12).zeroExtend 64
/-- `fields.offset` of the descriptor. -/
abbrev fOff (s : State) : BitVec 64 := (m0 s).read64 (rT s + 24#64)
/-- The zero table: the ADR at 7392. -/
abbrev zA (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 7392 + 0x00000000000003f0#64

/-- The memory after SETUP_CTX. -/
def memA (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((m0 s).write64 (cA s + 0#64) (rT s + nOff s)).write64 (cA s + 8#64) (rT s + fOff s)).write64
    (cA s + 16#64) 0#64).write64 (cA s + 24#64) 0#64).write64 (cA s + 32#64) (hA s)).write64 (hA s + 0#64)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (hA s + 8#64) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64
    (hA s + 16#64) ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (cA s + 40#64) (zA base))

def setTrA (base : BitVec 64) (s : State) : List Event :=
  [pev base 7324 (S0 s), aev base 7328 (S0 s) false (rT s + 8#64), pev base 7332 (S0 s),
   aev base 7336 (S0 s) true (cA s + 0#64), aev base 7340 (S0 s) false (rT s + 24#64), pev base 7344 (S0 s),
   aev base 7348 (S0 s) true (cA s + 8#64), aev base 7352 (S0 s) true (cA s + 16#64),
   aev base 7356 (S0 s) true (cA s + 24#64), pev base 7360 (S0 s), aev base 7364 (S0 s) true (cA s + 32#64),
   pev base 7368 (S0 s), aev base 7372 (S0 s) true (hA s + 0#64), pev base 7376 (S0 s),
   aev base 7380 (S0 s) true (hA s + 8#64), pev base 7384 (S0 s), aev base 7388 (S0 s) true (hA s + 16#64),
   pev base 7392 (S0 s), aev base 7396 (S0 s) true (cA s + 40#64)]

/-- The state at 7324. -/
structure SetIn (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 7324
  mem : u.mem = m0 s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rT s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rB s
  x22 : u.readReg64 (.gpr 22#5) = rZ s
  x23 : u.readReg64 (.gpr 23#5) = rS s

/-- The state at 7400, after SETUP_CTX. -/
structure SetA (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 7400
  mem : u.mem = memA base s
  sp : u.sp = S0 s
  x19 : u.readReg64 (.gpr 19#5) = cA s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rB s
  x22 : u.readReg64 (.gpr 22#5) = rZ s
  x23 : u.readReg64 (.gpr 23#5) = rS s

theorem cA_add (S : BitVec 64) (k : Nat) :
    S + (0x060#12 : BitVec 12).zeroExtend 64 + BitVec.ofNat 64 k = S + BitVec.ofNat 64 (96 + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem hA_add (S : BitVec 64) (k : Nat) :
    S + (0x008#12 : BitVec 12).zeroExtend 64 + BitVec.ofNat 64 k = S + BitVec.ofNat 64 (8 + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem within_sub {S p : BitVec 64} {c n k : Nat} (hc : c + n ≤ k) (hk : k < 2 ^ 63)
    (h : Within (S + BitVec.ofNat 64 c) n p) : Within S k p := by
  unfold Within at *
  have e : p - S = (p - (S + BitVec.ofNat 64 c)) + BitVec.ofNat 64 c := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  omega

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem cw_scr {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 144) :
    t.mem.canWrite (rS s + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 144 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsc k hk)

theorem setup_a {u : State} (c : Ctx base sha (s0 s) F18 W u) (hin : SetIn base s u)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true)
    (hW : ∀ p, Within (rS s) 144 p → W p)
    (ok8 : RdOk (s0 s) W (rT s + 8#64)) (ok24 : RdOk (s0 s) W (rT s + 24#64)) :
    ∃ t, Seg base sha ret u t (setTrA base s) ∧ Ctx base sha (s0 s) F18 W t ∧ SetA base s t := by
  have scW : ∀ {k : Nat}, k + 8 ≤ 144 → ∀ p, Within (rS s + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hW p (within_sub hk (by norm_num) hp)
  -- 7324: x19 := scratch + 96
  obtain ⟨u1, s1, c1, r1⟩ := qstep_addi (ret := ret) c hin.pc (by decide) i7324 (by decide) (by decide)
  have x19_1 : u1.readReg64 (.gpr 19#5) = cA s := by rw [r1.val, hin.x23]
  have x0_1 : u1.readReg64 (.gpr 0#5) = rT s := by rw [r1.other 0#5 (by decide), hin.x0]
  -- 7328..7336: ctx.nodes
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 r1.pc (by decide) i7328 (by decide) (by decide) x0_1 ok8
  obtain ⟨u3, s3, c3, r3⟩ := qstep_addr (ret := ret) c2 r2.pc (by decide) i7332 (by decide) (by decide)
  have x9_3 : u3.readReg64 (.gpr 9#5) = rT s + nOff s := by
    rw [r3.val, r2.other 0#5 (by decide), r2.val, x0_1]
  have x19_3 : u3.readReg64 (.gpr 19#5) = cA s := by
    rw [r3.other 19#5 (by decide), r2.other 19#5 (by decide), x19_1]
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := qstep_str (ret := ret) c3 r3.pc (by decide) i7336
    (by rw [x19_3, cA_add]; exact cw_scr c3 wsc (by omega))
    (fun p hp => by rw [x19_3, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_3] at s4
  rw [x19_3, x9_3] at m4
  have x0_4 : u4.readReg64 (.gpr 0#5) = rT s := by rw [g4, r3.other 0#5 (by decide), r2.other 0#5 (by decide), x0_1]
  -- 7340..7348: ctx.fields
  obtain ⟨u5, s5, c5, r5⟩ := qstep_ld (ret := ret) c4 pc4 (by decide) i7340 (by decide) (by decide) x0_4 ok24
  obtain ⟨u6, s6, c6, r6⟩ := qstep_addr (ret := ret) c5 r5.pc (by decide) i7344 (by decide) (by decide)
  have x9_6 : u6.readReg64 (.gpr 9#5) = rT s + fOff s := by
    rw [r6.val, r5.other 0#5 (by decide), r5.val, x0_4]
  have x19_6 : u6.readReg64 (.gpr 19#5) = cA s := by
    rw [r6.other 19#5 (by decide), r5.other 19#5 (by decide), g4, x19_3]
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := qstep_str (ret := ret) c6 r6.pc (by decide) i7348
    (by rw [x19_6, cA_add]; exact cw_scr c6 wsc (by omega))
    (fun p hp => by rw [x19_6, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_6] at s7
  rw [x19_6, x9_6] at m7
  have x19_7 : u7.readReg64 (.gpr 19#5) = cA s := by rw [g7, x19_6]
  -- 7352, 7356: ctx.write, ctx.end
  obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := qstep_str (ret := ret) c7 pc7 (by decide) i7352
    (by rw [x19_7, cA_add]; exact cw_scr c7 wsc (by omega))
    (fun p hp => by rw [x19_7, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_7] at s8
  rw [x19_7] at m8
  have x19_8 : u8.readReg64 (.gpr 19#5) = cA s := by rw [g8, x19_7]
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := qstep_str (ret := ret) c8 pc8 (by decide) i7356
    (by rw [x19_8, cA_add]; exact cw_scr c8 wsc (by omega))
    (fun p hp => by rw [x19_8, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_8] at s9
  rw [x19_8] at m9
  have x23_9 : u9.readReg64 (.gpr 23#5) = rS s := by
    rw [g9, g8, g7, r6.other 23#5 (by decide), r5.other 23#5 (by decide), g4, r3.other 23#5 (by decide),
      r2.other 23#5 (by decide), r1.other 23#5 (by decide), hin.x23]
  have x19_9 : u9.readReg64 (.gpr 19#5) = cA s := by rw [g9, x19_8]
  -- 7360, 7364: ctx.sha
  obtain ⟨u10, s10, c10, r10⟩ := qstep_addi (ret := ret) c9 pc9 (by decide) i7360 (by decide) (by decide)
  have x9_10 : u10.readReg64 (.gpr 9#5) = hA s := by rw [r10.val, x23_9]
  have x19_10 : u10.readReg64 (.gpr 19#5) = cA s := by rw [r10.other 19#5 (by decide), x19_9]
  obtain ⟨u11, s11, c11, pc11, m11, g11, _⟩ := qstep_str (ret := ret) c10 r10.pc (by decide) i7364
    (by rw [x19_10, cA_add]; exact cw_scr c10 wsc (by omega))
    (fun p hp => by rw [x19_10, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_10] at s11
  rw [x19_10, x9_10] at m11
  have x9_11 : u11.readReg64 (.gpr 9#5) = hA s := by rw [g11, x9_10]
  -- 7368..7388: the sha ByteList header
  obtain ⟨u12, s12, c12, r12⟩ := qstep_movz (ret := ret) c11 pc11 (by decide) i7368 (by decide) (by decide)
  have x9_12 : u12.readReg64 (.gpr 9#5) = hA s := by rw [r12.other 9#5 (by decide), x9_11]
  obtain ⟨u13, s13, c13, pc13, m13, g13, _⟩ := qstep_str (ret := ret) c12 r12.pc (by decide) i7372
    (by rw [x9_12, hA_add]; exact cw_scr c12 wsc (by omega))
    (fun p hp => by rw [x9_12, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_12] at s13
  rw [x9_12, r12.val] at m13
  have x9_13 : u13.readReg64 (.gpr 9#5) = hA s := by rw [g13, x9_12]
  obtain ⟨u14, s14, c14, r14⟩ := qstep_movz (ret := ret) c13 pc13 (by decide) i7376 (by decide) (by decide)
  have x9_14 : u14.readReg64 (.gpr 9#5) = hA s := by rw [r14.other 9#5 (by decide), x9_13]
  obtain ⟨u15, s15, c15, pc15, m15, g15, _⟩ := qstep_str (ret := ret) c14 r14.pc (by decide) i7380
    (by rw [x9_14, hA_add]; exact cw_scr c14 wsc (by omega))
    (fun p hp => by rw [x9_14, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_14] at s15
  rw [x9_14, r14.val] at m15
  have x9_15 : u15.readReg64 (.gpr 9#5) = hA s := by rw [g15, x9_14]
  obtain ⟨u16, s16, c16, r16⟩ := qstep_movz (ret := ret) c15 pc15 (by decide) i7384 (by decide) (by decide)
  have x9_16 : u16.readReg64 (.gpr 9#5) = hA s := by rw [r16.other 9#5 (by decide), x9_15]
  obtain ⟨u17, s17, c17, pc17, m17, g17, _⟩ := qstep_str (ret := ret) c16 r16.pc (by decide) i7388
    (by rw [x9_16, hA_add]; exact cw_scr c16 wsc (by omega))
    (fun p hp => by rw [x9_16, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_16] at s17
  rw [x9_16, r16.val] at m17
  -- 7392, 7396: ctx.zero
  obtain ⟨u18, s18, c18, r18⟩ := qstep_adr (ret := ret) c17 pc17 (by decide) i7392 (by decide) (by decide)
  have x9_18 : u18.readReg64 (.gpr 9#5) = zA base := by rw [r18.val, pc17] <;> rfl
  have x19_18 : u18.readReg64 (.gpr 19#5) = cA s := by
    rw [r18.other 19#5 (by decide), g17, r16.other 19#5 (by decide), g15, r14.other 19#5 (by decide), g13,
      r12.other 19#5 (by decide), g11, x19_10]
  obtain ⟨u19, s19, c19, pc19, m19, g19, _⟩ := qstep_str (ret := ret) c18 r18.pc (by decide) i7396
    (by rw [x19_18, cA_add]; exact cw_scr c18 wsc (by omega))
    (fun p hp => by rw [x19_18, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_18] at s19
  rw [x19_18, x9_18] at m19
  -- the kept registers from u10 to u19
  have k19 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → u19.readReg64 (.gpr j) = u9.readReg64 (.gpr j) := by
    intro j h9 h10
    rw [g19, r18.other j h9, g17, r16.other j h10, g15, r14.other j h10, g13, r12.other j h10, g11, r10.other j h9]
  have k9 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h9 h19
    rw [g9, g8, g7, r6.other j h9, r5.other j h9, g4, r3.other j h9, r2.other j h9, r1.other j h19]
  have mem19 : u19.mem = memA base s := by
    rw [m19, r18.mem, m17, r16.mem, m15, r14.mem, m13, r12.mem]
    rw [m11, r10.mem, m9, m8, m7, r6.mem, r5.mem, m4, r3.mem, r2.mem, r1.mem, hin.mem]
    rfl
  refine ⟨u19, ?_, c19, ⟨pc19, mem19, c19.sp, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans
      s19)))))))))))))))))
    simp only [setTrA, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [g19, x19_18]
  · rw [k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x20]
  · rw [k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x21]
  · rw [k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x22]
  · rw [k19 _ (by decide) (by decide), x23_9]

end Ssz.ARM64.ssz_deserialize_size
