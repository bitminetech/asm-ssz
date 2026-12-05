import SszProofs.ARM64.ssz_serialize_size.Head

/-!
`ssz_serialize_size` and `ssz_serialize` from the size check's fall-through (`o0 + 76`) to
the first BL to `ssz_encode_value` (`o0 + 200`): SETUP_CTX (the `Ctx` at scratch + 96, the
`sha` ByteList at scratch + 8, `ctx.zero` := the table at text 8400), the slot at SP + 96,
the cursor word at SP + 128 := 0, and the arguments. Machine level; the memory at the BL is
`memB`.
-/

namespace Ssz.ARM64.ssz_serialize_size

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
/-- The zero table (text 8400). -/
abbrev zA (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 8400
/-- The root node's `ssz_size`. -/
abbrev szz (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 24#64)
/-- The slot's form: 2 when `ssz_size` is 0, else 0. -/
abbrev formV (s : State) : BitVec 64 :=
  (if (subFlags (szz s) ((0x000#12 : BitVec 12).zeroExtend 64)).z = true then 1#64 else 0#64) <<< 1

/-- The memory at the first BL to `ssz_encode_value`. -/
def memB (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((((((m0 s).write64 (cA s + 0#64) (rT s + nOff s)).write64 (cA s + 8#64) (rT s + fOff s)).write64
    (cA s + 16#64) 0#64).write64 (cA s + 24#64) 0#64).write64 (cA s + 32#64) (hA s)).write64 (hA s + 0#64)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (hA s + 8#64) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64
    (hA s + 16#64) ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (cA s + 40#64) (zA base)).write64
    (S0 s + 0x60#64) (rV s)).write64 (S0 s + 0x68#64) (rV s)).write64 (S0 s + 0x70#64) (formV s)).write64
    (S0 s + 0x80#64) 0#64)

def setTr (o0 : Nat) (base : BitVec 64) (s : State) : List Event :=
  [pev base (o0 + 76) (S0 s), aev base (o0 + 80) (S0 s) false (rT s + 8#64), pev base (o0 + 84) (S0 s),
   aev base (o0 + 88) (S0 s) true (cA s + 0#64), aev base (o0 + 92) (S0 s) false (rT s + 24#64), pev base (o0 + 96) (S0 s),
   aev base (o0 + 100) (S0 s) true (cA s + 8#64), aev base (o0 + 104) (S0 s) true (cA s + 16#64),
   aev base (o0 + 108) (S0 s) true (cA s + 24#64), pev base (o0 + 112) (S0 s), aev base (o0 + 116) (S0 s) true (cA s + 32#64),
   pev base (o0 + 120) (S0 s), aev base (o0 + 124) (S0 s) true (hA s + 0#64), pev base (o0 + 128) (S0 s),
   aev base (o0 + 132) (S0 s) true (hA s + 8#64), pev base (o0 + 136) (S0 s), aev base (o0 + 140) (S0 s) true (hA s + 16#64),
   pev base (o0 + 144) (S0 s), aev base (o0 + 148) (S0 s) true (cA s + 40#64),
   aev base (o0 + 152) (S0 s) true (S0 s + 0x60#64), aev base (o0 + 156) (S0 s) true (S0 s + 0x68#64),
   aev base (o0 + 160) (S0 s) false (nodeA s + 24#64), pev base (o0 + 164) (S0 s), pev base (o0 + 168) (S0 s),
   pev base (o0 + 172) (S0 s), aev base (o0 + 176) (S0 s) true (S0 s + 0x70#64),
   aev base (o0 + 180) (S0 s) true (S0 s + 0x80#64), pev base (o0 + 184) (S0 s),
   pev base (o0 + 188) (S0 s), pev base (o0 + 192) (S0 s), pev base (o0 + 196) (S0 s)]

/-- The state at `o0 + 76`. -/
structure SetIn (o0 : Nat) (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o0 + 76)
  mem : u.mem = m0 s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rT s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rX s
  x23 : u.readReg64 (.gpr 23#5) = rS s

/-- The state at the first BL to `ssz_encode_value`. -/
structure SetOut (o0 : Nat) (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o0 + 200)
  mem : u.mem = memB base s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = cA s
  x1 : u.readReg64 (.gpr 1#5) = nodeA s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + (0x060#12 : BitVec 12).zeroExtend 64
  x3 : u.readReg64 (.gpr 3#5) = S0 s + (0x080#12 : BitVec 12).zeroExtend 64
  x19 : u.readReg64 (.gpr 19#5) = cA s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rX s
  x23 : u.readReg64 (.gpr 23#5) = rS s

theorem adr_eq {o0 : Nat} (h : Off o0) : BitVec.ofNat 64 (o0 + 144) + adO o0 = BitVec.ofNat 64 8400 := by
  rcases h with rfl | rfl <;> rfl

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

theorem slotOffA (S : BitVec 64) : S + 0x60#64 = S + 96#64 + BitVec.ofNat 64 0 := by rw [BitVec.add_assoc]; rfl
theorem slotOffB (S : BitVec 64) : S + 0x68#64 = S + 96#64 + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
theorem slotOffC (S : BitVec 64) : S + 0x70#64 = S + 96#64 + BitVec.ofNat 64 16 := by rw [BitVec.add_assoc]; rfl
theorem slotOffD (S : BitVec 64) : S + 0x80#64 = S + 96#64 + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl

variable {o0 : Nat} {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem cw_scr {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 144) :
    t.mem.canWrite (rS s + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 144 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsc k hk)

theorem cw_slot {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsl : ∀ k, k < 48 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 48) :
    t.mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 48 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsl k hk)

theorem setup_steps (h : Off o0) {u : State} (c : Ctx base sha (s0 s) F18 W u) (hin : SetIn o0 base s u)
    (al : (S0 s).toNat % 16 = 0)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true)
    (hW : ∀ p, Within (rS s) 144 p → W p)
    (wsl : ∀ k, k < 48 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true)
    (hWs : ∀ p, Within (S0 s + 96#64) 48 p → W p)
    (ok8 : RdOk (s0 s) W (rT s + 8#64)) (ok24 : RdOk (s0 s) W (rT s + 24#64))
    (okZ : RdOk (s0 s) W (nodeA s + 24#64)) :
    ∃ t, Seg base sha ret u t (setTr o0 base s) ∧ Ctx base sha (s0 s) F18 W t ∧ SetOut o0 base s t := by
  have scW : ∀ {k : Nat}, k + 8 ≤ 144 → ∀ p, Within (rS s + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hW p (within_sub hk (by norm_num) hp)
  have slW : ∀ {k : Nat}, k + 8 ≤ 48 → ∀ p, Within (S0 s + 96#64 + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hWs p (within_sub (k := 48) (by omega) (by norm_num) hp)
  have spS : ∀ k : Nat, S0 s + BitVec.ofNat 64 (96 + k) = S0 s + 96#64 + BitVec.ofNat 64 k := fun k => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  -- 6492: x19 := scratch + 96
  obtain ⟨u1, s1, c1, r1⟩ := zstep_addi (ret := ret) c hin.pc (by zp) (c76 h) (by decide) (by decide)
  have x19_1 : u1.readReg64 (.gpr 19#5) = cA s := by rw [r1.val, hin.x23]
  have x0_1 : u1.readReg64 (.gpr 0#5) = rT s := by rw [r1.other 0#5 (by decide), hin.x0]
  -- 6496..6504: ctx.nodes
  obtain ⟨u2, s2, c2, r2⟩ := zstep_ld (ret := ret) c1 r1.pc (by zp) (c80 h) (by decide) (by decide) x0_1 ok8
  obtain ⟨u3, s3, c3, r3⟩ := zstep_addr (ret := ret) c2 r2.pc (by zp) (c84 h) (by decide) (by decide)
  have x9_3 : u3.readReg64 (.gpr 9#5) = rT s + nOff s := by
    rw [r3.val, r2.other 0#5 (by decide), r2.val, x0_1]
  have x19_3 : u3.readReg64 (.gpr 19#5) = cA s := by
    rw [r3.other 19#5 (by decide), r2.other 19#5 (by decide), x19_1]
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := zstep_str (ret := ret) c3 r3.pc (by zp) (c88 h)
    (by rw [x19_3, cA_add]; exact cw_scr c3 wsc (by omega))
    (fun p hp => by rw [x19_3, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_3] at s4
  rw [x19_3, x9_3] at m4
  have x0_4 : u4.readReg64 (.gpr 0#5) = rT s := by rw [g4, r3.other 0#5 (by decide), r2.other 0#5 (by decide), x0_1]
  -- 6508..6516: ctx.fields
  obtain ⟨u5, s5, c5, r5⟩ := zstep_ld (ret := ret) c4 pc4 (by zp) (c92 h) (by decide) (by decide) x0_4 ok24
  obtain ⟨u6, s6, c6, r6⟩ := zstep_addr (ret := ret) c5 r5.pc (by zp) (c96 h) (by decide) (by decide)
  have x9_6 : u6.readReg64 (.gpr 9#5) = rT s + fOff s := by
    rw [r6.val, r5.other 0#5 (by decide), r5.val, x0_4]
  have x19_6 : u6.readReg64 (.gpr 19#5) = cA s := by
    rw [r6.other 19#5 (by decide), r5.other 19#5 (by decide), g4, x19_3]
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := zstep_str (ret := ret) c6 r6.pc (by zp) (c100 h)
    (by rw [x19_6, cA_add]; exact cw_scr c6 wsc (by omega))
    (fun p hp => by rw [x19_6, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_6] at s7
  rw [x19_6, x9_6] at m7
  have x19_7 : u7.readReg64 (.gpr 19#5) = cA s := by rw [g7, x19_6]
  -- 6520, 6524: ctx.write, ctx.end
  obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := zstep_str (ret := ret) c7 pc7 (by zp) (c104 h)
    (by rw [x19_7, cA_add]; exact cw_scr c7 wsc (by omega))
    (fun p hp => by rw [x19_7, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_7] at s8
  rw [x19_7] at m8
  have x19_8 : u8.readReg64 (.gpr 19#5) = cA s := by rw [g8, x19_7]
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := zstep_str (ret := ret) c8 pc8 (by zp) (c108 h)
    (by rw [x19_8, cA_add]; exact cw_scr c8 wsc (by omega))
    (fun p hp => by rw [x19_8, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_8] at s9
  rw [x19_8] at m9
  have x23_9 : u9.readReg64 (.gpr 23#5) = rS s := by
    rw [g9, g8, g7, r6.other 23#5 (by decide), r5.other 23#5 (by decide), g4, r3.other 23#5 (by decide),
      r2.other 23#5 (by decide), r1.other 23#5 (by decide), hin.x23]
  have x19_9 : u9.readReg64 (.gpr 19#5) = cA s := by rw [g9, x19_8]
  -- 6528, 6532: ctx.sha
  obtain ⟨u10, s10, c10, r10⟩ := zstep_addi (ret := ret) c9 pc9 (by zp) (c112 h) (by decide) (by decide)
  have x9_10 : u10.readReg64 (.gpr 9#5) = hA s := by rw [r10.val, x23_9]
  have x19_10 : u10.readReg64 (.gpr 19#5) = cA s := by rw [r10.other 19#5 (by decide), x19_9]
  obtain ⟨u11, s11, c11, pc11, m11, g11, _⟩ := zstep_str (ret := ret) c10 r10.pc (by zp) (c116 h)
    (by rw [x19_10, cA_add]; exact cw_scr c10 wsc (by omega))
    (fun p hp => by rw [x19_10, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_10] at s11
  rw [x19_10, x9_10] at m11
  have x9_11 : u11.readReg64 (.gpr 9#5) = hA s := by rw [g11, x9_10]
  -- 6536..6556: the sha ByteList header
  obtain ⟨u12, s12, c12, r12⟩ := zstep_movz (ret := ret) c11 pc11 (by zp) (c120 h) (by decide) (by decide)
  have x9_12 : u12.readReg64 (.gpr 9#5) = hA s := by rw [r12.other 9#5 (by decide), x9_11]
  obtain ⟨u13, s13, c13, pc13, m13, g13, _⟩ := zstep_str (ret := ret) c12 r12.pc (by zp) (c124 h)
    (by rw [x9_12, hA_add]; exact cw_scr c12 wsc (by omega))
    (fun p hp => by rw [x9_12, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_12] at s13
  rw [x9_12, r12.val] at m13
  have x9_13 : u13.readReg64 (.gpr 9#5) = hA s := by rw [g13, x9_12]
  obtain ⟨u14, s14, c14, r14⟩ := zstep_movz (ret := ret) c13 pc13 (by zp) (c128 h) (by decide) (by decide)
  have x9_14 : u14.readReg64 (.gpr 9#5) = hA s := by rw [r14.other 9#5 (by decide), x9_13]
  obtain ⟨u15, s15, c15, pc15, m15, g15, _⟩ := zstep_str (ret := ret) c14 r14.pc (by zp) (c132 h)
    (by rw [x9_14, hA_add]; exact cw_scr c14 wsc (by omega))
    (fun p hp => by rw [x9_14, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_14] at s15
  rw [x9_14, r14.val] at m15
  have x9_15 : u15.readReg64 (.gpr 9#5) = hA s := by rw [g15, x9_14]
  obtain ⟨u16, s16, c16, r16⟩ := zstep_movz (ret := ret) c15 pc15 (by zp) (c136 h) (by decide) (by decide)
  have x9_16 : u16.readReg64 (.gpr 9#5) = hA s := by rw [r16.other 9#5 (by decide), x9_15]
  obtain ⟨u17, s17, c17, pc17, m17, g17, _⟩ := zstep_str (ret := ret) c16 r16.pc (by zp) (c140 h)
    (by rw [x9_16, hA_add]; exact cw_scr c16 wsc (by omega))
    (fun p hp => by rw [x9_16, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_16] at s17
  rw [x9_16, r16.val] at m17
  -- 6560, 6564: ctx.zero
  obtain ⟨u18, s18, c18, r18⟩ := zstep_adr (ret := ret) c17 pc17 (by zp) (c144 h) (by decide) (by decide)
  have x9_18 : u18.readReg64 (.gpr 9#5) = zA base := by rw [r18.val, pc17, BitVec.add_assoc, adr_eq h]
  have x19_18 : u18.readReg64 (.gpr 19#5) = cA s := by
    rw [r18.other 19#5 (by decide), g17, r16.other 19#5 (by decide), g15, r14.other 19#5 (by decide), g13,
      r12.other 19#5 (by decide), g11, x19_10]
  obtain ⟨u19, s19, c19, pc19, m19, g19, _⟩ := zstep_str (ret := ret) c18 r18.pc (by zp) (c148 h)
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
  have x21_19 : u19.readReg64 (.gpr 21#5) = rV s := by
    rw [k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x21]
  have sp19 : u19.sp = S0 s := c19.sp
  -- 6568, 6572: slot.p, slot.b
  obtain ⟨u20, s20, c20, pc20, m20, g20, sp20⟩ := zstep_str_sp (ret := ret) c19 pc19 (by zp) (c152 h)
    (by rw [sp19]; exact al) (by rw [sp19, slotOffA]; exact cw_slot c19 wsl (by omega))
    (fun p hp => by rw [sp19, slotOffA] at hp; exact slW (by omega) p hp)
  rw [sp19] at s20
  rw [sp19, x21_19] at m20
  have sp20' : u20.sp = S0 s := by rw [sp20, sp19]
  have x21_20 : u20.readReg64 (.gpr 21#5) = rV s := by rw [g20, x21_19]
  obtain ⟨u21, s21, c21, pc21, m21, g21, sp21⟩ := zstep_str_sp (ret := ret) c20 pc20 (by zp) (c156 h)
    (by rw [sp20']; exact al) (by rw [sp20', slotOffB]; exact cw_slot c20 wsl (by omega))
    (fun p hp => by rw [sp20', slotOffB] at hp; exact slW (by omega) p hp)
  rw [sp20'] at s21
  rw [sp20', x21_20] at m21
  have sp21' : u21.sp = S0 s := by rw [sp21, sp20']
  have x20_21 : u21.readReg64 (.gpr 20#5) = nodeA s := by
    rw [g21, g20, k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x20]
  -- 6576..6592: slot.form
  obtain ⟨u22, s22, c22, r22⟩ := zstep_ld (ret := ret) c21 pc21 (by zp) (c160 h) (by decide) (by decide) x20_21 okZ
  obtain ⟨u23, s23, c23, f23⟩ := zstep_cmpi (ret := ret) c22 r22.pc (by zp) (c164 h)
  obtain ⟨u24, s24, c24, r24⟩ := zstep_cset (ret := ret) c23 f23.pc (by zp) (c168 h) (by decide) (by decide)
  obtain ⟨u25, s25, c25, r25⟩ := zstep_lsl1 (ret := ret) c24 r24.pc (by zp) (c172 h) (by decide) (by decide)
  have x11_25 : u25.readReg64 (.gpr 11#5) = formV s := by
    rw [r25.val, r24.val, f23.pstate, r22.val]
  have sp25 : u25.sp = S0 s := c25.sp
  obtain ⟨u26, s26, c26, pc26, m26, g26, _⟩ := zstep_str_sp (ret := ret) c25 r25.pc (by zp) (c176 h)
    (by rw [sp25]; exact al) (by rw [sp25, slotOffC]; exact cw_slot c25 wsl (by omega))
    (fun p hp => by rw [sp25, slotOffC] at hp; exact slW (by omega) p hp)
  rw [sp25] at s26
  rw [sp25, x11_25] at m26
  -- the kept registers from u21 to u26
  have k26 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → u26.readReg64 (.gpr j) = u19.readReg64 (.gpr j) := by
    intro j h10 h11
    rw [g26, r25.other j h11, r24.other j h11, f23.regs, r22.other j h10, g21, g20]
  have x23_26 : u26.readReg64 (.gpr 23#5) = rS s := by
    rw [k26 _ (by decide) (by decide), k19 _ (by decide) (by decide), x23_9]
  have sp26 : u26.sp = S0 s := c26.sp
  -- o0 + 180: the cursor word := 0
  obtain ⟨u27, s27, c27, pc27, m27, g27, _⟩ := zstep_str_sp (ret := ret) c26 pc26 (by zp) (c180 h)
    (by rw [sp26]; exact al) (by rw [sp26, slotOffD]; exact cw_slot c26 wsl (by omega))
    (fun p hp => by rw [sp26, slotOffD] at hp; exact slW (by omega) p hp)
  rw [sp26] at s27
  rw [sp26] at m27
  -- o0 + 184 .. o0 + 196: the arguments
  obtain ⟨u28, s28, c28, r28⟩ := zstep_mov (ret := ret) c27 pc27 (by zp) (c184 h) (by decide) (by decide)
  obtain ⟨u29, s29, c29, r29⟩ := zstep_mov (ret := ret) c28 r28.pc (by zp) (c188 h) (by decide) (by decide)
  obtain ⟨u30, s30, c30, r30⟩ := zstep_addi (ret := ret) c29 r29.pc (by zp) (c192 h) (by decide) (by decide)
  obtain ⟨u31, s31, c31, r31⟩ := zstep_addi (ret := ret) c30 r30.pc (by zp) (c196 h) (by decide) (by decide)
  have k31 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      u31.readReg64 (.gpr j) = u26.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3
    rw [r31.other j (fun h => h3 (by rw [h]; rfl)), r30.other j (fun h => h2 (by rw [h]; rfl)),
      r29.other j (fun h => h1 (by rw [h]; rfl)), r28.other j (fun h => h0 (by rw [h]; rfl)), g27]
  have x19_26 : u26.readReg64 (.gpr 19#5) = cA s := by
    rw [k26 _ (by decide) (by decide), k19 _ (by decide) (by decide), x19_9]
  have x20_26 : u26.readReg64 (.gpr 20#5) = nodeA s := by
    rw [k26 _ (by decide) (by decide), k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x20]
  have mem31 : u31.mem = memB base s := by
    rw [r31.mem, r30.mem, r29.mem, r28.mem, m27, m26, r25.mem, r24.mem, f23.mem, r22.mem, m21, m20, m19,
      r18.mem, m17, r16.mem, m15, r14.mem, m13, r12.mem]
    rw [m11, r10.mem, m9, m8, m7, r6.mem, r5.mem, m4, r3.mem, r2.mem, r1.mem, hin.mem]
    rfl
  refine ⟨u31, ?_, c31, ⟨r31.pc, mem31, c31.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans
      (s19.trans (s20.trans (s21.trans (s22.trans (s23.trans (s24.trans (s25.trans (s26.trans (s27.trans
      (s28.trans (s29.trans (s30.trans s31)))))))))))))))))))))))))))))
    simp only [setTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r31.other 0#5 (by decide), r30.other 0#5 (by decide), r29.other 0#5 (by decide), r28.val, g27, x19_26]
  · rw [r31.other 1#5 (by decide), r30.other 1#5 (by decide), r29.val, r28.other 20#5 (by decide), g27, x20_26]
  · rw [r31.other 2#5 (by decide), r30.val, readReg64_sp, c29.sp]
  · rw [r31.val, readReg64_sp, c30.sp]
  · rw [k31 _ (by decide) (by decide) (by decide) (by decide), x19_26]
  · rw [k31 _ (by decide) (by decide) (by decide) (by decide), x20_26]
  · rw [k31 _ (by decide) (by decide) (by decide) (by decide), k26 _ (by decide) (by decide), x21_19]
  · rw [k31 _ (by decide) (by decide) (by decide) (by decide), k26 _ (by decide) (by decide),
      k19 _ (by decide) (by decide), k9 _ (by decide) (by decide), hin.x22]
  · rw [k31 _ (by decide) (by decide) (by decide) (by decide), x23_26]

end Ssz.ARM64.ssz_serialize_size
