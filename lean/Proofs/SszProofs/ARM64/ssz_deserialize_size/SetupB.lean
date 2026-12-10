import SszProofs.ARM64.ssz_deserialize_size.SetupA

/-!
`ssz_deserialize_size` from 8648 to the CBZ on `ssz_size` (8696): X25 := 0, the head of
DE_TOP: `ctx.end` := start + count, `cursor.pos` := start (SP + 128), `slot.p` and
`slot.b` := 0 (SP + 96, SP + 104), `slot.scope` := count (SP + 120), X24 := the root
node's kind, X12 := its `ssz_size`. Machine level; the memory after it is `memB`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- `offset` of the serialized ByteList. -/
abbrev sOff (s : State) : BitVec 64 := (m0 s).read64 (rB s + 8#64)
/-- `count` of the serialized ByteList. -/
abbrev cnt (s : State) : BitVec 64 := (m0 s).read64 (rB s + 16#64)
/-- The address of the encoding. -/
abbrev stA (s : State) : BitVec 64 := rB s + sOff s
/-- The root node's kind. -/
abbrev kindW (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 0#64)
/-- The root node's `ssz_size`. -/
abbrev szz (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 24#64)
/-- The register value 0 of MOVZ. -/
abbrev z0 : BitVec 64 := (0x0000#16 : BitVec 16).zeroExtend 64

/-- The memory at the CBZ (8696). -/
def memB (base : BitVec 64) (s : State) : Arm64.Memory :=
  (((((memA base s).write64 (cA s + 24#64) (stA s + cnt s)).write64 (S0 s + 128#64) (stA s)).write64
    (S0 s + 96#64) z0).write64 (S0 s + 104#64) z0).write64 (S0 s + 120#64) (cnt s)

def setTrB (base : BitVec 64) (s : State) : List Event :=
  [pev base 8648 (S0 s), aev base 8652 (S0 s) false (rB s + 8#64), pev base 8656 (S0 s),
   aev base 8660 (S0 s) false (rB s + 16#64), pev base 8664 (S0 s), aev base 8668 (S0 s) true (cA s + 24#64),
   aev base 8672 (S0 s) true (S0 s + 128#64), aev base 8676 (S0 s) true (S0 s + 96#64),
   aev base 8680 (S0 s) true (S0 s + 104#64), aev base 8684 (S0 s) true (S0 s + 120#64),
   aev base 8688 (S0 s) false (nodeA s + 0#64), aev base 8692 (S0 s) false (nodeA s + 24#64)]

/-- The state at the CBZ (8696). -/
structure SetB (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 8696
  mem : u.mem = memB base s
  sp : u.sp = S0 s
  x9 : u.readReg64 (.gpr 9#5) = stA s
  x10 : u.readReg64 (.gpr 10#5) = cnt s
  x12 : u.readReg64 (.gpr 12#5) = szz s
  x19 : u.readReg64 (.gpr 19#5) = cA s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rB s
  x22 : u.readReg64 (.gpr 22#5) = rZ s
  x23 : u.readReg64 (.gpr 23#5) = rS s
  x24 : u.readReg64 (.gpr 24#5) = kindW s
  x25 : u.readReg64 (.gpr 25#5) = z0

theorem frOff (S : BitVec 64) (k : Nat) (hk : 96 ≤ k) :
    S + BitVec.ofNat 64 k = S + 96#64 + BitVec.ofNat 64 (k - 96) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 96 + (k - 96) = k by omega]

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem cw_fr {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsl : ∀ k, k < 48 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 48) :
    t.mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 48 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsl k hk)

theorem setup_b {u : State} (c : Ctx base sha (s0 s) F18 W u) (hin : SetA base s u)
    (al : (S0 s).toNat % 16 = 0)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true)
    (hW : ∀ p, Within (rS s) 144 p → W p)
    (wsl : ∀ k, k < 48 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true)
    (hWs : ∀ p, Within (S0 s + 96#64) 48 p → W p)
    (ok8 : RdOk (s0 s) W (rB s + 8#64)) (ok16 : RdOk (s0 s) W (rB s + 16#64))
    (okK : RdOk (s0 s) W (nodeA s + 0#64)) (okZ : RdOk (s0 s) W (nodeA s + 24#64)) :
    ∃ t, Seg base sha ret u t (setTrB base s) ∧ Ctx base sha (s0 s) F18 W t ∧ SetB base s t := by
  have scW : ∀ {k : Nat}, k + 8 ≤ 144 → ∀ p, Within (rS s + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hW p (within_sub hk (by norm_num) hp)
  have slW : ∀ {k : Nat}, k + 8 ≤ 48 → ∀ p, Within (S0 s + 96#64 + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hWs p (within_sub hk (by norm_num) hp)
  obtain ⟨u1, s1, c1, r1⟩ := qstep_movz (ret := ret) c hin.pc (by decide) i8648 (by decide) (by decide)
  have x21_1 : u1.readReg64 (.gpr 21#5) = rB s := by rw [r1.other 21#5 (by decide), hin.x21]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 r1.pc (by decide) i8652 (by decide) (by decide) x21_1 ok8
  obtain ⟨u3, s3, c3, r3⟩ := qstep_addr (ret := ret) c2 r2.pc (by decide) i8656 (by decide) (by decide)
  have x9_3 : u3.readReg64 (.gpr 9#5) = stA s := by
    rw [r3.val, r2.other 21#5 (by decide), r2.val, x21_1]
  have x21_3 : u3.readReg64 (.gpr 21#5) = rB s := by
    rw [r3.other 21#5 (by decide), r2.other 21#5 (by decide), x21_1]
  obtain ⟨u4, s4, c4, r4⟩ := qstep_ld (ret := ret) c3 r3.pc (by decide) i8660 (by decide) (by decide) x21_3 ok16
  obtain ⟨u5, s5, c5, r5⟩ := qstep_addr (ret := ret) c4 r4.pc (by decide) i8664 (by decide) (by decide)
  have x9_4 : u4.readReg64 (.gpr 9#5) = stA s := by rw [r4.other 9#5 (by decide), x9_3]
  have x11_5 : u5.readReg64 (.gpr 11#5) = stA s + cnt s := by rw [r5.val, x9_4, r4.val]
  have k5 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 25#5 →
      u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h9 h10 h11 h25 => by
    rw [r5.other j h11, r4.other j h10, r3.other j h9, r2.other j h9, r1.other j h25]
  have x19_5 : u5.readReg64 (.gpr 19#5) = cA s := by
    rw [k5 _ (by decide) (by decide) (by decide) (by decide), hin.x19]
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := qstep_str (ret := ret) c5 r5.pc (by decide) i8668
    (by rw [x19_5, cA_add]; exact cw_scr c5 wsc (by omega))
    (fun p hp => by rw [x19_5, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_5] at s6
  rw [x19_5, x11_5] at m6
  have sp6 : u6.sp = S0 s := c6.sp
  obtain ⟨u7, s7, c7, pc7, m7, g7, sp7⟩ := qstep_str_sp (ret := ret) c6 pc6 (by decide) i8672
    (by rw [sp6]; exact al) (by rw [sp6, frOff _ 128 (by omega)]; exact cw_fr c6 wsl (by omega))
    (fun p hp => by rw [sp6, frOff _ 128 (by omega)] at hp; exact slW (by omega) p hp)
  rw [sp6] at s7
  rw [sp6, g6, r5.other 9#5 (by decide), x9_4] at m7
  have sp7' : u7.sp = S0 s := by rw [sp7, sp6]
  have x25_7 : u7.readReg64 (.gpr 25#5) = z0 := by
    rw [g7, g6, r5.other 25#5 (by decide), r4.other 25#5 (by decide), r3.other 25#5 (by decide),
      r2.other 25#5 (by decide), r1.val]
  obtain ⟨u8, s8, c8, pc8, m8, g8, sp8⟩ := qstep_str_sp (ret := ret) c7 pc7 (by decide) i8676
    (by rw [sp7']; exact al) (by rw [sp7', frOff _ 96 (by omega)]; exact cw_fr c7 wsl (by omega))
    (fun p hp => by rw [sp7', frOff _ 96 (by omega)] at hp; exact slW (by omega) p hp)
  rw [sp7'] at s8
  rw [sp7', x25_7] at m8
  have sp8' : u8.sp = S0 s := by rw [sp8, sp7']
  obtain ⟨u9, s9, c9, pc9, m9, g9, sp9⟩ := qstep_str_sp (ret := ret) c8 pc8 (by decide) i8680
    (by rw [sp8']; exact al) (by rw [sp8', frOff _ 104 (by omega)]; exact cw_fr c8 wsl (by omega))
    (fun p hp => by rw [sp8', frOff _ 104 (by omega)] at hp; exact slW (by omega) p hp)
  rw [sp8'] at s9
  rw [sp8', g8, x25_7] at m9
  have sp9' : u9.sp = S0 s := by rw [sp9, sp8']
  have x10_9 : u9.readReg64 (.gpr 10#5) = cnt s := by
    rw [g9, g8, g7, g6, r5.other 10#5 (by decide), r4.val]
  obtain ⟨u10, s10, c10, pc10, m10, g10, sp10⟩ := qstep_str_sp (ret := ret) c9 pc9 (by decide) i8684
    (by rw [sp9']; exact al) (by rw [sp9', frOff _ 120 (by omega)]; exact cw_fr c9 wsl (by omega))
    (fun p hp => by rw [sp9', frOff _ 120 (by omega)] at hp; exact slW (by omega) p hp)
  rw [sp9'] at s10
  rw [sp9', x10_9] at m10
  have k10 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 25#5 →
      u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h9 h10 h11 h25 => by
    rw [g10, g9, g8, g7, g6, k5 j h9 h10 h11 h25]
  have x20_10 : u10.readReg64 (.gpr 20#5) = nodeA s := by
    rw [k10 _ (by decide) (by decide) (by decide) (by decide), hin.x20]
  obtain ⟨u11, s11, c11, r11⟩ := qstep_ld (ret := ret) c10 pc10 (by decide) i8688 (by decide) (by decide) x20_10 okK
  have x20_11 : u11.readReg64 (.gpr 20#5) = nodeA s := by rw [r11.other 20#5 (by decide), x20_10]
  obtain ⟨u12, s12, c12, r12⟩ := qstep_ld (ret := ret) c11 r11.pc (by decide) i8692 (by decide) (by decide) x20_11 okZ
  have k12 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 24#5 → j ≠ 25#5 →
      u12.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h9 h10 h11 h12 h24 h25 => by
    rw [r12.other j h12, r11.other j h24, k10 j h9 h10 h11 h25]
  have mem12 : u12.mem = memB base s := by
    rw [r12.mem, r11.mem, m10, m9, m8, m7, m6, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem, hin.mem]
    rfl
  refine ⟨u12, ?_, c12, ⟨r12.pc, mem12, c12.sp, ?_, ?_, r12.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans s12))))))))))
    simp only [setTrB, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r12.other 9#5 (by decide), r11.other 9#5 (by decide), g10, g9, g8, g7, g6, r5.other 9#5 (by decide), x9_4]
  · rw [r12.other 10#5 (by decide), r11.other 10#5 (by decide), g10, x10_9]
  · rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hin.x19]
  · rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hin.x20]
  · rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hin.x21]
  · rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hin.x22]
  · rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hin.x23]
  · rw [r12.other 24#5 (by decide), r11.val]
  · rw [r12.other 25#5 (by decide), r11.other 25#5 (by decide), g10, g9, g8, x25_7]

end Ssz.ARM64.ssz_deserialize_size
