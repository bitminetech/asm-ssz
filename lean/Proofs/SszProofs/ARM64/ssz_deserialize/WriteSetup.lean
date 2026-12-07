import SszProofs.ARM64.ssz_deserialize.WriteZero
import SszProofs.ARM64.ssz_deserialize.Paths4

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem writeFrameWord_trace (A : Adm e m a) {u : State} {o k : Nat} {rt : Reg}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (plain : QPlain o)
    (instr : instrAt o = some (.str .X64 rt (.Offset .sp (BitVec.ofNat 64 k))))
    (hk : 96 ≤ k) (hf : k + 8 ≤ 144) :
    ∃ t, PcTrace e.base e.sha (ret e) (OK e m a) 1 u t [aev e.base o (S0 e.state) true (S0 e.state + BitVec.ofNat 64 k)] ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧
      t.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      t.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (u.readReg64 rt) ∧
      ∀ j, t.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  obtain ⟨wr, region⟩ := frameW_word c (frameW A) k hk hf
  obtain ⟨t, seg, ct, pt, tm, regs, _⟩ := qstep_str_sp (ret := ret e) c pc plain instr
    (by rw [c.sp]; exact al0 A) (by rw [c.sp]; exact wr)
    (fun p hp => region p (by rwa [c.sp] at hp))
  rw [c.sp] at seg tm
  exact ⟨t, PcTrace.one seg (ok_frame A (by omega)), ct, pt, tm, regs⟩

theorem writeFrameWord (A : Adm e m a) {u : State} {o k : Nat} {rt : Reg}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (plain : QPlain o)
    (instr : instrAt o = some (.str .X64 rt (.Offset .sp (BitVec.ofNat 64 k))))
    (hk : 96 ≤ k) (hf : k + 8 ≤ 144) :
    ∃ t, Pc e.base e.sha (ret e) (OK e m a) 1 u t ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧
      t.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      t.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (u.readReg64 rt) ∧
      ∀ j, t.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  obtain ⟨t, trace, ctx, next, mem, regs⟩ := writeFrameWord_trace A c pc plain instr hk hf
  exact ⟨t, trace.forget, ctx, next, mem, regs⟩

/-- Write-pass memory after recreating the encoding cursor and updating the context. -/
def writeHeadMem (s : State) (M : Arm64.Memory) : Arm64.Memory :=
  (((((M.write64 (cA s + 16#64) 1#64).write64 (cA s + 24#64) (stA s + cnt s)).write64
    (S0 s + 128#64) (stA s)).write64 (S0 s + 96#64) (rZ s)).write64
    (S0 s + 104#64) (rZ s)).write64 (S0 s + 120#64) (cnt s)

structure WriteHead (e : Env) (t v : State) (size : Nat) : Prop where
  pc : v.pc = e.base + BitVec.ofNat 64 8184
  mem : v.mem = writeHeadMem e.state t.mem
  x10 : v.readReg64 (.gpr 10#5) = cnt e.state
  x12 : v.readReg64 (.gpr 12#5) = szz e.state
  x19 : v.readReg64 (.gpr 19#5) = cA e.state
  x20 : v.readReg64 (.gpr 20#5) = nodeA e.state
  x24 : v.readReg64 (.gpr 24#5) = kindW e.state
  x25 : v.readReg64 (.gpr 25#5) = rZ e.state
  x26 : v.readReg64 (.gpr 26#5) = BitVec.ofNat 64 size

/-- The exact write-pass cursor and context setup events. -/
def writeHeadEvents (base sp context serialized node : BitVec 64) : List Event :=
  [pev base 8128 sp, aev base 8132 sp true (context + 16#64), pev base 8136 sp,
    aev base 8140 sp false (serialized + 8#64), pev base 8144 sp,
    aev base 8148 sp false (serialized + 16#64), pev base 8152 sp, aev base 8156 sp true (context + 24#64),
    aev base 8160 sp true (sp + 128#64), aev base 8164 sp true (sp + 96#64),
    aev base 8168 sp true (sp + 104#64), aev base 8172 sp true (sp + 120#64),
    aev base 8176 sp false (node + 0#64), aev base 8180 sp false (node + 24#64)]

/-- Set write mode, rebuild the encoding bounds, and prepare the slot for dispatch. -/
theorem write_head_trace (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {u t : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (z : Zeroed e m a u t size) :
    ∃ v, PcTrace e.base e.sha (ret e) (OK e m a) 14 t v
        (writeHeadEvents e.base (S0 e.state) (cA e.state) (rB e.state) (nodeA e.state)) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧ WriteHead e t v size := by
  have wrCtx : ∀ {u' : State} (c' : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u') {k : Nat},
      96 + k + 8 ≤ 144 → u'.mem.canWrite (cA e.state + BitVec.ofNat 64 k) 8 = true := by
    intro u' c' k hk
    rw [cA_add]
    exact cw_scr c' (cw_scr0 he A big) hk
  have wCtx : ∀ {k : Nat}, 96 + k + 8 ≤ 144 →
      ∀ p, Within (cA e.state + BitVec.ofNat 64 k) 8 p → Wall e m a p := by
    intro k hk p hp
    rw [cA_add] at hp
    exact scr_wall he A big p (within_sub hk (by decide : 144 < 2 ^ 63) hp)
  obtain ⟨v1, e1, c1, r1⟩ := qstep_movz (ret := ret e) c z.pc (by decide) i8128 (by decide) (by decide)
  have x19_1 : v1.readReg64 (.gpr 19#5) = cA e.state := (r1.other _ (by decide)).trans z.x19
  obtain ⟨v2, e2, c2, p2, m2, r2, _⟩ := qstep_str (ret := ret e) c1 r1.pc (by decide) i8132
    (by rw [x19_1]; exact wrCtx c1 (k := 16) (by decide))
    (fun p hp => wCtx (k := 16) (by decide) p (by rwa [x19_1] at hp))
  rw [x19_1] at e2
  rw [x19_1, r1.val, r1.mem] at m2
  obtain ⟨v3, e3, c3, r3⟩ := qstep_mov (ret := ret e) c2 p2 (by decide) i8136 (by decide) (by decide)
  have x25_3 : v3.readReg64 (.gpr 25#5) = rZ e.state := by
    rw [r3.val, r2, r1.other _ (by decide), z.x22]
  have keep3 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 25#5 → v3.readReg64 (.gpr j) = t.readReg64 (.gpr j) :=
    fun j h10 h25 => by rw [r3.other j h25, r2, r1.other j h10]
  have x21_3 : v3.readReg64 (.gpr 21#5) = rB e.state := (keep3 _ (by decide) (by decide)).trans z.x21
  obtain ⟨v4, e4, c4, r4⟩ := qstep_ld (ret := ret e) c3 r3.pc (by decide) i8140 (by decide) (by decide)
    x21_3 (rdB he A (k := 8) (by decide))
  obtain ⟨v5, e5, c5, r5⟩ := qstep_addr (ret := ret e) c4 r4.pc (by decide) i8144 (by decide) (by decide)
  have x9_5 : v5.readReg64 (.gpr 9#5) = stA e.state := by rw [r5.val, r4.other _ (by decide), x21_3, r4.val]
  have x21_5 : v5.readReg64 (.gpr 21#5) = rB e.state := by
    rw [r5.other _ (by decide), r4.other _ (by decide), x21_3]
  obtain ⟨v6, e6, c6, r6⟩ := qstep_ld (ret := ret e) c5 r5.pc (by decide) i8148 (by decide) (by decide)
    x21_5 (rdB he A (k := 16) (by decide))
  obtain ⟨v7, e7, c7, r7⟩ := qstep_addr (ret := ret e) c6 r6.pc (by decide) i8152 (by decide) (by decide)
  have x9_7 : v7.readReg64 (.gpr 9#5) = stA e.state := by rw [r7.other _ (by decide), r6.other _ (by decide), x9_5]
  have x10_7 : v7.readReg64 (.gpr 10#5) = cnt e.state := by rw [r7.other _ (by decide), r6.val]
  have x11_7 : v7.readReg64 (.gpr 11#5) = stA e.state + cnt e.state := by
    rw [r7.val, r6.other _ (by decide), x9_5, r6.val]
  have keep7 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 →
      v7.readReg64 (.gpr j) = v3.readReg64 (.gpr j) := fun j h9 h10 h11 => by
    rw [r7.other j h11, r6.other j h10, r5.other j h9, r4.other j h9]
  have x19_7 : v7.readReg64 (.gpr 19#5) = cA e.state :=
    (keep7 _ (by decide) (by decide) (by decide)).trans ((keep3 _ (by decide) (by decide)).trans z.x19)
  obtain ⟨v8, e8, c8, p8, m8, r8, _⟩ := qstep_str (ret := ret e) c7 r7.pc (by decide) i8156
    (by rw [x19_7]; exact wrCtx c7 (k := 24) (by decide))
    (fun p hp => wCtx (k := 24) (by decide) p (by rwa [x19_7] at hp))
  rw [x19_7] at e8
  rw [x19_7, x11_7, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, m2] at m8
  obtain ⟨v9, p9, c9, pc9, m9, r9⟩ := writeFrameWord_trace A c8 p8 (by decide) i8160 (by decide) (by decide)
  obtain ⟨v10, p10, c10, pc10, m10, r10⟩ := writeFrameWord_trace A c9 pc9 (by decide) i8164 (by decide) (by decide)
  obtain ⟨v11, p11, c11, pc11, m11, r11⟩ := writeFrameWord_trace A c10 pc10 (by decide) i8168 (by decide) (by decide)
  obtain ⟨v12, p12, c12, pc12, m12, r12⟩ := writeFrameWord_trace A c11 pc11 (by decide) i8172 (by decide) (by decide)
  have keep12 : ∀ j, v12.readReg64 (.gpr j) = v7.readReg64 (.gpr j) := fun j => by rw [r12, r11, r10, r9, r8]
  have x20_12 : v12.readReg64 (.gpr 20#5) = nodeA e.state := by
    rw [keep12, keep7 _ (by decide) (by decide) (by decide), keep3 _ (by decide) (by decide), z.x20]
  obtain ⟨v13, e13, c13, r13⟩ := qstep_ld (ret := ret e) c12 pc12 (by decide) i8176 (by decide) (by decide)
    x20_12 (rdN he A (k := 0) (by decide))
  have x20_13 : v13.readReg64 (.gpr 20#5) = nodeA e.state := by rw [r13.other _ (by decide), x20_12]
  obtain ⟨v14, e14, c14, r14⟩ := qstep_ld (ret := ret e) c13 r13.pc (by decide) i8180 (by decide) (by decide)
    x20_13 (rdN he A (k := 24) (by decide))
  have keep14 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 24#5 →
      v14.readReg64 (.gpr j) = v7.readReg64 (.gpr j) := fun j h12 h24 => by
    rw [r14.other j h12, r13.other j h24, keep12]
  have h2 := (PcTrace.one e1 (ok_pev A)).trans (PcTrace.one e2 (ok_cA he A big (k := 16) (by decide)))
  have h4 := (h2.trans (PcTrace.one e3 (ok_pev A))).trans (PcTrace.one e4 (ok_bl he A (k := 8) (by decide)))
  have h6 := (h4.trans (PcTrace.one e5 (ok_pev A))).trans (PcTrace.one e6 (ok_bl he A (k := 16) (by decide)))
  have h8 := (h6.trans (PcTrace.one e7 (ok_pev A))).trans (PcTrace.one e8 (ok_cA he A big (k := 24) (by decide)))
  have h12 := (((h8.trans p9).trans p10).trans p11).trans p12
  refine ⟨v14, (h12.trans (PcTrace.one e13 (ok_node he A (k := 0) (by decide)))).trans
    (PcTrace.one e14 (ok_node he A (k := 24) (by decide))), c14,
    ⟨r14.pc, ?_, ?_, r14.val, ?_, (r14.other _ (by decide)).trans x20_13, ?_, ?_, ?_⟩⟩
  · have x25_7 : v7.readReg64 (.gpr 25#5) = rZ e.state :=
      (keep7 _ (by decide) (by decide) (by decide)).trans x25_3
    rw [r8, x9_7] at m9
    rw [r9, r8, x25_7] at m10
    rw [r10, r9, r8, x25_7] at m11
    rw [r11, r10, r9, r8, x10_7] at m12
    rw [r14.mem, r13.mem, m12, m11, m10, m9, m8, writeHeadMem]
    rfl
  · rw [keep14 _ (by decide) (by decide), x10_7]
  · rw [keep14 _ (by decide) (by decide), x19_7]
  · rw [r14.other _ (by decide), r13.val]
  · rw [keep14 _ (by decide) (by decide), keep7 _ (by decide) (by decide) (by decide), x25_3]
  · rw [keep14 _ (by decide) (by decide), keep7 _ (by decide) (by decide) (by decide),
      keep3 _ (by decide) (by decide), z.x26]

theorem write_head (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {u t : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (z : Zeroed e m a u t size) :
    ∃ v, Pc e.base e.sha (ret e) (OK e m a) 14 t v ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧ WriteHead e t v size := by
  obtain ⟨v, trace, ctx, head⟩ := write_head_trace he A big c z
  exact ⟨v, trace.forget, ctx, head⟩

end
end Ssz.ARM64.ssz_deserialize
