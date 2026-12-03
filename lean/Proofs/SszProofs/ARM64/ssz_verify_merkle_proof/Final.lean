import SszProofs.ARM64.ssz_verify_merkle_proof.Loop

/-!
The end of `ssz_verify_merkle_proof` after the last level: B.HS leaves the
loop, four word pairs of the node and `root` are compared, `valid` gets 1 when
all are equal and 0 otherwise, X0 gets 0, and LEAVE returns.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

/-! ## Bytes and words -/

theorem memBytes_eq_iff (m₁ m₂ : Arm64.Memory) (a b : BitVec 64) :
    memBytes m₁ a 32 = memBytes m₂ b 32 ↔
      ∀ i, i < 32 → m₁.read8 (a + BitVec.ofNat 64 i) = m₂.read8 (b + BitVec.ofNat 64 i) := by
  constructor
  · intro h i hi
    have e := congrArg (fun v : ByteArray => v.get! i) h
    simp only [memBytes_get _ _ _ _ hi] at e
    exact congrArg UInt8.toBitVec e
  · exact memBytes_congr

theorem read64_eq_iff (m₁ m₂ : Arm64.Memory) (a b : BitVec 64) :
    m₁.read64 a = m₂.read64 b ↔
      ∀ k, k < 8 → m₁.read8 (a + BitVec.ofNat 64 k) = m₂.read8 (b + BitVec.ofNat 64 k) := by
  constructor
  · intro h k hk
    rw [← read64_byte m₁ a k hk, ← read64_byte m₂ b k hk, h]
  · intro h
    simp only [Memory.read64]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h 7 (by omega)]

theorem word_at (m₁ m₂ : Arm64.Memory) (a b : BitVec 64) (c : Nat) (hc : c + 8 ≤ 32)
    (h : ∀ i, i < 32 → m₁.read8 (a + BitVec.ofNat 64 i) = m₂.read8 (b + BitVec.ofNat 64 i)) :
    m₁.read64 (a + BitVec.ofNat 64 c) = m₂.read64 (b + BitVec.ofNat 64 c) := by
  rw [read64_eq_iff]
  intro k hk
  rw [add_lit, add_lit]
  exact h (c + k) (by omega)

/-- The four word comparisons are the comparison of the 32 bytes. -/
theorem words_iff (m₁ m₂ : Arm64.Memory) (a b : BitVec 64) :
    (m₁.read64 (a + BitVec.ofNat 64 0) = m₂.read64 (b + BitVec.ofNat 64 0) ∧
      m₁.read64 (a + BitVec.ofNat 64 8) = m₂.read64 (b + BitVec.ofNat 64 8) ∧
      m₁.read64 (a + BitVec.ofNat 64 16) = m₂.read64 (b + BitVec.ofNat 64 16) ∧
      m₁.read64 (a + BitVec.ofNat 64 24) = m₂.read64 (b + BitVec.ofNat 64 24)) ↔
    memBytes m₁ a 32 = memBytes m₂ b 32 := by
  rw [memBytes_eq_iff]
  constructor
  · rintro ⟨w0, w1, w2, w3⟩ i hi
    have pick : ∀ c, c + 8 ≤ 32 → m₁.read64 (a + BitVec.ofNat 64 c) = m₂.read64 (b + BitVec.ofNat 64 c) →
        c ≤ i → i < c + 8 → m₁.read8 (a + BitVec.ofNat 64 i) = m₂.read8 (b + BitVec.ofNat 64 i) := by
      intro c hc w h1 h2
      have := (read64_eq_iff _ _ _ _).mp w (i - c) (by omega)
      rwa [add_lit, add_lit, show c + (i - c) = i by omega] at this
    by_cases h8 : i < 8
    · exact pick 0 (by omega) w0 (by omega) h8
    by_cases h16 : i < 16
    · exact pick 8 (by omega) w1 (by omega) h16
    by_cases h24 : i < 24
    · exact pick 16 (by omega) w2 (by omega) h24
    · exact pick 24 (by omega) w3 (by omega) (by omega)
  · intro h
    exact ⟨word_at _ _ _ _ 0 (by omega) h, word_at _ _ _ _ 8 (by omega) h, word_at _ _ _ _ 16 (by omega) h,
      word_at _ _ _ _ 24 (by omega) h⟩

theorem fold_zero (a b c d e f g h : BitVec 64) :
    (a ^^^ b ||| c ^^^ d ||| (e ^^^ f ||| g ^^^ h)) = 0#64 ↔ a = b ∧ c = d ∧ e = f ∧ g = h := by
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_assoc]

theorem canWrite_bytes (m : Arm64.Memory) (a : BitVec 64) (n : Nat) :
    m.canWrite a n = true ↔ ∀ i, i < n → m.canWrite (a + BitVec.ofNat 64 i) 1 = true := by
  unfold Memory.canWrite
  rw [allPerm_true_iff]
  constructor
  · intro h i hi
    rw [allPerm_true_iff]
    intro j hj
    have : j = 0 := by omega
    subst this
    simpa using h i hi
  · intro h i hi
    have := (allPerm_true_iff _ _ _ _).mp (h i hi) 0 (by omega)
    simpa using this

/-! ## The final run -/

theorem Ctx.widen {W W' : BitVec 64 → Prop} {t : State} {base sha : BitVec 64} (c : Ctx base sha s W t)
    (h : ∀ p, ¬W' p → ¬W p) : Ctx base sha s W' t :=
  ⟨c.linked, c.running, c.sp, c.x18, c.slots, c.keep, fun p h1 h2 => c.same p h1 (h p h2)⟩

theorem frame_read {t : State} {W : BitVec 64 → Prop} (E : MEntry base sha s) (c : Ctx base sha s W t) :
    ∀ k, k < 224 → t.mem.canRead (fpOf s + BitVec.ofNat 64 k) 1 = true := fun k hk =>
  stack_read E.frame c (window_stack E.frame.room 0 224 (by omega) (by
    have := window_at E.frame.room 0 224 k (by omega) hk
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this ⊢))

theorem root_word {t : State} (c : Ctx base sha s (fun _ => False) t) (E : MEntry base sha s) (k : Nat)
    (hk : k + 8 ≤ 32) : t.mem.read64 (argR s + BitVec.ofNat 64 k) = s.mem.read64 (argR s + BitVec.ofNat 64 k) := by
  apply read64_congr
  intro i hi
  rw [add_lit]
  exact c.same _ (E.rootOut _ (within_offset _ (k + i) 32 (by omega) (by omega))) id

theorem final_run {t : State} (E : MEntry base sha s) (inv : LoopInv base sha s (cntOf s).toNat t) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) t f (finalTrace base s.sp (argR s) (argV s)) ∧
      f.sp = s.sp ∧ f.pc = s.readReg64 (x 30) ∧
      (∀ n, 19 ≤ n → n ≤ 30 → f.readReg64 (x n) = s.readReg64 (x n)) ∧
      f.readReg64 (x 18) = s.readReg64 (x 18) ∧ f.readReg64 (x 0) = 0#64 ∧
      (∀ p, ¬InStack s.sp p → ¬Within (argV s + 0#64) 8 p → f.mem.read8 p = s.mem.read8 p) ∧
      f.mem.read64 (argV s + 0#64) = if nodeOf s (cntOf s).toNat = rootOf s then 1#64 else 0#64 := by
  have room := E.frame.room
  obtain ⟨c0, c1, -⟩ := loop_code
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, -⟩ := final_code
  have c := inv.ctx
  -- cmp x24, x20 ; b.hs 8220
  obtain ⟨u1, s1, k1, f1⟩ := step_cmp (ret := s.readReg64 (x 30)) c inv.pc (by decide) c0
  have holds : ConditionHolds .CS u1.pstate = true := by
    rw [f1.pstate, ConditionHolds, flags_c, inv.x24, inv.x20,
      Bridge.toNat_ofNat_lt (by have := (cntOf s).isLt; omega)]
    simp
  obtain ⟨u2, s2, k2, j2⟩ := step_bcond_taken (d := 8220) k1 f1.pc (by decide) c1 (by decide) holds
  have mem2 : u2.mem = t.mem := by rw [j2.mem, f1.mem]
  have regs2 : ∀ j, u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have spA : ∀ v : State, Ctx base sha s (fun _ => False) v → checkRegSPAligned v .sp = true := fun v cv => by
    show v.spAligned = true
    exact spAligned_of_toNat v (by rw [cv.sp]; exact frame_aligned E.frame.spAligned room)
  have frR : ∀ v : State, Ctx base sha s (fun _ => False) v → ∀ o, o + 8 ≤ 224 →
      v.mem.canRead (fpOf s + BitVec.ofNat 64 o) 8 = true :=
    fun v cv o h => canRead_range _ _ 224 o 8 h (frame_read E cv)
  have rtR : ∀ v : State, Ctx base sha s (fun _ => False) v → ∀ o, o + 8 ≤ 32 →
      v.mem.canRead (argR s + BitVec.ofNat 64 o) 8 = true :=
    fun v cv o h => canRead_range _ _ 32 o 8 h (fun i hi => (cv.keep _).1 (E.rootRead i hi))
  have x22 : ∀ v : State, (∀ j, v.readReg64 (.gpr j) = t.readReg64 (.gpr j)) → v.readReg64 (.gpr 22#5) = argR s :=
    fun v h => by rw [h]; exact inv.x22
  -- ldp x9, x10, [sp, #184]
  obtain ⟨u3, s3, k3, p3⟩ := step_ldp k2 j2.pc (by decide) d0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (spA u2 k2) (by rw [readReg64_sp, k2.sp]; exact frR u2 k2 184 (by omega))
    (by rw [readReg64_sp, k2.sp, add_lit]; exact frR u2 k2 192 (by omega))
  -- ldp x11, x12, [x22]
  have r22_3 : u3.readReg64 (.gpr 22#5) = argR s := by rw [p3.other _ (by decide) (by decide)]; exact x22 u2 regs2
  obtain ⟨u4, s4, k4, p4⟩ := step_ldp k3 p3.pc (by decide) d1 (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by rw [x, r22_3]; exact rtR u3 k3 0 (by omega))
    (by rw [x, r22_3, add_lit]; exact rtR u3 k3 8 (by omega))
  -- eor ; eor ; orr
  obtain ⟨u5, s5, k5, r5⟩ := step_eor k4 p4.pc (by decide) d2 (by decide) (by decide)
  obtain ⟨u6, s6, k6, r6⟩ := step_eor k5 r5.pc (by decide) d3 (by decide) (by decide)
  obtain ⟨u7, s7, k7, r7⟩ := step_orr k6 r6.pc (by decide) d4 (by decide) (by decide)
  have mem7 : u7.mem = t.mem := by rw [r7.mem, r6.mem, r5.mem, p4.mem, p3.mem, mem2]
  have r22_7 : u7.readReg64 (.gpr 22#5) = argR s := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), p4.other _ (by decide) (by decide),
      r22_3]
  -- ldp x10, x11, [sp, #200] ; ldp x12, x13, [x22, #16]
  obtain ⟨u8, s8, k8, p8⟩ := step_ldp k7 r7.pc (by decide) d5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (spA u7 k7) (by rw [readReg64_sp, k7.sp]; exact frR u7 k7 200 (by omega))
    (by rw [readReg64_sp, k7.sp, add_lit]; exact frR u7 k7 208 (by omega))
  have r22_8 : u8.readReg64 (.gpr 22#5) = argR s := by rw [p8.other _ (by decide) (by decide)]; exact r22_7
  obtain ⟨u9, s9, k9, p9⟩ := step_ldp k8 p8.pc (by decide) d6 (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by rw [x, r22_8]; exact rtR u8 k8 16 (by omega))
    (by rw [x, r22_8, add_lit]; exact rtR u8 k8 24 (by omega))
  obtain ⟨u10, s10, k10, r10⟩ := step_eor k9 p9.pc (by decide) d7 (by decide) (by decide)
  obtain ⟨u11, s11, k11, r11⟩ := step_eor k10 r10.pc (by decide) d8 (by decide) (by decide)
  obtain ⟨u12, s12, k12, r12⟩ := step_orr k11 r11.pc (by decide) d9 (by decide) (by decide)
  obtain ⟨u13, s13, k13, r13⟩ := step_orr k12 r12.pc (by decide) d10 (by decide) (by decide)
  -- the compared value, word by word
  have a3_9 : u3.readReg64 (.gpr 9#5) = t.mem.read64 (fpOf s + 184#64) := by
    rw [p3.val1, readReg64_sp, k2.sp, mem2]
  have a3_10 : u3.readReg64 (.gpr 10#5) = t.mem.read64 (fpOf s + 184#64 + 8#64) := by
    rw [p3.val2, readReg64_sp, k2.sp, mem2]
  have a4_11 : u4.readReg64 (.gpr 11#5) = t.mem.read64 (argR s + 0#64) := by
    rw [p4.val1, x, r22_3, p3.mem, mem2]
  have a4_12 : u4.readReg64 (.gpr 12#5) = t.mem.read64 (argR s + 0#64 + 8#64) := by
    rw [p4.val2, x, r22_3, p3.mem, mem2]
  have a5 : u5.readReg64 (.gpr 9#5) = t.mem.read64 (fpOf s + 184#64) ^^^ t.mem.read64 (argR s + 0#64) := by
    rw [r5.val]; simp only [x]; rw [p4.other _ (by decide) (by decide), a3_9, a4_11]
  have a6 : u6.readReg64 (.gpr 10#5) = t.mem.read64 (fpOf s + 184#64 + 8#64) ^^^ t.mem.read64 (argR s + 0#64 + 8#64) := by
    rw [r6.val]; simp only [x]; rw [r5.other _ (by decide), r5.other _ (by decide), p4.other _ (by decide) (by decide), a3_10, a4_12]
  have a7 : u7.readReg64 (.gpr 9#5) =
      (t.mem.read64 (fpOf s + 184#64) ^^^ t.mem.read64 (argR s + 0#64) |||
        t.mem.read64 (fpOf s + 184#64 + 8#64) ^^^ t.mem.read64 (argR s + 0#64 + 8#64)) := by
    rw [r7.val]; simp only [x]; rw [r6.other _ (by decide), a5, a6]
  have a8_10 : u8.readReg64 (.gpr 10#5) = t.mem.read64 (fpOf s + 200#64) := by
    rw [p8.val1, readReg64_sp, k7.sp, mem7]
  have a8_11 : u8.readReg64 (.gpr 11#5) = t.mem.read64 (fpOf s + 200#64 + 8#64) := by
    rw [p8.val2, readReg64_sp, k7.sp, mem7]
  have a9_12 : u9.readReg64 (.gpr 12#5) = t.mem.read64 (argR s + 16#64) := by
    rw [p9.val1, x, r22_8, p8.mem, mem7]
  have a9_13 : u9.readReg64 (.gpr 13#5) = t.mem.read64 (argR s + 16#64 + 8#64) := by
    rw [p9.val2, x, r22_8, p8.mem, mem7]
  have a10 : u10.readReg64 (.gpr 10#5) = t.mem.read64 (fpOf s + 200#64) ^^^ t.mem.read64 (argR s + 16#64) := by
    rw [r10.val]; simp only [x]; rw [p9.other 10#5 (by decide) (by decide), a8_10, a9_12]
  have a11 : u11.readReg64 (.gpr 11#5) =
      t.mem.read64 (fpOf s + 200#64 + 8#64) ^^^ t.mem.read64 (argR s + 16#64 + 8#64) := by
    rw [r11.val]; simp only [x]; rw [r10.other 11#5 (by decide), r10.other 13#5 (by decide),
      p9.other 11#5 (by decide) (by decide), a8_11, a9_13]
  have a12 : u12.readReg64 (.gpr 10#5) =
      (t.mem.read64 (fpOf s + 200#64) ^^^ t.mem.read64 (argR s + 16#64) |||
        t.mem.read64 (fpOf s + 200#64 + 8#64) ^^^ t.mem.read64 (argR s + 16#64 + 8#64)) := by
    rw [r12.val]; simp only [x]; rw [r11.other _ (by decide), a10, a11]
  have a12_9 : u12.readReg64 (.gpr 9#5) = u7.readReg64 (.gpr 9#5) := by
    rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide),
      p9.other _ (by decide) (by decide), p8.other _ (by decide) (by decide)]
  have a13 : u13.readReg64 (.gpr 9#5) =
      ((t.mem.read64 (fpOf s + 184#64) ^^^ t.mem.read64 (argR s + 0#64) |||
        t.mem.read64 (fpOf s + 184#64 + 8#64) ^^^ t.mem.read64 (argR s + 0#64 + 8#64)) |||
      (t.mem.read64 (fpOf s + 200#64) ^^^ t.mem.read64 (argR s + 16#64) |||
        t.mem.read64 (fpOf s + 200#64 + 8#64) ^^^ t.mem.read64 (argR s + 16#64 + 8#64))) := by
    rw [r13.val]; simp only [x]; rw [a12_9, a7, a12]
  have equal : (u13.readReg64 (.gpr 9#5) = 0#64) ↔ nodeOf s (cntOf s).toNat = rootOf s := by
    rw [a13, fold_zero, ← inv.node, rootOf, ← memBytes_congr (m₁ := t.mem) (fun i hi =>
      c.same _ (E.rootOut _ (within_offset _ i 32 hi (by omega))) id), ← words_iff]
    have e : ∀ (a : BitVec 64) (k l : Nat), a + BitVec.ofNat 64 k + BitVec.ofNat 64 l = a + BitVec.ofNat 64 (k + l) :=
      fun a k l => add_lit a k l
    simp only [show (184#64 : BitVec 64) = BitVec.ofNat 64 184 from rfl, show (200#64 : BitVec 64) = BitVec.ofNat 64 200 from rfl,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, e]
  -- cmp x9, #0 ; cset x9, eq
  obtain ⟨u14, s14, k14, f14⟩ := step_cmp0 k13 r13.pc (by decide) d11
  obtain ⟨u15, s15, k15, r15⟩ := step_cset k14 f14.pc (by decide) d12 (by decide) (by decide)
  have v15 : u15.readReg64 (.gpr 9#5) = if nodeOf s (cntOf s).toNat = rootOf s then 1#64 else 0#64 := by
    rw [r15.val, f14.pstate, flags_z]
    by_cases h : nodeOf s (cntOf s).toNat = rootOf s
    · rw [if_pos h, if_pos (by simp only [x]; exact decide_eq_true ((equal).mpr h))]
    · rw [if_neg h, if_neg (by simp only [x]; intro d; exact h ((equal).mp (of_decide_eq_true d)))]
  have x23 : u15.readReg64 (.gpr 23#5) = argV s := by
    rw [r15.other _ (by decide), f14.regs, r13.other _ (by decide), r12.other _ (by decide),
      r11.other _ (by decide), r10.other _ (by decide), p9.other _ (by decide) (by decide),
      p8.other _ (by decide) (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      p4.other _ (by decide) (by decide), p3.other _ (by decide) (by decide), regs2]
    exact inv.x23
  have mem15 : u15.mem = t.mem := by
    rw [r15.mem, f14.mem, r13.mem, r12.mem, r11.mem, r10.mem, p9.mem, p8.mem, mem7]
  -- str x9, [x23]
  let W : BitVec 64 → Prop := fun p => Within (argV s + 0#64) 8 p
  have kW : Ctx base sha s W u15 := k15.widen (fun _ _ h => h)
  have notFrame : ∀ p, Within (argV s + 0#64) 8 p → ¬Within (frameOf s.sp) 96 p := fun p h w =>
    E.validOut p h (frame_inStack room w)
  obtain ⟨u16, s16, k16, pc16, mem16, regs16⟩ := step_str (rt := 9#5) kW r15.pc (by decide) d13
    (by
      rw [x23, canWrite_bytes]
      intro i hi
      rw [(k15.keep _).2]
      exact (canWrite_bytes _ _ _).mp E.validWrite i hi)
    (by intro p hp; rw [x23] at hp; exact ⟨Or.inr hp, notFrame p hp⟩)
  -- mov x0, #0 ; b 8304
  obtain ⟨u17, s17, k17, r17⟩ := step_movz k16 pc16 (by decide) d14 (by decide) (by decide)
  obtain ⟨u18, s18, k18, j18⟩ := step_b (d := 8304) k17 r17.pc (by decide) d15 (by decide)
  obtain ⟨walkL, spF, pcF, regsF, x18F, x0F, memF⟩ := leave_end E.frame k18 j18.pc
  refine ⟨_, ?_, spF, pcF, regsF, x18F, ?_, ?_, ?_⟩
  · have h := (((((((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
      s9).trans s10).trans s11).trans s12).trans s13).trans s14).trans s15).trans s16).trans s17).trans s18).walk
      walkL
    rw [x23] at h
    simpa only [finalTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      readReg64_sp, k2.sp, k7.sp, r22_3, r22_8, x] using h
  · rw [x0F, x, j18.regs, r17.val]; rfl
  · intro p h1 h2
    exact (memF ▸ k18.same p h1 h2)
  · rw [memF, j18.mem, r17.mem, mem16, x23, read64_write64_same]
    exact v15

