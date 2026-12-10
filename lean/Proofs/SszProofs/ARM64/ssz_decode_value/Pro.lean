import SszProofs.ARM64.ssz_decode_value.SpSteps

/-!
The prologue of `ssz_decode_value` after ENTER (6476 to 6520), to the form test at 6524:
X19 = ctx, X20 = node, X21 = cursor, the cursor's 16 bytes copied to `sp + 128`,
X22 = `slot.p`, X23 = `slot.b`, X9 = `slot.form`, X25 = `slot.scope`, `slot.p` stored at
`sp + 144`, `slot.form` at `sp + 152`, X24 = `node.kind`.

- `copy16`: two doubleword copies (an `ldp`/`stp` pair) move 16 bytes.
- `proTr`, `ProOut`, `pro`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)
open Ssz.ARM64.MerkleRec (pairEv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem copy16 (M : Memory) (A B : BitVec 64) (k : Nat) (hk : k < 16) :
    ((M.write64 A (M.read64 B)).write64 (A + 8#64) (M.read64 (B + 8#64))).read8 (A + BitVec.ofNat 64 k) =
      M.read8 (B + BitVec.ofNat 64 k) := by
  by_cases h8 : k < 8
  · have out : ¬Within (A + 8#64) 8 (A + BitVec.ofNat 64 k) := by
      unfold Within; bv_omega
    rw [read8_write64_out _ _ _ _ out, copy8 _ _ _ _ k h8]
  · have e1 : A + BitVec.ofNat 64 k = (A + 8#64) + BitVec.ofNat 64 (k - 8) := by bv_omega
    rw [e1, copy8 _ _ _ _ (k - 8) (by omega)]
    congr 1; bv_omega

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The events of 6476 to 6520 from SP `S` with X1 = `N`, X2 = `L`, X3 = `K`. -/
def proTr (base S N L K : BitVec 64) : List Event :=
  [pev base 6476 S, pev base 6480 S, pev base 6484 S, pairEv base 6488 S false (K + 0#64),
    pairEv base 6492 S true (S + 128#64), aev base 6496 S false (L + 0#64), aev base 6500 S false (L + 8#64),
    aev base 6504 S false (L + 16#64), aev base 6508 S false (L + 24#64), aev base 6512 S true (S + 144#64),
    aev base 6516 S true (S + 152#64), aev base 6520 S false (N + 0#64)]

/-- The state at 5276. -/
structure ProOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 6524
  x19 : u.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5)
  x20 : u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5)
  x21 : u.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 3#5)
  x22 : u.readReg64 (.gpr 22#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 0#64)
  x23 : u.readReg64 (.gpr 23#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 8#64)
  x9 : u.readReg64 (.gpr 9#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 16#64)
  x25 : u.readReg64 (.gpr 25#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 24#64)
  x24 : u.readReg64 (.gpr 24#5) = s.mem.read64 (s.readReg64 (.gpr 1#5) + 0#64)
  saved : ∀ k, k < 16 → u.mem.read8 (s.sp + 128#64 + BitVec.ofNat 64 k) =
    s.mem.read8 (s.readReg64 (.gpr 3#5) + 0#64 + BitVec.ofNat 64 k)
  v144 : u.mem.read64 (s.sp + 144#64) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 0#64)
  v152 : u.mem.read64 (s.sp + 152#64) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 16#64)
  same : ∀ p, ¬Within (s.sp + 128#64) 32 p → u.mem.read8 p = s.mem.read8 p

theorem pro (c : Ctx base sha s F W s) (pc : s.pc = base + BitVec.ofNat 64 6476)
    (f9 : F 9 = false) (f10 : F 10 = false) (f19 : F 19 = false) (f20 : F 20 = false) (f21 : F 21 = false)
    (f22 : F 22 = false) (f23 : F 23 = false) (f24 : F 24 = false) (f25 : F 25 = false)
    (al : s.sp.toNat % 16 = 0)
    (rc : ∀ k, k < 16 → s.mem.canRead (s.readReg64 (.gpr 3#5) + 0#64 + BitVec.ofNat 64 k) 1 = true)
    (wf : ∀ k, k < 32 → s.mem.canWrite (s.sp + 128#64 + BitVec.ofNat 64 k) 1 = true)
    (region : ∀ p, Within (s.sp + 128#64) 32 p → W p)
    (okP : RdOk s W (s.readReg64 (.gpr 2#5) + 0#64)) (okB : RdOk s W (s.readReg64 (.gpr 2#5) + 8#64))
    (okF : RdOk s W (s.readReg64 (.gpr 2#5) + 16#64)) (okS : RdOk s W (s.readReg64 (.gpr 2#5) + 24#64))
    (okK : RdOk s W (s.readReg64 (.gpr 1#5) + 0#64)) :
    ∃ u, Seg base sha ret s u (proTr base s.sp (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 2#5))
        (s.readReg64 (.gpr 3#5))) ∧
      Ctx base sha s F W u ∧ ProOut base s u := by
  generalize hK : s.readReg64 (.gpr 3#5) = K at rc ⊢
  generalize hL : s.readReg64 (.gpr 2#5) = L at okP okB okF okS ⊢
  generalize hN : s.readReg64 (.gpr 1#5) = N at okK ⊢
  generalize hS : s.sp = S at wf region ⊢
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i6476 f19 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i6480 f20 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i6484 f21 (by decide)
  have m3 : u3.mem = s.mem := by rw [r3.mem, r2.mem, r1.mem]
  have k3 : u3.readReg64 (.gpr 3#5) = K := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), hK]
  have e8 : K + 0#64 + 8#64 = K + 0#64 + BitVec.ofNat 64 8 := rfl
  obtain ⟨u4, s4, c4, pc4, m4, v9, v10, o4, sp4, _⟩ := step_ldp (ret := ret) (r1 := 9#5) (r2 := 10#5)
    c3 r3.pc (by decide) i6488 rfl f9 f10 (by decide) (by decide) (by decide)
    (by rw [k3, m3]; simpa using canRead_range _ (K + 0#64) 16 0 8 (by omega) rc)
    (by rw [k3, m3, e8]; exact canRead_range _ _ 16 8 8 (by omega) rc)
  rw [k3, m3] at v9 v10
  have sp4' : u4.sp = S := by rw [c4.sp, hS]
  have spr4 : u4.readReg64 .sp = S := by rw [readReg64_sp, sp4']
  have wfu : ∀ (t : State), Ctx base sha s F W t → ∀ k, k < 32 → t.mem.canWrite (S + 128#64 + BitVec.ofNat 64 k) 1 = true :=
    fun t ct k hk => by rw [(ct.keep _).2]; exact wf k hk
  have e136 : S + 128#64 + 8#64 = S + 128#64 + BitVec.ofNat 64 8 := rfl
  have e144 : S + 144#64 = S + 128#64 + BitVec.ofNat 64 16 := by bv_omega
  have e152 : S + 152#64 = S + 128#64 + BitVec.ofNat 64 24 := by bv_omega
  have win : ∀ c, c + 8 ≤ 32 → ∀ p, Within (S + 128#64 + BitVec.ofNat 64 c) 8 p → Within (S + 128#64) 32 p :=
    fun c hc p hp => within_shift_n hp hc (by omega)
  obtain ⟨u5, s5, c5, pc5, m5, g5, sp5⟩ := step_stp (ret := ret) (r1 := .gpr 9#5) (r2 := .gpr 10#5) (b := .sp)
    c4 pc4 (by decide) i6492 (spAligned_of_toNat u4 (by rw [sp4', ← hS]; exact al))
    (by rw [spr4]; simpa using canWrite_range _ (S + 128#64) 32 0 8 (by omega) (wfu u4 c4))
    (by rw [spr4, e136]; exact canWrite_range _ _ 32 8 8 (by omega) (wfu u4 c4))
    (by rw [spr4]; intro p hp; rcases hp with hp | hp
        · exact region p (win 0 (by omega) p (by simpa using hp))
        · rw [e136] at hp; exact region p (win 8 (by omega) p hp))
  rw [spr4, v9, v10, m4, m3] at m5
  have l5 : u5.readReg64 (.gpr 2#5) = L := by
    rw [g5, o4 _ (by decide) (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide), hL]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 pc5 (by decide) i6496 f22 (by decide) l5 okP
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret) c6 r6.pc (by decide) i6500 f23 (by decide)
    (by rw [r6.other _ (by decide), l5]) okB
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c7 r7.pc (by decide) i6504 f9 (by decide)
    (by rw [r7.other _ (by decide), r6.other _ (by decide), l5]) okF
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret) c8 r8.pc (by decide) i6508 f25 (by decide)
    (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), l5]) okS
  have sp9 : u9.sp = S := by rw [c9.sp, hS]
  obtain ⟨u10, s10, c10, pc10, m10, g10, sp10⟩ := step_str_sp (ret := ret) c9 r9.pc (by decide) i6512
    (by rw [sp9, ← hS]; exact al) (by rw [sp9, e144]; exact canWrite_range _ _ 32 16 8 (by omega) (wfu u9 c9))
    (by rw [sp9, e144]; exact fun p hp => region p (win 16 (by omega) p hp))
  have sp10' : u10.sp = S := by rw [sp10, sp9]
  obtain ⟨u11, s11, c11, pc11, m11, g11, sp11⟩ := step_str_sp (ret := ret) c10 pc10 (by decide) i6516
    (by rw [sp10', ← hS]; exact al) (by rw [sp10', e152]; exact canWrite_range _ _ 32 24 8 (by omega) (wfu u10 c10))
    (by rw [sp10', e152]; exact fun p hp => region p (win 24 (by omega) p hp))
  have n11 : u11.readReg64 (.gpr 20#5) = N := by
    rw [g11, g10, r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide),
      g5, o4 _ (by decide) (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide), hN]
  obtain ⟨u12, s12, c12, r12⟩ := step_ld (ret := ret) c11 pc11 (by decide) i6520 f24 (by decide) n11 okK
  -- memory facts
  have m9 : u9.mem = u5.mem := by rw [r9.mem, r8.mem, r7.mem, r6.mem]
  have v22 : u9.readReg64 (.gpr 22#5) = s.mem.read64 (L + 0#64) := by
    rw [r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide), r6.val]
  have v9' : u10.readReg64 (.gpr 9#5) = s.mem.read64 (L + 16#64) := by
    rw [g10, r9.other _ (by decide), r8.val]
  rw [sp9, m9, m5, v22] at m10
  rw [sp10', m10, v9'] at m11
  have mu : u12.mem = (((s.mem.write64 (S + 128#64) (s.mem.read64 (K + 0#64))).write64 (S + 128#64 + 8#64)
      (s.mem.read64 (K + 0#64 + 8#64))).write64 (S + 144#64) (s.mem.read64 (L + 0#64))).write64 (S + 152#64)
      (s.mem.read64 (L + 16#64)) := by rw [r12.mem, m11]
  rw [k3] at s4
  rw [spr4] at s5
  rw [sp9] at s10
  rw [sp10'] at s11
  subst hS
  refine ⟨u12, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
    (s10.trans (s11.trans s12)))))))))), c12, ⟨r12.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [r12.val, hN], ?_, ?_, ?_, ?_⟩⟩
  · rw [r12.other _ (by decide), g11, g10, r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide),
      r6.other _ (by decide), g5, o4 _ (by decide) (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.val]
  · rw [r12.other _ (by decide)]; exact n11.trans hN.symm
  · rw [r12.other _ (by decide), g11, g10, r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide),
      r6.other _ (by decide), g5, o4 _ (by decide) (by decide), r3.val, r2.other _ (by decide),
      r1.other _ (by decide), hK]
  · rw [r12.other _ (by decide), g11, g10, hL]; exact v22
  · rw [r12.other _ (by decide), g11, g10, r9.other _ (by decide), r8.other _ (by decide), r7.val, hL]
  · rw [r12.other _ (by decide), g11, hL]; exact v9'
  · rw [r12.other _ (by decide), g11, g10, r9.val, hL]
  · intro k hk
    rw [mu, hK]
    have n1 : ¬Within (s.sp + 152#64) 8 (s.sp + 128#64 + BitVec.ofNat 64 k) := by unfold Within; bv_omega
    have n2 : ¬Within (s.sp + 144#64) 8 (s.sp + 128#64 + BitVec.ofNat 64 k) := by unfold Within; bv_omega
    rw [read8_write64_out _ _ _ _ n1, read8_write64_out _ _ _ _ n2]
    exact copy16 _ _ _ k hk
  · rw [mu, hL, read64_write64_sep _ _ _ _ (by
      rw [e152, e144]; exact sep8_offsets _ 24 16 (by omega) (by omega) (by omega)), read64_write64_same]
  · rw [mu, hL, read64_write64_same]
  · intro p hp
    rw [mu]
    have n1 : ¬Within (s.sp + 152#64) 8 p := fun h => hp (win 24 (by omega) p (by rw [← e152]; exact h))
    have n2 : ¬Within (s.sp + 144#64) 8 p := fun h => hp (win 16 (by omega) p (by rw [← e144]; exact h))
    have n3 : ¬Within (s.sp + 128#64 + 8#64) 8 p := fun h => hp (win 8 (by omega) p h)
    have n4 : ¬Within (s.sp + 128#64) 8 p := fun h => hp (win 0 (by omega) p (by simpa using h))
    rw [read8_write64_out _ _ _ _ n1, read8_write64_out _ _ _ _ n2, read8_write64_out _ _ _ _ n3,
      read8_write64_out _ _ _ _ n4]

end Ssz.ARM64.ssz_decode_value
