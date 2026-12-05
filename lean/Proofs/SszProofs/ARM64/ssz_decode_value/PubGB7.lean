import SszProofs.ARM64.ssz_decode_value.PubGB6

/-!
Public trace, group B, one run: the delimiter of a `BitList` part (label 35, 5860 to 5964) with its events.

`jdelim_ev`: a refusal `LIMIT`, or the state at 7052 with the walk state `bitSt`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_z flags_c)
open Ssz.Layout (u64At byteAt bytesAt roundUp8 ctxWrite u64Bytes partRefBytes)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 5860 to 5888. -/
def jdEv1 (base sp : BitVec 64) (node : Nat) : List Event :=
  [pev base 5860 sp, pev base 5864 sp, pev base 5868 sp, pev base 5872 sp, pev base 5876 sp,
    aev base 5880 sp false (BitVec.ofNat 64 node + BitVec.ofNat 64 8), pev base 5884 sp, pev base 5888 sp]

/-- 5892 to 5904. -/
def jdEv2 (base sp : BitVec 64) (cursor : Nat) : List Event :=
  [aev base 5892 sp true (BitVec.ofNat 64 cursor + BitVec.ofNat 64 0), pev base 5896 sp, pev base 5900 sp,
    aev base 5904 sp false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 8)]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem jdelim_ev (he : entry m a) (A : Adm e m a) (bl : BaseLe)
    {u₀ u : State} {evs₀ L : List Event} {r b : Nat} {stp : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 5860)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList) (pr : PartRegs m a u r b) (cur : CurAt m a u stp)
    (hfit : stp.pos + scope m a ≤ endAddr m a) (h0 : scope m a ≠ 0)
    (hl0 : (byteAt m (stp.pos + scope m a - 1)).toNat ≠ 0)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos)
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a))
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat) :
    ((nd m a).length < Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) ∧
      ErrOut e m a u₀ evs₀ (L ++ jdEv1 e.base (T0 e).sp a.node ++ [pev e.base 7128 (T0 e).sp, pev e.base 7132 (T0 e).sp]) 17) ∨
    (¬ (nd m a).length < Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ jdEv1 e.base (T0 e).sp a.node ++ jdEv2 e.base (T0 e).sp a.cursor ++
        prEv e.base (T0 e).sp 5908 a.ctx r (writes m a) ++
        cinTr e.base 5928 (T0 e).sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 stp.pos) (BitVec.ofNat 64 stp.next)
          ((Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) + 7) / 8) (writes m a) ++
        bmidEv e.base (T0 e).sp a.ctx a.cursor
          (stp.next + (Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) + 7) / 8 - 1)
          (Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat) (writes m a)) ∧
        v.pc = e.base + BitVec.ofNat 64 7052 ∧
        CurAt m a v (bitSt m a r b stp (Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat)
          ((Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) + 7) / 8))) := by
  obtain ⟨hsw, hsp, hs0, hbc⟩ := part_facts he bl hp
  have sclt := scope_lt he hs0
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have nlt : stp.next < 2 ^ 64 := part_next_lt he hp
  have wvq := wv_eq m a
  have hsc : scope m a ≤ 2 ^ 56 := by omega
  have hsc1 : 1 ≤ scope m a := by omega
  have htr : ¬ endAddr m a < stp.pos + scope m a := by omega
  -- the byte `L`, `d`, `bits`, `data`
  set L := (byteAt m (stp.pos + scope m a - 1)).toNat with hL
  have hLlt : L < 256 := (byteAt m (stp.pos + scope m a - 1)).toNat_lt
  have hL0 : L ≠ 0 := hl0
  have hd : Nat.log2 L < 8 := log2_lt8 hL0 hLlt
  set d := Nat.log2 L with hdd
  have hbits : d + 8 * (scope m a - 1) < 2 ^ 61 := by omega
  set data := (d + 8 * (scope m a - 1) + 7) / 8 with hdt
  have hdata : data ≤ scope m a := by omega
  have hdata1 : d ≠ 0 → data = scope m a := by omega
  have hdata56 : data ≤ 2 ^ 56 := by omega
  -- 5860: clz
  obtain ⟨u1, s1, c1, r1⟩ := step_clz32 (ret := ret e) core.ctx pc (by decide) i5860 (by decide) (by decide)
  have v15 : u1.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (31 - d) := by
    rw [r1.val]; exact clz_val u hL0 hLlt x14
  have core1 := core.ext s1 c1 (good_pev1 A 5860)
    (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  -- 5864: 31
  obtain ⟨u2, s2, c2, r2⟩ := step_movz32 (ret := ret e) c1 r1.pc (by decide) i5864 (by decide) (by decide)
  have core2 := core1.ext s2 c2 (good_pev1 A 5864)
    (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  have v16 : u2.readReg64 (.gpr 16#5) = 31#64 := by rw [r2.val]; decide
  -- 5868: d = 31 - clz
  obtain ⟨u3, s3, c3, r3⟩ := step_sub32 (ret := ret e) c2 r2.pc (by decide) i5868 (by decide) (by decide)
  have v24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
    rw [r3.val]
    exact sub_val u2 hd v16 (by rw [r2.other _ (by decide)]; exact v15)
  have core3 := core2.ext s3 c3 (good_pev1 A 5868)
    (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  -- 5872: scope - 1
  obtain ⟨u4, s4, c4, r4⟩ := step_subi (ret := ret e) c3 r3.pc (by decide) i5872 (by decide) (by decide)
  have x25_3 : u3.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]; exact pr.x25
  have v16' : u4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (scope m a - 1) := by
    rw [r4.val, x25_3, show ((1#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 by decide]
    exact ofNat_sub64 hsc1 sclt
  have core4 := core3.ext s4 c4 (good_pev1 A 5872)
    (fun j hj => r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r4.mem])
  -- 5876: bits = d + 8 (scope - 1)
  obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := ret e) (k := 3) c4 r4.pc (by decide) i5876 (by decide) (by decide)
    (by decide)
  have v26 : u5.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (d + 8 * (scope m a - 1)) := by
    rw [r5.val, v16', r4.other _ (by decide), v24, shl3_ofNat _ (by omega), ofNat_add]
    congr 2; omega
  have core5 := core4.ext s5 c5 (good_pev1 A 5876)
    (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  -- 5880: length
  obtain ⟨okL, valL, gL, Llt⟩ := node_len he A 5880
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret e) c5 r5.pc (by decide) i5880 rfl (by decide) core5.x20 okL
  have v10 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).length := by rw [r6.val, valL]
  have core6 := core5.ext s6 c6 gL
    (fun j hj => r6.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
  -- 5884, 5888: LIMIT
  obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 r6.pc (by decide) i5884
  have core7 := core6.ext s7 c7 (good_pev1 A 5884) (fun j _ => f7.regs j) (fun p _ => by rw [f7.mem])
  have v26_6 : u6.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (d + 8 * (scope m a - 1)) := by
    rw [r6.other _ (by decide)]; exact v26
  have hi7 : ConditionHolds .HI u7.pstate = decide ((nd m a).length < d + 8 * (scope m a - 1)) := by
    rw [f7.pstate, hi_iff', v26_6, v10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Llt,
      Nat.mod_eq_of_lt (by omega)]
  by_cases hlim : (nd m a).length < d + 8 * (scope m a - 1)
  · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 7128) c7 f7.pc (by decide) i5888 (by decide)
      (by rw [hi7]; simp [hlim])
    have core8 := core7.ext s8 c8 (good_pev1 A 5888) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    exact Or.inl ⟨hlim, (done_err_ev A core8 j8.pc (c := 17) (by simp [refusals])
      (by rw [wvq, bits_part_lim hp hk htr h0 hl0 hlim]; rfl)).of_eq (by simp [jdEv1])⟩
  obtain ⟨u8, s8, c8, j8⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i5888 (by rw [hi7]; simp [hlim])
  have core8 := core7.ext s8 c8 (good_pev1 A 5888) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
  have hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bitSt m a r b stp d data)) := bits_part_ok hp hk htr h0 hl0 hlim
  have k8 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 24#5 → j ≠ 26#5 →
      u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h10 h15 h16 h24 h26 => by
    rw [j8.regs, f7.regs, r6.other _ h10, r5.other _ h26, r4.other _ h16, r3.other _ h24, r2.other _ h16,
      r1.other _ h15]
  have v26_8 : u8.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (d + 8 * (scope m a - 1)) := by
    rw [j8.regs, f7.regs, r6.other _ (by decide)]; exact v26
  have m8 : u8.mem = u.mem := by rw [j8.mem, f7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have x21 : u8.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core8.x21
  -- 5892: cursor.pos := pos + scope
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := step_str (ret := ret e) c8 j8.pc (by decide) i5892
    (by rw [x21]; exact cur_wr8 he A c8 0 (by omega)) (by rw [x21]; exact cur_ws he 0 (by omega))
  rw [x21, k8 _ (by decide) (by decide) (by decide) (by decide) (by decide), x12, m8] at m9
  rw [x21] at s9
  have cur9 : CurAt m a u9 { stp with pos := stp.pos + scope m a } :=
    cur_pos he cur hsw m9 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have core9 := core8.ext s9 c9 (good_cur he A (c := 0) (by omega) 5892 true) (fun j _ => g9 j)
    (fun p hp => by rw [m9, ← m8]; exact read8_write64_out _ _ _ _ (cur_fr he A 0 (by omega) p hp))
  -- 5896, 5900: data = (bits + 7) / 8
  obtain ⟨u10, s10, c10, r10⟩ := step_addi (ret := ret e) c9 pc9 (by decide) i5896 (by decide) (by decide)
  have core10 := core9.ext s10 c10 (good_pev1 A 5896)
    (fun j hj => r10.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r10.mem])
  obtain ⟨u11, s11, c11, r11⟩ := step_lsr (ret := ret e) (k := 3) c10 r10.pc (by decide) i5900 (by decide)
    (by decide) (by decide)
  have core11 := core10.ext s11 c11 (good_pev1 A 5900)
    (fun j hj => r11.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r11.mem])
  have v27 : u11.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
    rw [r11.val, r10.val, g9, v26_8,
      show ((7#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 7 by decide, ofNat_add, lsr3_ofNat _ (by omega)]
  -- 5904: next
  obtain ⟨u12, s12, c12, r12⟩ := step_ldr (ret := ret e) c11 r11.pc (by decide) i5904 (by decide) (by decide)
    (by rw [core11.x21]; exact cur_rd8 he A c11 8 (by omega))
  rw [core11.x21] at s12 r12
  have cur12 : CurAt m a u12 { stp with pos := stp.pos + scope m a } :=
    cur9.mem_eq (by rw [r12.mem, r11.mem, r10.mem])
  have v28 : u12.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next := by
    rw [r12.val]
    exact cur_next_val (st := { stp with pos := stp.pos + scope m a })
      (cur9.mem_eq (by rw [r11.mem, r10.mem]))
  have core12 := core11.ext s12 c12 (good_cur he A (c := 8) (by omega) 5904 false)
    (fun j hj => r12.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r12.mem])
  have k12 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 24#5 → j ≠ 26#5 → j ≠ 27#5 → j ≠ 28#5 →
      u12.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h10 h15 h16 h24 h26 h27 h28 => by
    rw [r12.other _ h28, r11.other _ h27, r10.other _ h27, g9, k8 _ h10 h15 h16 h24 h26]
  have v24_8 : u8.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
    rw [j8.regs, f7.regs, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide)]; exact v24
  have x24_12 : u12.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
    rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), g9]; exact v24_8
  have x26_12 : u12.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (d + 8 * (scope m a - 1)) := by
    rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), g9]; exact v26_8
  have x27_12 : u12.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
    rw [r12.other _ (by decide)]; exact v27
  have x11_12 : u12.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by
    rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x11
  -- the stores of the walk state
  have hwr := bitSt_writes m a r b stp d data hsw
  have hpr : partRefWrite r stp.next b (d + 8 * (scope m a - 1)) =
      (r, partRefBytes (stp.next - b) (d + 8 * (scope m a - 1))) := rfl
  have mPR : (r, partRefBytes (stp.next - b) (d + 8 * (scope m a - 1))) ∈ (bitSt m a r b stp d data).writes := by
    rw [hwr, ← hpr]; simp
  have mD : (stp.next, bytesAt m stp.pos data) ∈ (bitSt m a r b stp d data).writes := by
    rw [hwr]; simp
  have rPR := store_region he hst mPR
    (fun h => absurd h (by rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size]; decide))
  have rD := store_region he hst mD (fun _ => by omega)
  rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at rPR
  rw [Ssz.Layout.bytesAt_size] at rD
  -- 5908: WRITE_PARTREF
  obtain ⟨v1, corev, pcv, rg1, pb1, po1⟩ := partref_dec_ev he A partRef5908 (by decide) (by decide) core12
    (by rw [r12.pc])
    (by rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x22)
    (by rw [k12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x23)
    v28 x26_12 hbc nlt (by omega) rPR
  -- 5928: COPY_IN
  obtain ⟨w, corew, pcw, cop2, oth2, rg2⟩ := copy_dec_ev he A copyIn5928 (by decide) (by decide) corev pcv
    (by rw [rg1 _ (by decide)]; exact x11_12) (by rw [rg1 _ (by decide)]; exact v28)
    (by rw [rg1 _ (by decide)]; exact x27_12) (Nat.le_of_eq hsp.symm) (by omega) rD
  -- the memory after the copy
  have curb : ∀ i, i < 8 → w.mem.read8 (Ssz.Layout.addr (a.cursor + i)) =
      u12.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    have hcq : Ssz.Layout.Within a.cursor 16 (Ssz.Layout.addr (a.cursor + i)) := by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [oth2, po1]
    · intro hw j hj h
      have := (vr_facts he A hw ((rPR hw).2 j hj)).2.2.2.2.1
      rw [← h] at this; exact this hcq
    · intro hw j hj h
      have := (vr_facts he A hw ((rD hw).2 j hj)).2.2.2.2.1
      rw [← h] at this; exact this hcq
  have hcw : u64At (fun p => w.mem.read8 p) a.cursor = stp.pos + scope m a := by
    refine Eq.trans ?_ cur12.pos
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    exact curb i hi
  have hhold : writes m a = true → HoldsStores (fun p => w.mem.read8 p)
      ([] ++ [partRefWrite r stp.next b (d + 8 * (scope m a - 1))] ++ [(stp.next, bytesAt m stp.pos data)]) := by
    intro hw
    rw [hpr]
    apply holds_snoc
    · intro j hj
      rw [Ssz.Layout.bytesAt_size] at hj
      rw [Ssz.Proofs.Reference.DecodeStores.bytesAt_get! _ _ _ hj]
      unfold Ssz.Layout.byteAt
      show (⟨w.mem.read8 (BitVec.ofNat 64 (stp.next + j))⟩ : UInt8) = ⟨m (BitVec.ofNat 64 (stp.pos + j))⟩
      rw [cop2 hw j hj]
    · intro q y hq hn
      simp only [List.nil_append, lastStore] at hq
      split at hq
      · rename_i hin
        simp only [Option.some.injEq] at hq
        subst hq
        rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at hin
        obtain ⟨hq1, hq2⟩ := hin
        obtain ⟨hf16, hvr⟩ := rPR hw
        have hv := hvr (q - r) (by omega)
        rw [show r + (q - r) = q by omega] at hv
        unfold Ssz.Layout.byteAt
        show (⟨w.mem.read8 (BitVec.ofNat 64 q)⟩ : UInt8) = _
        rw [oth2]
        · have := pb1 hw (q - r) (by omega)
          rw [show r + (q - r) = q by omega] at this
          exact this
        · intro _ j hj h
          rw [Ssz.Layout.bytesAt_size] at hn
          have hjf := (rD hw).1
          have := ofNat_inj (by omega) (by omega) h
          exact hn ⟨by omega, by omega⟩
      · exact absurd hq (by simp)
  obtain ⟨vv, accv, pcvv, curv⟩ := bits_mid_ev he A corew
    pcw hsw hd hdata56 hdata1 h0 hst
    (by rw [rg2 _ (by decide) (by decide) (by decide) (by decide), rg1 _ (by decide)]; exact x24_12)
    (by rw [rg2 _ (by decide) (by decide) (by decide) (by decide), rg1 _ (by decide)]; exact x27_12)
    (by rw [rg2 _ (by decide) (by decide) (by decide) (by decide), rg1 _ (by decide)]; exact v28)
    hcw hhold cop2
  exact Or.inr ⟨hlim, vv, accv.of_eq (by simp [jdEv1, jdEv2, cw_bool he]), pcvv, curv⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
