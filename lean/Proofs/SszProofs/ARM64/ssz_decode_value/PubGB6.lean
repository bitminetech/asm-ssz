import SszProofs.ARM64.ssz_decode_value.PubGB5
import SszProofs.ARM64.ssz_decode_value.PathJ8

/-!
Public trace, group B, one run: the end of a `BitList` part (label 35 from 5968) with its events.

- `clr_run_ev` (5980 to 6004), `bits_fin_ev` (6004 to 6024), `bits_mid_ev` (5968 to 6024).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt bytesAt roundUp8 ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 5980 to 6000, the delimiter clear. -/
def clrEv (base sp : BitVec 64) (x : Nat) : List Event :=
  [pev base 5980 sp, bev base 5984 sp false (BitVec.ofNat 64 x) 1, pev base 5988 sp, pev base 5992 sp,
    pev base 5996 sp, bev base 6000 sp true (BitVec.ofNat 64 x) 1]

/-- 6004 to 6024. -/
def finEv (base sp : BitVec 64) (cursor : Nat) : List Event :=
  [pev base 6004 sp, pev base 6008 sp, pev base 6012 sp, pev base 6016 sp,
    aev base 6020 sp true (BitVec.ofNat 64 cursor + BitVec.ofNat 64 8), pev base 6024 sp]

/-- 5968 to 6024. -/
def bmidEv (base sp : BitVec 64) (ctx cursor x d : Nat) (w : Bool) : List Event :=
  if d = 0 then pev base 5968 sp :: finEv base sp cursor
  else pev base 5968 sp :: aev base 5972 sp false (BitVec.ofNat 64 ctx + 16#64) :: pev base 5976 sp ::
    (if w then clrEv base sp x ++ finEv base sp cursor else finEv base sp cursor)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem clr_run_ev (he : entry m a) (A : Adm e m a) (hw : writes m a = true)
    {u₀ u : State} {evs₀ L : List Event} (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 5980)
    {x c data d : Nat} (hd : d < 8) (hxd : x + 1 = c + data) (hcd : c + data < 2 ^ 64)
    (hv : valueRegion m a (BitVec.ofNat 64 x))
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ clrEv e.base (T0 e).sp x) ∧ v.pc = e.base + BitVec.ofNat 64 6004 ∧
      (∀ j : BitVec 5, j ≠ 14#5 → j ≠ 16#5 → j ≠ 17#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      v.mem = u.mem.write8 (BitVec.ofNat 64 x) (u.mem.read8 (BitVec.ofNat 64 x) &&& ~~~(1#8 <<< d)) := by
  have hx64 : x < 2 ^ 64 := by omega
  have wq : writable m a (BitVec.ofNat 64 x) := Or.inr ⟨hw, hv⟩
  obtain ⟨_, vfs⟩ := (vr_facts he A hw hv).2
  obtain ⟨wq1, wq2, wq3, wq4, _, _⟩ := vr_facts he A hw hv
  -- 5980: next + data
  obtain ⟨u1, s1, c1, r1⟩ := step_addr (ret := ret e) core.ctx pc (by decide) i5980 (by decide) (by decide)
  have core1 := core.ext s1 c1 (good_pev1 A 5980)
    (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  have v16 : u1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (x + 1) := by
    rw [r1.val, x28, x27, ofNat_add, hxd]
  have hA : u1.readReg64 (.gpr 16#5) + 0xffffffffffffffff#64 = BitVec.ofNat 64 x := by
    rw [v16]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  -- 5984: the byte
  obtain ⟨u2, s2, c2, r2⟩ := step_ldurb (ret := ret e) c1 r1.pc (by decide) i5984 (by decide) (by decide)
    (by rw [hA]; exact vr_read he A hw c1 hv)
  rw [hA] at s2 r2
  have core2 := core1.ext s2 c2 (good_bev1 A 5984 false (fun h => absurd h (by decide)) (fun _ => Or.inr wq))
    (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  have v17 : u2.readReg64 (.gpr 17#5) = (u1.mem.read8 (BitVec.ofNat 64 x)).zeroExtend 64 := r2.val
  -- 5988: 1
  obtain ⟨u3, s3, c3, r3⟩ := step_movz32 (ret := ret e) c2 r2.pc (by decide) i5988 (by decide) (by decide)
  have core3 := core2.ext s3 c3 (good_pev1 A 5988)
    (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  have v14 : u3.readReg64 (.gpr 14#5) = 1#64 := by rw [r3.val]; decide
  -- 5992: 1 << d
  obtain ⟨u4, s4, c4, r4⟩ := step_lslv32 (ret := ret e) c3 r3.pc (by decide) i5992 (by decide) (by decide)
  have core4 := core3.ext s4 c4 (good_pev1 A 5992)
    (fun j hj => r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r4.mem])
  have x24_3 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]; exact x24
  have v14' : u4.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (2 ^ d) := by
    rw [r4.val]; exact shl_val u3 hd v14 x24_3
  -- 5996: bic
  obtain ⟨u5, s5, c5, r5⟩ := step_bic32 (ret := ret e) c4 r4.pc (by decide) i5996 (by decide) (by decide)
  have core5 := core4.ext s5 c5 (good_pev1 A 5996)
    (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  have v17' : u4.readReg64 (.gpr 17#5) = (u1.mem.read8 (BitVec.ofNat 64 x)).zeroExtend 64 := by
    rw [r4.other _ (by decide), r3.other _ (by decide)]; exact v17
  have v17'' : (u5.readReg64 (.gpr 17#5)).truncate 8 =
      u1.mem.read8 (BitVec.ofNat 64 x) &&& ~~~(1#8 <<< d) := by
    rw [r5.val]; exact bic_val u4 _ hd v17' v14'
  have v16'' : u5.readReg64 (.gpr 16#5) = u1.readReg64 (.gpr 16#5) := by
    rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide)]
  -- 6000: store
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := step_sturb (ret := ret e) c5 r5.pc (by decide) i6000
    (by rw [v16'', hA, (c5.keep _).2]; exact wq3) (by rw [v16'', hA]; exact wq2)
  rw [v16'', hA] at s6 m6
  have core6 := core5.ext s6 c6 (good_bev1 A 6000 true (fun _ => wq) (fun h => absurd h (by decide)))
    (fun j _ => g6 j) (fun p hp => by
      have hne : p ≠ BitVec.ofNat 64 x := fun h => wq4 (h ▸ in_frame A (by unfold Within at hp; bv_omega))
      rw [m6, read8_write8, if_neg hne, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem])
  refine ⟨u6, core6.of_eq (by simp [clrEv]), pc6, fun j h14 h16 h17 => ?_, ?_⟩
  · rw [g6, r5.other _ h17, r4.other _ h14, r3.other _ h14, r2.other _ h17, r1.other _ h16]
  · rw [m6, v17'', r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]


theorem bits_fin_ev (he : entry m a) (A : Adm e m a)
    {u₀ u : State} {evs₀ L : List Event} {stf : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 6004)
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf)) {data c : Nat}
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data) (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : stf.next = c + roundUp8 data) (hdata : data ≤ 2 ^ 56)
    (hcw : u64At (fun p => u.mem.read8 p) a.cursor = stf.pos)
    (hhold : writes m a = true → HoldsStores (fun p => u.mem.read8 p) stf.writes) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ finEv e.base (T0 e).sp a.cursor) ∧ v.pc = e.base + BitVec.ofNat 64 7052 ∧
      CurAt m a v stf := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have nxt : stf.next < 2 ^ 64 := (walk_ok_facts he hst).1
  have hc8 : c + roundUp8 data < 2 ^ 64 := by rw [← hnext]; exact nxt
  -- 6004 .. 6016: next + round8 data
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret e) core.ctx pc (by decide) i6004 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := ret e) c3 r3.pc (by decide) i6008 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_andi (ret := ret e) c4 r4.pc (by decide) i6012 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i6016 (by decide) (by decide)
  have v4 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (data + 7) := by
    rw [r4.val, r3.val, x27]
    rw [show ((7#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 7 by decide, ofNat_add]
  have v5 : (u5.readReg64 (.gpr 10#5)).toNat = roundUp8 data := by
    rw [r5.val, v4, toNat_m8 _ (by omega)]; rfl
  have v6 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (c + roundUp8 data) := by
    rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), x28]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, v5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact (Nat.mod_eq_of_lt hc8).symm
  have m6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem]
  have x21 : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide)]
    exact core.x21
  have core6 := core.ext (s3.trans (s4.trans (s5.trans s6))) c6
    ((good_pev1 A 6004).append ((good_pev1 A 6008).append ((good_pev1 A 6012).append (good_pev1 A 6016))))
    (fun j hj => by
      rw [r6.other _ (by rcases hj with rfl | rfl | rfl <;> decide), r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide),
        r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide), r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)])
    (fun p _ => by rw [m6])
  -- 6020: cursor.next
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := step_str (ret := ret e) c6 r6.pc (by decide) i6020
    (by rw [x21]; exact cur_wr8 he A c6 8 (by omega)) (by rw [x21]; exact cur_ws he 8 (by omega))
  rw [x21, v6, m6] at m7
  rw [x21] at s7
  have core7 := core6.ext s7 c7 (good_cur he A (c := 8) (by omega) 6020 true) (fun j _ => g7 j)
    (fun p hp => by rw [m7, m6.symm]; exact read8_write64_out _ _ _ _ (cur_fr he A 8 (by omega) p hp))
  -- 6024: b 288
  obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := 7052) c7 pc7 (by decide) i6024 (by decide)
  have core8 := core7.ext s8 c8 (good_pev1 A 6024) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
  have m8 : u8.mem = u.mem.write64 (BitVec.ofNat 64 a.cursor + 8#64) (BitVec.ofNat 64 (c + roundUp8 data)) := by
    rw [j8.mem, m7]
  have out : ∀ p, ¬Within (BitVec.ofNat 64 a.cursor + 8#64) 8 p → u8.mem.read8 p = u.mem.read8 p := fun p hp => by
    rw [m8]; exact read8_write64_out _ _ _ _ hp
  have cur' : CurAt m a u8 stf := by
    refine ⟨?_, ?_, fun hw => ?_⟩
    · rw [← hcw]
      apply Ssz.ARM64.Contract.u64At_congr
      intro i hi
      exact out _ (by unfold Within Ssz.Layout.addr; bv_omega)
    · show u64At (fun p => u8.mem.read8 p) (a.cursor + 8) = stf.next % 2 ^ 64
      rw [u64At_read64 _ u8.mem (fun _ => rfl), ← ofNat_add, m8, read64_write64_same, BitVec.toNat_ofNat,
        hnext]
    · intro q y hq
      rw [← hhold hw q y hq]
      obtain ⟨w, hwm, h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem _ q y hq
      obtain ⟨hf, hr⟩ := (walk_ok_facts he hst).2 hw w hwm
      have hq64 : q < 2 ^ 64 := by
        have := hf (show 0 < w.2.size by omega); omega
      have hv : valueRegion m a (BitVec.ofNat 64 q) := hr _ (by
        unfold Ssz.Layout.Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]; omega)
      simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
      rw [out _ (vr_not_cur he A hw hv 8 (by omega))]
  exact ⟨u8, core8.of_eq (by simp [finEv]), j8.pc, cur'⟩


theorem bits_mid_ev (he : entry m a) (A : Adm e m a)
    {u₀ u : State} {evs₀ L : List Event} {r b : Nat} {stp : DState} {d data : Nat}
    (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 5968)
    (hsw : stp.writes = []) (hd : d < 8) (hdata : data ≤ 2 ^ 56) (hdd : d ≠ 0 → data = scope m a)
    (h0 : scope m a ≠ 0)
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bitSt m a r b stp d data)))
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next)
    (hcw : u64At (fun p => u.mem.read8 p) a.cursor = stp.pos + scope m a)
    (hhold : writes m a = true → HoldsStores (fun p => u.mem.read8 p)
      ([] ++ [partRefWrite r stp.next b (d + 8 * (scope m a - 1))] ++ [(stp.next, bytesAt m stp.pos data)]))
    (hcop : writes m a = true → ∀ j, j < data →
      u.mem.read8 (BitVec.ofNat 64 (stp.next + j)) = m (BitVec.ofNat 64 (stp.pos + j))) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ bmidEv e.base (T0 e).sp a.ctx a.cursor (stp.next + data - 1) d (writes m a)) ∧
      v.pc = e.base + BitVec.ofNat 64 7052 ∧ CurAt m a v (bitSt m a r b stp d data) := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have nxt : (bitSt m a r b stp d data).next < 2 ^ 64 := (walk_ok_facts he hst).1
  have hnext := bitSt_next m a r b stp d data
  have hnr : stp.next + roundUp8 data < 2 ^ 64 := by rw [← hnext]; exact nxt
  have hr8 : data ≤ roundUp8 data := by unfold roundUp8; omega
  have hnd : stp.next + data < 2 ^ 64 := by omega
  by_cases hd0 : d = 0
  · -- no clear
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 6004) core.ctx pc (by decide) i5968 (by decide)
      (by rw [x24, hd0])
    have core1 := core.ext s1 c1 (good_pev1 A 5968) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    obtain ⟨v, accv, pcv, curv⟩ := bits_fin_ev he A core1
      j1.pc hst (data := data) (c := stp.next) (by rw [j1.regs]; exact x27) (by rw [j1.regs]; exact x28)
      hnext hdata (by rw [j1.mem, bitSt_pos]; exact hcw)
      (fun hw => by
        rw [j1.mem, bitSt_writes m a r b stp d data hsw, if_pos hd0, List.append_nil]; exact hhold hw)
    exact ⟨v, accv.of_eq (by simp [bmidEv, finEv, hd0]), pcv, curv⟩
  · have hds : data = scope m a := hdd hd0
    have hd1 : 1 ≤ data := by omega
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i5968
      (by rw [x24]; exact (toNat_ne0 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).mpr hd0)
    have core1 := core.ext s1 c1 (good_pev1 A 5968) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    -- 5972: ctx.write
    obtain ⟨rX, vX, _⟩ := ctxw he A c1
    obtain ⟨hx, hX⟩ := ctx_rdv he
    obtain ⟨u2, s2, c2, r2⟩ := step_ldr (ret := ret e) c1 j1.pc (by decide) i5972 (by decide) (by decide)
      (by rw [core1.x19]; exact rX)
    rw [core1.x19] at s2
    have v16 : u2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r2.val, core1.x19, vX]
    have g2 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base 5972 (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
      have := good_rd A hx hX 5972; rw [← ofNat_add] at this; exact this
    have core2 := core1.ext s2 c2 g2
      (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
    have k2 : ∀ j, j ≠ 16#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [r2.other _ hj, j1.regs]
    by_cases hw : writes m a = true
    · -- 5976: write mode, 5980 .. 6000: the clear
      obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) c2 r2.pc (by decide) i5976
        (by rw [v16]; exact (wv_ne_iff he).mpr hw)
      have core3 := core2.ext s3 c3 (good_pev1 A 5976) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
      have mD : (stp.next, bytesAt m stp.pos data) ∈ (bitSt m a r b stp d data).writes := by
        rw [bitSt_writes m a r b stp d data hsw]; simp
      have rD := store_region he hst mD (fun _ => by omega) hw
      rw [Ssz.Layout.bytesAt_size] at rD
      have hv := rD.2 (data - 1) (by omega)
      rw [show stp.next + (data - 1) = stp.next + data - 1 by omega] at hv
      have x24' : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
        rw [j3.regs, k2 _ (by decide)]; exact x24
      have x27' : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
        rw [j3.regs, k2 _ (by decide)]; exact x27
      have x28' : u3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next := by
        rw [j3.regs, k2 _ (by decide)]; exact x28
      obtain ⟨u4, core4, pc4, rg4, mem4⟩ := clr_run_ev he A hw core3 j3.pc (x := stp.next + data - 1)
        (c := stp.next) (data := data) (d := d) hd (by omega) hnd hv x24' x27' x28'
      have m3 : u3.mem = u.mem := by rw [j3.mem, r2.mem, j1.mem]
      rw [m3] at mem4
      have x27'' : u4.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
        rw [rg4 _ (by decide) (by decide) (by decide)]; exact x27'
      have x28'' : u4.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next := by
        rw [rg4 _ (by decide) (by decide) (by decide)]; exact x28'
      have hwf := (walk_ok_facts he hst).2 hw
      have hwr := bitSt_writes m a r b stp d data hsw
      have hxv : valueRegion m a (BitVec.ofNat 64 (stp.next + data - 1)) := hv
      obtain ⟨_, _, _, _, vc, _⟩ := vr_facts he A hw hxv
      have hP : u64At (fun p => u4.mem.read8 p) a.cursor = (bitSt m a r b stp d data).pos := by
        rw [bitSt_pos, ← hcw]
        apply Ssz.ARM64.Contract.u64At_congr
        intro i hi
        rw [mem4, read8_write8, if_neg]
        intro h
        have := ofNat_inj (by omega) (by omega) h
        apply vc
        unfold Ssz.Layout.Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hH : writes m a = true → HoldsStores (fun p => u4.mem.read8 p) (bitSt m a r b stp d data).writes := by
        intro hw'
        rw [hwr, if_neg hd0]
        have h2 : (clrW m stp d data) = (stp.next + data - 1, ⟨#[byteAt m (stp.pos + data - 1) &&&
            ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩) := rfl
        rw [h2]
        refine hold_clr (M := fun p => u.mem.read8 p) (x := stp.next + data - 1) (by omega) ?_ ?_ ?_ (hhold hw')
        · show u4.mem.read8 (BitVec.ofNat 64 (stp.next + data - 1)) = _
          rw [mem4, read8_write8, if_pos rfl]
          have hb := hcop hw (data - 1) (by omega)
          rw [show stp.next + (data - 1) = stp.next + data - 1 by omega,
            show stp.pos + (data - 1) = stp.pos + data - 1 by omega] at hb
          rw [hb, clr_eq _ hd]
          rfl
        · intro p hp
          show u4.mem.read8 p = u.mem.read8 p
          rw [mem4, read8_write8, if_neg hp]
        · intro q z hq
          obtain ⟨w, hwm, h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem _ q z hq
          have hwm' : w ∈ (bitSt m a r b stp d data).writes := by
            rw [hwr, if_neg hd0]; exact List.mem_append_left _ hwm
          obtain ⟨hf, _⟩ := hwf w hwm'
          have := hf (show 0 < w.2.size by omega)
          omega
      obtain ⟨v, accv, pcv, curv⟩ := bits_fin_ev he A core4
        pc4 hst (data := data) (c := stp.next) x27'' x28'' hnext hdata hP hH
      exact ⟨v, accv.of_eq (by simp [bmidEv, finEv, clrEv, hd0, hw]), pcv, curv⟩
    · -- read mode: nothing to clear
      have hz : BitVec.ofNat 64 (ctxWrite m a.ctx) = 0#64 := by
        by_contra hne; exact hw ((wv_ne_iff he).mp hne)
      obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (ret := ret e) (d := 6004) c2 r2.pc (by decide) i5976 (by decide)
        (by rw [v16, hz])
      have core3 := core2.ext s3 c3 (good_pev1 A 5976) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
      obtain ⟨v, accv, pcv, curv⟩ := bits_fin_ev he A core3
        j3.pc hst (data := data) (c := stp.next) (by rw [j3.regs, k2 _ (by decide)]; exact x27)
        (by rw [j3.regs, k2 _ (by decide)]; exact x28) hnext hdata
        (by rw [j3.mem, r2.mem, j1.mem, bitSt_pos]; exact hcw) (fun hw' => absurd hw' hw)
      exact ⟨v, accv.of_eq (by simp [bmidEv, finEv, hd0, hw]), pcv, curv⟩


end

end Ssz.ARM64.ssz_decode_value.Pub
