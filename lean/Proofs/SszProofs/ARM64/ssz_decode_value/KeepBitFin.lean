import SszProofs.ARM64.ssz_decode_value.PathJ3
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt bytesAt roundUp8)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem bits_fin_keeping (he : entry m a) (A : Adm e m a) (j288 : J288K stB e m a)
    {u : State} {evs : List Event} {stf : DState} (core : Core e m a u evs) (hl : evs.length + 38 ≤ stB m a)
    (pc : u.pc = e.base + BitVec.ofNat 64 6004)
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf)) {data c : Nat}
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data) (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : stf.next = c + roundUp8 data) (hdata : data ≤ 2 ^ 56)
    (hcw : u64At (fun p => u.mem.read8 p) a.cursor = stf.pos)
    (hhold : writes m a = true → HoldsStores (fun p => u.mem.read8 p) stf.writes)
    (before : KeepsUnstored m a u stf) : DoneKeeping e m a stB := by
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
  have kept : KeepsUnstored m a u8 stf := by
    intro hw p hp absent
    exact (out p (vr_not_cur he A hw hp 8 (by omega))).trans (before hw p hp absent)
  refine j288 u8 _ _ core8 ?_ j8.pc hst cur' kept
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end
end Ssz.ARM64.ssz_decode_value
