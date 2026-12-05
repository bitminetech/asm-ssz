import SszProofs.ARM64.ssz_decode_value.PathJ4

/-!
Group (b), label 35, the delimiter clear itself (5980 to 6000): the byte at `next + data - 1`
loses bit `d`.

- `clr_run`: from 5980 in write mode, the state at 6004 with the memory of one more byte store.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt bytesAt roundUp8 ctxWrite)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem clr_run (he : entry m a) (A : Adm e m a) (hw : writes m a = true)
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 5980)
    {x c data d : Nat} (hd : d < 8) (hxd : x + 1 = c + data) (hcd : c + data < 2 ^ 64)
    (hv : valueRegion m a (BitVec.ofNat 64 x))
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c) :
    ∃ v evs', Core e m a v (evs ++ evs') ∧ evs'.length ≤ 6 ∧ v.pc = e.base + BitVec.ofNat 64 6004 ∧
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
  refine ⟨u6, _, by simpa only [List.append_assoc] using core6, by simp, pc6, fun j h14 h16 h17 => ?_, ?_⟩
  · rw [g6, r5.other _ h17, r4.other _ h14, r3.other _ h14, r2.other _ h17, r1.other _ h16]
  · rw [m6, v17'', r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]

end

end Ssz.ARM64.ssz_decode_value
