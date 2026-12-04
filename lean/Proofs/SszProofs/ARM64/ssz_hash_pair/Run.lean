import SszProofs.ARM64.ssz_hash_pair.CallEntry

/-!
The whole call of `ssz_hash_pair` on ARM64 under the imported model: ENTER,
both copies, the call of the linked `crypto_sha256` through its checked
theorem, `mov x0, #0` and LEAVE.

`hash_pair_run` proves, from the machine entry conditions `Entry`:
- termination at the caller's return address within 29 + 8512 steps,
- status 0 in X0, SP and X19 to X30 as at entry (AAPCS64, X29 chain),
- `out` holds SHA-256 of the 64 bytes `left || right` read at entry, with
  asm-crypto's reference `Crypto.Reference.sha256`,
- no other byte changes outside the frame record, the callee's stack, `out`
  and the 64 input bytes of the `sha` ByteList.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000

theorem cell_canRead {m m' : Arm64.Memory} {fp p : BitVec 64}
    (same : ∀ q, Within fp 96 q → m'.cells q = m.cells q) (hp : Within fp 96 p) :
    m'.canRead p 1 = m.canRead p 1 := by
  apply canRead_cells_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact same p hp

theorem hash_pair_run {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf) :
    ∃ t n, Run (program base sha) n s t ∧ n ≤ 29 + 8512 ∧ t.status = .Running ∧
      t.pc = s.readReg64 (x 30) ∧ t.sp = s.sp ∧
      (∀ k, 19 ≤ k → k ≤ 30 → t.readReg64 (x k) = s.readReg64 (x k)) ∧
      t.readReg64 (x 0) = 0#64 ∧
      memoryBytes32 t.mem (s.readReg64 (x 3)) =
        (Crypto.Reference.sha256 (pairMessage s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2)))).2.map UInt8.toBitVec ∧
      (∀ p, ¬Within (fpOf s) 96 p → 416 ≤ (p - (fpOf s - 416#64)).toNat → ¬Within (s.readReg64 (x 3)) 32 p →
        ¬Within (buf + 24#64) 64 p → t.mem.read8 p = s.mem.read8 p) := by
  obtain ⟨t21, run21, at21⟩ := body_run e
  have fpA : (fpOf s).toNat % 16 = 0 := aligned_sub _ _ e.spAligned (by decide) (by have := e.spRoom; omega)
  have fpN : (fpOf s).toNat = s.sp.toNat - 96 := by
    rw [fpOf]
    have : s.sp + (0 - BitVec.ofNat 64 96) = s.sp - BitVec.ofNat 64 96 := by simp [BitVec.sub_eq_add_neg]
    rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; have := e.spRoom; omega)]
    simp
  have x0r : t21.readReg64 .x0 = buf := at21.x0
  have x1r : t21.readReg64 .x1 = s.readReg64 (x 3) := at21.x1
  have stk : entryStack t21 = fpOf s - 416#64 := by rw [entryStack, at21.sp]
  -- the asm-crypto caller entry of crypto_sha256
  have msgSize := msg_size s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))
  have entry := call_entry e at21
  obtain ⟨t22, n22, run22, bound22, ret⟩ := sha_call entry at21.linked
  rw [msgSize] at bound22
  -- mov x0, #0
  obtain ⟨_, _, _, _, _, code22⟩ := body_code
  have pc22 : t22.pc = base + BitVec.ofNat 64 4788 := by rw [ret.pc]; exact at21.x30
  let t23 := (t22.writeReg64 (x 0) ((0#16 : BitVec 16).zeroExtend 64)).advancePC
  have f23 : t23.mem = t22.mem ∧ t23.sp = t22.sp ∧ t23.status = t22.status ∧ t23.pc = t22.pc + 4#64 :=
    simple_facts t22 0#5 _
  have run23 : Run (program base sha) 1 t22 t23 := by
    refine run_cons ret.linked ret.running pc22 (by decide) (by decide) (body_plain 4788 (by simp)) code22 ?_
    rw [exec_movz]; exact .refl _
  -- the frame record survives the copies and the call
  have frameSame : ∀ p, Within (fpOf s) 96 p →
      t22.mem.read8 p = (enterMem s.mem (fpOf s) (fun n => s.readReg64 (x n))).read8 p := by
    intro p hp
    obtain ⟨a, b⟩ := frame_outside_call e p hp
    rw [read8_of_cell p (ret.frame p (by rw [stk]; exact a) (by rw [x1r]; exact b)), at21.mem]
    exact frame_kept e p hp
  have slots23 : SlotsHold t23.mem (fpOf s) (fun n => s.readReg64 (x n)) := by
    rw [f23.1]; exact slots_transfer frameSame (enter_slots _ _ _)
  have cellsSame : ∀ p, Within (fpOf s) 96 p → t22.mem.cells p = t21.mem.cells p := by
    intro p hp
    obtain ⟨a, b⟩ := frame_outside_call e p hp
    exact ret.frame p (by rw [stk]; exact a) (by rw [x1r]; exact b)
  have frameRead23 : ∀ k, k < 96 → t23.mem.canRead (t23.sp + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [f23.1, f23.2.1, ret.sp, at21.sp,
      cell_canRead cellsSame (within_offset (fpOf s) k 96 hk (by omega)), at21.mem, bodyMem]
    exact copyMem_canRead _ _ _ _ _ (copyMem_canRead _ _ _ _ _ (enter_canRead _ _ _ _ _ (e.frameRead k hk)))
  have lready : LeaveReady base sha 4792 t23 :=
    ⟨by rw [f23.1]; exact ret.linked, by rw [f23.2.2.1]; exact ret.running,
      by rw [f23.2.2.2, pc22, pc_step], by rw [f23.2.1, ret.sp, at21.sp]; exact fpA, frameRead23⟩
  obtain ⟨runL, memL, stL⟩ := leave_run leave_code lready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s t23 96 (by rw [f23.2.1, ret.sp, at21.sp]) slots23
  obtain ⟨_, _, _, lowF⟩ := leave_regs t23 96
  refine ⟨leaveState t23 96, 21 + n22 + 1 + 7, ((run21.trans run22).trans run23).trans runL, by omega, stL,
    pcF, spF, regsF, ?_, ?_, ?_⟩
  · rw [x, lowF 0#5 (by decide)]
    show ((t22.writeReg64 (.gpr 0#5) _).advancePC).readReg64 (.gpr 0#5) = _
    rw [advance_read, read_write_eq _ _ _ (by decide)]; rfl
  · rw [memL, f23.1, ← x1r]; rw [ret.digest]
  · intro p o1 o2 o3 o4
    rw [memL, f23.1, read8_of_cell p (ret.frame p (by rw [stk]; exact o2)
      (by rw [x1r]; exact Nat.le_of_not_lt o3)), at21.mem, bodyMem,
      copyMem_outside _ _ _ _ (fun h => o4 (by
        unfold Within at *
        have : p - (buf + 24#64) = 32#64 + (p - (buf + 24#64 + 32#64)) := by bv_omega
        rw [this, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)),
      copyMem_outside _ _ _ _ (fun h => o4 (by unfold Within at *; omega)),
      enter_outside _ _ _ _ o1]

end Ssz.ARM64.ssz_hash_pair
