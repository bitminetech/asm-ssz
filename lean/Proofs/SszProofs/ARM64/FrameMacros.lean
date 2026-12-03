import SszProofs.ARM64.Instructions

/-!
The ENTER and LEAVE macros of asm/core/arm64/ssz.s under the imported model.

`enter_run`: from a function's first instruction, seven steps store X29, X30
and X19 to X28 in the 96-byte frame record at `fp = sp - size`, set SP and
X29 to `fp`, and change no other register or byte. `leave_run`: from the first
LEAVE instruction, seven steps reload those registers from the frame record,
add `size` to SP and return to the reloaded X30. `frame_restores` combines the
two: when the body keeps SP and the frame record, the caller gets back SP and
X19 to X30, which is the AAPCS64 callee-saved state and the X29 frame chain.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-! ## The macro states -/

def stpPre (s : State) (r1 r2 : Reg) (off : BitVec 64) : State :=
  ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r1)).write64 (s.sp + off + 8#64)
    (s.readReg64 r2))).writeReg64 .sp (s.sp + off)).advancePC

def stpOff (s : State) (r1 r2 b : Reg) (off : BitVec 64) : State :=
  (s.setMem ((s.mem.write64 (s.readReg64 b + off) (s.readReg64 r1)).write64
    (s.readReg64 b + off + 8#64) (s.readReg64 r2))).advancePC

def movFp (s : State) : State := (s.writeReg64 (x 29) (s.readReg64 .sp + (0#12 : BitVec 12).zeroExtend 64)).advancePC

def ldpOff (s : State) (r1 r2 b : Reg) (off : BitVec 64) : State :=
  ((s.writeReg64 r1 (s.mem.read64 (s.readReg64 b + off))).writeReg64 r2
    (s.mem.read64 (s.readReg64 b + off + 8#64))).advancePC

def ldpPost (s : State) (r1 r2 : Reg) (off : BitVec 64) : State :=
  (((s.writeReg64 .sp (s.sp + off)).writeReg64 r1 (s.mem.read64 s.sp)).writeReg64 r2
    (s.mem.read64 (s.sp + 8#64))).advancePC

def enterState (s : State) (size : Nat) : State :=
  let s1 := stpPre s (x 29) (x 30) (0 - BitVec.ofNat 64 size)
  let s2 := movFp s1
  let s3 := stpOff s2 (x 19) (x 20) .sp 16#64
  let s4 := stpOff s3 (x 21) (x 22) .sp 32#64
  let s5 := stpOff s4 (x 23) (x 24) .sp 48#64
  let s6 := stpOff s5 (x 25) (x 26) .sp 64#64
  stpOff s6 (x 27) (x 28) .sp 80#64

def leaveState (t : State) (size : Nat) : State :=
  let t1 := ldpOff t (x 27) (x 28) .sp 80#64
  let t2 := ldpOff t1 (x 25) (x 26) .sp 64#64
  let t3 := ldpOff t2 (x 23) (x 24) .sp 48#64
  let t4 := ldpOff t3 (x 21) (x 22) .sp 32#64
  let t5 := ldpOff t4 (x 19) (x 20) .sp 16#64
  let t6 := ldpPost t5 (x 29) (x 30) (BitVec.ofNat 64 size)
  t6.setPC (t6.readReg64 (x 30))

/-- The twelve registers of the frame record, in slot order. -/
def savedRegs : List Nat := [29, 30, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

/-! ## Simple state facts -/

@[simp] theorem sp_writeReg64_gpr (s : State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).sp = s.sp := by
  simp only [State.writeReg64]

@[simp] theorem mem_writeReg64 (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

@[simp] theorem pc_writeReg64 (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).pc = s.pc := by
  cases r <;> rfl

@[simp] theorem status_writeReg64 (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status := by
  cases r <;> rfl

@[simp] theorem sp_writeReg64_sp (s : State) (v : BitVec 64) : (s.writeReg64 .sp v).sp = v := rfl

theorem read_write_gpr (s : State) (i j : BitVec 5) (v : BitVec 64) (hi : i ≠ 31#5) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = if j = i ∧ j ≠ 31#5 then v else s.readReg64 (.gpr j) := by
  by_cases hj : j = 31#5
  · subst hj; simp [State.readReg64, State.writeReg64, hi]
  · by_cases h : j = i
    · subst h; simp [State.readReg64, State.writeReg64, hj, RegFile.write, RegFile.read]
    · simp [State.readReg64, State.writeReg64, hj, hi, h, RegFile.write, RegFile.read]

@[simp] theorem readReg64_sp_gpr (s : State) (v : BitVec 64) (j : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := rfl

@[simp] theorem readReg64_sp (s : State) : s.readReg64 .sp = s.sp := rfl

@[simp] theorem setMem_sp (s : State) (m : Memory) : (s.setMem m).sp = s.sp := rfl
@[simp] theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] theorem setMem_pc (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] theorem setMem_status (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] theorem setMem_read (s : State) (m : Memory) (r : Reg) : (s.setMem m).readReg64 r = s.readReg64 r := by
  cases r <;> rfl
@[simp] theorem advance_sp (s : State) : s.advancePC.sp = s.sp := rfl
@[simp] theorem advance_mem (s : State) : s.advancePC.mem = s.mem := rfl
@[simp] theorem advance_pc (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] theorem advance_status (s : State) : s.advancePC.status = s.status := rfl
@[simp] theorem advance_read (s : State) (r : Reg) : s.advancePC.readReg64 r = s.readReg64 r := by
  cases r <;> rfl
@[simp] theorem setPC_sp (s : State) (v : BitVec 64) : (s.setPC v).sp = s.sp := rfl
@[simp] theorem setPC_mem (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl
@[simp] theorem setPC_pc (s : State) (v : BitVec 64) : (s.setPC v).pc = v := rfl
@[simp] theorem setPC_status (s : State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
@[simp] theorem setPC_read (s : State) (v : BitVec 64) (r : Reg) : (s.setPC v).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

theorem spAligned_of_toNat (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  simp only [State.spAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change s.sp.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem aligned_sub (sp : BitVec 64) (size : Nat) (h : sp.toNat % 16 = 0) (hs : size % 16 = 0)
    (le : size ≤ sp.toNat) : (sp + (0 - BitVec.ofNat 64 size)).toNat % 16 = 0 := by
  have : sp + (0 - BitVec.ofNat 64 size) = sp - BitVec.ofNat 64 size := by
    simp [BitVec.sub_eq_add_neg]
  rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-! ## Frame record addresses -/

theorem sep8_base_off (a : BitVec 64) (d : Nat) (h : 8 ≤ d) (hd : d < 2 ^ 63) :
    Sep8 a (a + BitVec.ofNat 64 d) := by
  have := sep8_offsets a 0 d (Or.inl (by omega)) (by omega) hd
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this

theorem sep8_off_base (a : BitVec 64) (d : Nat) (h : 8 ≤ d) (hd : d < 2 ^ 63) :
    Sep8 (a + BitVec.ofNat 64 d) a := by
  have := sep8_offsets a d 0 (Or.inr (by omega)) hd (by omega)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this

theorem add_lit (a : BitVec 64) (c d : Nat) :
    a + BitVec.ofNat 64 c + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canWrite_range (m : Memory) (a : BitVec 64) (size c n : Nat) (fits : c + n ≤ size)
    (w : ∀ k, k < size → m.canWrite (a + BitVec.ofNat 64 k) 1 = true) :
    m.canWrite (a + BitVec.ofNat 64 c) n = true := by
  apply caller_write_of_bytes
  intro i hi
  rw [add_lit]
  exact w _ (by omega)

theorem canRead_range (m : Memory) (a : BitVec 64) (size c n : Nat) (fits : c + n ≤ size)
    (r : ∀ k, k < size → m.canRead (a + BitVec.ofNat 64 k) 1 = true) :
    m.canRead (a + BitVec.ofNat 64 c) n = true := by
  apply caller_read_of_bytes
  intro i hi
  rw [add_lit]
  exact r _ (by omega)

theorem linked_write64 {base sha : BitVec 64} {m : Memory} (linked : Linked base sha m) (a v : BitVec 64)
    (w : m.canWrite a 8 = true) : Linked base sha (m.write64 a v) :=
  ⟨codeLoaded_writeSized linked.library .X64 a v w, codeLoaded_writeSized linked.crypto .X64 a v w, linked.reach⟩

theorem run_cons {base sha : BitVec 64} {s : State} {o : Nat} {i : Instr} {n : Nat} {t : State}
    (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 o) (aligned : o % 4 = 0) (inText : o < textBytes)
    (plain : relocations.any (·.offset == o) = false) (decoded : instrAt o = some i)
    (rest : Run (program base sha) n ((program base sha).evalInst i s) t) :
    Run (program base sha) (n + 1) s t :=
  .step (step_plain linked running pc aligned inText plain decoded) rest

/-- The seven ENTER words of a frame function at offset `o`. -/
structure EnterCode (o size : Nat) : Prop where
  aligned : o % 4 = 0
  inText : o + 28 ≤ textBytes
  plain : ∀ k, k < 7 → relocations.any (·.offset == o + 4 * k) = false
  i0 : instrAt o = some (.stp .W64 (x 29) (x 30) (.PreIndex .sp (0 - BitVec.ofNat 64 size)))
  i1 : instrAt (o + 4) = some (.addSubImm .W64 .ADD (x 29) .sp 0#12 false)
  i2 : instrAt (o + 8) = some (.stp .W64 (x 19) (x 20) (.Offset .sp 16#64))
  i3 : instrAt (o + 12) = some (.stp .W64 (x 21) (x 22) (.Offset .sp 32#64))
  i4 : instrAt (o + 16) = some (.stp .W64 (x 23) (x 24) (.Offset .sp 48#64))
  i5 : instrAt (o + 20) = some (.stp .W64 (x 25) (x 26) (.Offset .sp 64#64))
  i6 : instrAt (o + 24) = some (.stp .W64 (x 27) (x 28) (.Offset .sp 80#64))

/-- What ENTER needs: a running, aligned state at the first word, with 96 writable
bytes at the new frame record. -/
structure EnterReady (base sha : BitVec 64) (o size : Nat) (s : State) : Prop where
  linked : Linked base sha s.mem
  running : s.status = .Running
  pc : s.pc = base + BitVec.ofNat 64 o
  spAligned : s.sp.toNat % 16 = 0
  sizeAligned : size % 16 = 0
  sizeMin : 96 ≤ size
  room : size ≤ s.sp.toNat
  writable : ∀ k, k < 96 → s.mem.canWrite (s.sp + (0 - BitVec.ofNat 64 size) + BitVec.ofNat 64 k) 1 = true

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem enter_run {base sha : BitVec 64} {o size : Nat} {s : State}
    (code : EnterCode o size) (ready : EnterReady base sha o size s) :
    Run (program base sha) 7 s (enterState s size) ∧ Linked base sha (enterState s size).mem ∧
      (enterState s size).status = .Running := by
  generalize hfp : s.sp + (0 - BitVec.ofNat 64 size) = fp
  have w : ∀ c, c + 8 ≤ 96 → s.mem.canWrite (fp + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range s.mem fp 96 c 8 hc (by rw [← hfp]; exact ready.writable)
  have w0 : s.mem.canWrite fp 8 = true := by simpa using w 0 (by omega)
  have fpAligned : fp.toNat % 16 = 0 := by
    rw [← hfp]; exact aligned_sub _ _ ready.spAligned ready.sizeAligned ready.room
  have al : s.spAligned = true := spAligned_of_toNat s ready.spAligned
  have ts : textBytes = 10416 := rfl
  have inT := code.inText
  have al4 := code.aligned
  -- step 1: stp x29, x30, [sp, #-size]!
  have w1 : s.mem.canWrite (s.sp + (0 - BitVec.ofNat 64 size)) 8 = true := by rw [hfp]; exact w0
  have w1' : s.mem.canWrite (s.sp + (0 - BitVec.ofNat 64 size) + 8#64) 8 = true := by
    rw [hfp]; exact w 8 (by omega)
  let s1 := stpPre s (x 29) (x 30) (0 - BitVec.ofNat 64 size)
  have e1 := exec_stp_pre_sp (program base sha) s (x 29) (x 30) (0 - BitVec.ofNat 64 size) al w1 w1'
  have m1 : s1.mem = (s.mem.write64 fp (s.readReg64 (x 29))).write64 (fp + 8#64) (s.readReg64 (x 30)) := by
    simp only [s1, stpPre, advance_mem, mem_writeReg64, setMem_mem, hfp]
  have sp1 : s1.sp = fp := by simp only [s1, stpPre, advance_sp, sp_writeReg64_sp, hfp]
  have l1 : Linked base sha s1.mem := by
    rw [m1]; exact linked_write64 (linked_write64 ready.linked _ _ w0) _ _
      (by rw [canWrite_write64]; exact w 8 (by omega))
  have cw1 : ∀ a n, s1.mem.canWrite a n = s.mem.canWrite a n := by
    intro a n; rw [m1, canWrite_write64, canWrite_write64]
  -- step 2: mov x29, sp
  let s2 := movFp s1
  have sp2 : s2.sp = fp := by simp only [s2, movFp, x, advance_sp, sp_writeReg64_gpr, sp1]
  have mem2 : s2.mem = s1.mem := by simp only [s2, movFp, advance_mem, mem_writeReg64]
  -- steps 3 to 7
  let s3 := stpOff s2 (x 19) (x 20) .sp 16#64
  let s4 := stpOff s3 (x 21) (x 22) .sp 32#64
  let s5 := stpOff s4 (x 23) (x 24) .sp 48#64
  let s6 := stpOff s5 (x 25) (x 26) .sp 64#64
  let s7 := stpOff s6 (x 27) (x 28) .sp 80#64
  have sp3 : s3.sp = fp := by simp only [s3, stpOff, advance_sp, setMem_sp, sp2]
  have sp4 : s4.sp = fp := by simp only [s4, stpOff, advance_sp, setMem_sp, sp3]
  have sp5 : s5.sp = fp := by simp only [s5, stpOff, advance_sp, setMem_sp, sp4]
  have sp6 : s6.sp = fp := by simp only [s6, stpOff, advance_sp, setMem_sp, sp5]
  have alk : ∀ t : State, t.sp = fp → t.spAligned = true := fun t h => spAligned_of_toNat t (by rw [h]; exact fpAligned)
  have cwOff : ∀ (t : State), (∀ a n, t.mem.canWrite a n = s.mem.canWrite a n) → t.sp = fp →
      ∀ c, c + 16 ≤ 96 → t.mem.canWrite (t.readReg64 .sp + BitVec.ofNat 64 c) 8 = true ∧
        t.mem.canWrite (t.readReg64 .sp + BitVec.ofNat 64 c + 8#64) 8 = true := by
    intro t ht hsp c hc
    rw [readReg64_sp, hsp, ht, ht, add_lit]
    exact ⟨w c (by omega), w (c + 8) (by omega)⟩
  have stepMem : ∀ (t : State) (r1 r2 : Reg) (c : Nat), (∀ a n, t.mem.canWrite a n = s.mem.canWrite a n) →
      ∀ a n, (stpOff t r1 r2 .sp (BitVec.ofNat 64 c)).mem.canWrite a n = s.mem.canWrite a n := by
    intro t r1 r2 c ht a n
    simp only [stpOff, advance_mem, setMem_mem, canWrite_write64, ht]
  have stepLinked : ∀ (t : State) (r1 r2 : Reg) (c : Nat), (∀ a n, t.mem.canWrite a n = s.mem.canWrite a n) →
      t.sp = fp → c + 16 ≤ 96 → Linked base sha t.mem → Linked base sha (stpOff t r1 r2 .sp (BitVec.ofNat 64 c)).mem := by
    intro t r1 r2 c ht hsp hc l
    obtain ⟨a1, a2⟩ := cwOff t ht hsp c hc
    simp only [stpOff, advance_mem, setMem_mem]
    exact linked_write64 (linked_write64 l _ _ a1) _ _ (by rw [canWrite_write64]; exact a2)
  have cw2 : ∀ a n, s2.mem.canWrite a n = s.mem.canWrite a n := by intro a n; rw [mem2, cw1]
  have cw3 := stepMem s2 (x 19) (x 20) 16 cw2
  have cw4 := stepMem s3 (x 21) (x 22) 32 cw3
  have cw5 := stepMem s4 (x 23) (x 24) 48 cw4
  have cw6 := stepMem s5 (x 25) (x 26) 64 cw5
  have l2 : Linked base sha s2.mem := by rw [mem2]; exact l1
  have l3 := stepLinked s2 (x 19) (x 20) 16 cw2 sp2 (by omega) l2
  have l4 := stepLinked s3 (x 21) (x 22) 32 cw3 sp3 (by omega) l3
  have l5 := stepLinked s4 (x 23) (x 24) 48 cw4 sp4 (by omega) l4
  have l6 := stepLinked s5 (x 25) (x 26) 64 cw5 sp5 (by omega) l5
  have l7 := stepLinked s6 (x 27) (x 28) 80 cw6 sp6 (by omega) l6
  have st : ∀ t : State, t.status = .Running → (∀ r1 r2 c, (stpOff t r1 r2 .sp c).status = .Running) := by
    intro t h r1 r2 c; simp only [stpOff, advance_status, setMem_status, h]
  have st1 : s1.status = .Running := by simp only [s1, stpPre, advance_status, status_writeReg64, setMem_status, ready.running]
  have st2 : s2.status = .Running := by simp only [s2, movFp, advance_status, status_writeReg64, st1]
  have st3 := st s2 st2 (x 19) (x 20) 16#64
  have st4 := st s3 st3 (x 21) (x 22) 32#64
  have st5 := st s4 st4 (x 23) (x 24) 48#64
  have st6 := st s5 st5 (x 25) (x 26) 64#64
  have st7 := st s6 st6 (x 27) (x 28) 80#64
  have pcs : ∀ k, base + BitVec.ofNat 64 (o + 4 * k) + 4#64 = base + BitVec.ofNat 64 (o + 4 * (k + 1)) := by
    intro k; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]; congr 2
  have pc0 : s.pc = base + BitVec.ofNat 64 o := ready.pc
  have pc1 : s1.pc = base + BitVec.ofNat 64 (o + 4 * 1) := by
    simp only [s1, stpPre, advance_pc, pc_writeReg64, setMem_pc, pc0]
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]
  have pc2 : s2.pc = base + BitVec.ofNat 64 (o + 4 * 2) := by
    simp only [s2, movFp, advance_pc, pc_writeReg64, pc1, pcs]
  have pcStp : ∀ (t : State) k, t.pc = base + BitVec.ofNat 64 (o + 4 * k) → ∀ r1 r2 c,
      (stpOff t r1 r2 .sp c).pc = base + BitVec.ofNat 64 (o + 4 * (k + 1)) := by
    intro t k h r1 r2 c; simp only [stpOff, advance_pc, setMem_pc, h, pcs]
  have pc3 := pcStp s2 2 pc2 (x 19) (x 20) 16#64
  have pc4 := pcStp s3 3 pc3 (x 21) (x 22) 32#64
  have pc5 := pcStp s4 4 pc4 (x 23) (x 24) 48#64
  have pc6 := pcStp s5 5 pc5 (x 25) (x 26) 64#64
  have dec := fun k (hk : k < 7) => code.plain k hk
  refine ⟨?_, l7, st7⟩
  refine run_cons ready.linked ready.running pc0 (by omega) (by omega) (by simpa using dec 0 (by omega)) code.i0 ?_
  rw [e1]
  refine run_cons l1 st1 pc1 (by omega) (by omega) (dec 1 (by omega)) code.i1 ?_
  rw [exec_add_imm]
  refine run_cons l2 st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 ?_
  have c3 := cwOff s2 cw2 sp2 16 (by omega)
  change Run _ _ ((program base sha).evalInst _ s2) _
  rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s2 sp2) c3.1 c3.2]
  refine run_cons l3 st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 ?_
  have c4 := cwOff s3 cw3 sp3 32 (by omega)
  change Run _ _ ((program base sha).evalInst _ s3) _
  rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s3 sp3) c4.1 c4.2]
  refine run_cons l4 st4 pc4 (by omega) (by omega) (dec 4 (by omega)) code.i4 ?_
  have c5 := cwOff s4 cw4 sp4 48 (by omega)
  change Run _ _ ((program base sha).evalInst _ s4) _
  rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s4 sp4) c5.1 c5.2]
  refine run_cons l5 st5 pc5 (by omega) (by omega) (dec 5 (by omega)) code.i5 ?_
  have c6 := cwOff s5 cw5 sp5 64 (by omega)
  change Run _ _ ((program base sha).evalInst _ s5) _
  rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s5 sp5) c6.1 c6.2]
  refine run_cons l6 st6 pc6 (by omega) (by omega) (dec 6 (by omega)) code.i6 ?_
  have c7 := cwOff s6 cw6 sp6 80 (by omega)
  change Run _ _ ((program base sha).evalInst _ s6) _
  rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s6 sp6) c7.1 c7.2]
  exact .refl _

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The memory after ENTER: the twelve saved registers at `fp`, in slot order. -/
def enterMem (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) : Memory :=
  (((((((((((m.write64 fp (r 29)).write64 (fp + 8#64) (r 30)).write64 (fp + 16#64) (r 19)).write64
    (fp + 16#64 + 8#64) (r 20)).write64 (fp + 32#64) (r 21)).write64 (fp + 32#64 + 8#64) (r 22)).write64
    (fp + 48#64) (r 23)).write64 (fp + 48#64 + 8#64) (r 24)).write64 (fp + 64#64) (r 25)).write64
    (fp + 64#64 + 8#64) (r 26)).write64 (fp + 80#64) (r 27)).write64 (fp + 80#64 + 8#64) (r 28)

theorem gpr_ne_29 (j : BitVec 5) (h : j ≠ 29#5) (v : BitVec 64) (s : State) :
    (s.writeReg64 (x 29) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  rw [x, read_write_gpr s _ j v (by decide)]
  rw [if_neg (fun hh => h hh.1)]

theorem gpr_ne_29' (j : BitVec 5) (h : j ≠ 29#5) (v : BitVec 64) (s : State) :
    (s.writeReg64 (.gpr 29#5) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := gpr_ne_29 j h v s

theorem enter_regs (s : State) (size : Nat) :
    (enterState s size).sp = s.sp + (0 - BitVec.ofNat 64 size) ∧
    (enterState s size).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 ∧
    (enterState s size).status = s.status ∧
    (enterState s size).readReg64 (x 29) = s.sp + (0 - BitVec.ofNat 64 size) ∧
    (∀ j : BitVec 5, j ≠ 29#5 → (enterState s size).readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
    (enterState s size).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 size)) (fun n => s.readReg64 (x n)) := by
  have r29 : ∀ (t : State) (v : BitVec 64), (t.writeReg64 (x 29) v).readReg64 (x 29) = v := by
    intro t v
    rw [x, read_write_gpr t _ _ v (by decide)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [enterState, stpOff, stpPre, movFp, x, advance_sp, setMem_sp, sp_writeReg64_gpr, sp_writeReg64_sp]
  · simp only [enterState, stpOff, stpPre, movFp, advance_pc, setMem_pc, pc_writeReg64]
  · simp only [enterState, stpOff, stpPre, movFp, advance_status, setMem_status, status_writeReg64]
  · simp only [enterState, stpOff, stpPre, movFp, advance_read, setMem_read, r29, readReg64_sp,
      advance_sp, sp_writeReg64_sp]
    simp
  · intro j hj
    simp only [enterState, stpOff, stpPre, movFp, advance_read, setMem_read, gpr_ne_29 j hj, readReg64_sp_gpr]
  · simp only [enterState, stpOff, stpPre, movFp, enterMem, advance_mem, setMem_mem, mem_writeReg64,
      advance_read, setMem_read, readReg64_sp, advance_sp, setMem_sp, sp_writeReg64_gpr, x,
      sp_writeReg64_sp, readReg64_sp_gpr]
    simp (disch := decide) only [gpr_ne_29', advance_read, readReg64_sp_gpr, setMem_read]

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem within_shift {fp p : BitVec 64} {c : Nat} (hc : c + 8 ≤ 96)
    (h : Within (fp + BitVec.ofNat 64 c) 8 p) : Within fp 96 p := by
  unfold Within at *
  have e : p - fp = BitVec.ofNat 64 c + (p - (fp + BitVec.ofNat 64 c)) := by
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem within_base {fp p : BitVec 64} (h : Within fp 8 p) : Within fp 96 p := by
  unfold Within at *; omega

theorem enter_outside (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) (p : BitVec 64)
    (out : ¬Within fp 96 p) : (enterMem m fp r).read8 p = m.read8 p := by
  have o : ∀ c, c + 8 ≤ 96 → ¬Within (fp + BitVec.ofNat 64 c) 8 p := fun c hc h => out (within_shift hc h)
  simp only [enterMem, add_lit]
  rw [read8_write64_out _ _ _ _ (o 88 (by omega)), read8_write64_out _ _ _ _ (o 80 (by omega)),
    read8_write64_out _ _ _ _ (o 72 (by omega)), read8_write64_out _ _ _ _ (o 64 (by omega)),
    read8_write64_out _ _ _ _ (o 56 (by omega)), read8_write64_out _ _ _ _ (o 48 (by omega)),
    read8_write64_out _ _ _ _ (o 40 (by omega)), read8_write64_out _ _ _ _ (o 32 (by omega)),
    read8_write64_out _ _ _ _ (o 24 (by omega)), read8_write64_out _ _ _ _ (o 16 (by omega)),
    read8_write64_out _ _ _ _ (o 8 (by omega)),
    read8_write64_out _ _ _ _ (fun h => out (within_base h))]

theorem enter_perm (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) (p : BitVec 64) :
    (enterMem m fp r).perm p = m.perm p := by
  simp only [enterMem, perm_write64]

theorem enter_canRead (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) (p : BitVec 64) (n : Nat)
    (h : m.canRead p n = true) : (enterMem m fp r).canRead p n = true := by
  simp only [enterMem]
  repeat apply canRead_write64
  exact h

theorem enter_canWrite (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) (p : BitVec 64) (n : Nat) :
    (enterMem m fp r).canWrite p n = m.canWrite p n := by
  simp only [enterMem, canWrite_write64]

/-- The frame record after ENTER, read back as twelve doublewords. -/
def SlotsHold (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) : Prop :=
  m.read64 fp = r 29 ∧ m.read64 (fp + 8#64) = r 30 ∧ m.read64 (fp + 16#64) = r 19 ∧
  m.read64 (fp + 24#64) = r 20 ∧ m.read64 (fp + 32#64) = r 21 ∧ m.read64 (fp + 40#64) = r 22 ∧
  m.read64 (fp + 48#64) = r 23 ∧ m.read64 (fp + 56#64) = r 24 ∧ m.read64 (fp + 64#64) = r 25 ∧
  m.read64 (fp + 72#64) = r 26 ∧ m.read64 (fp + 80#64) = r 27 ∧ m.read64 (fp + 88#64) = r 28

theorem enter_slots (m : Memory) (fp : BitVec 64) (r : Nat → BitVec 64) :
    SlotsHold (enterMem m fp r) fp r := by
  simp only [SlotsHold, enterMem, add_lit, Nat.reduceAdd]
  simp (disch := first
      | exact sep8_offsets _ _ _ (by omega) (by omega) (by omega)
      | exact sep8_base_off _ _ (by omega) (by omega)
      | exact sep8_off_base _ _ (by omega) (by omega)) only
    [read64_write64_same, read64_write64_sep, and_self]

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The six LEAVE loads and the RET of a frame function, from offset `o`. -/
structure LeaveCode (o size : Nat) : Prop where
  aligned : o % 4 = 0
  inText : o + 28 ≤ textBytes
  plain : ∀ k, k < 7 → relocations.any (·.offset == o + 4 * k) = false
  i0 : instrAt o = some (.ldp .W64 false (x 27) (x 28) (.Offset .sp 80#64))
  i1 : instrAt (o + 4) = some (.ldp .W64 false (x 25) (x 26) (.Offset .sp 64#64))
  i2 : instrAt (o + 8) = some (.ldp .W64 false (x 23) (x 24) (.Offset .sp 48#64))
  i3 : instrAt (o + 12) = some (.ldp .W64 false (x 21) (x 22) (.Offset .sp 32#64))
  i4 : instrAt (o + 16) = some (.ldp .W64 false (x 19) (x 20) (.Offset .sp 16#64))
  i5 : instrAt (o + 20) = some (.ldp .W64 false (x 29) (x 30) (.PostIndex .sp (BitVec.ofNat 64 size)))
  i6 : instrAt (o + 24) = some (.ret (x 30))

structure LeaveReady (base sha : BitVec 64) (o : Nat) (u : State) : Prop where
  linked : Linked base sha u.mem
  running : u.status = .Running
  pc : u.pc = base + BitVec.ofNat 64 o
  spAligned : u.sp.toNat % 16 = 0
  readable : ∀ k, k < 96 → u.mem.canRead (u.sp + BitVec.ofNat 64 k) 1 = true

theorem leave_run {base sha : BitVec 64} {o size : Nat} {u : State}
    (code : LeaveCode o size) (ready : LeaveReady base sha o u) :
    Run (program base sha) 7 u (leaveState u size) ∧ (leaveState u size).mem = u.mem ∧
      (leaveState u size).status = .Running := by
  have r : ∀ c, c + 8 ≤ 96 → u.mem.canRead (u.sp + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canRead_range u.mem u.sp 96 c 8 hc ready.readable
  have ts : textBytes = 10416 := rfl
  have inT := code.inText
  have al4 := code.aligned
  have al : u.spAligned = true := spAligned_of_toNat u ready.spAligned
  have pcs : ∀ k, base + BitVec.ofNat 64 (o + 4 * k) + 4#64 = base + BitVec.ofNat 64 (o + 4 * (k + 1)) := by
    intro k; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]; congr 2
  let t1 := ldpOff u (x 27) (x 28) .sp 80#64
  let t2 := ldpOff t1 (x 25) (x 26) .sp 64#64
  let t3 := ldpOff t2 (x 23) (x 24) .sp 48#64
  let t4 := ldpOff t3 (x 21) (x 22) .sp 32#64
  let t5 := ldpOff t4 (x 19) (x 20) .sp 16#64
  let t6 := ldpPost t5 (x 29) (x 30) (BitVec.ofNat 64 size)
  have ldpFacts : ∀ (t : State) (r1 r2 : Reg) (c : BitVec 64), (r1 ≠ .sp ∧ r2 ≠ .sp) →
      (ldpOff t r1 r2 .sp c).sp = t.sp ∧ (ldpOff t r1 r2 .sp c).mem = t.mem ∧
      (ldpOff t r1 r2 .sp c).status = t.status ∧ (ldpOff t r1 r2 .sp c).pc = t.pc + 4#64 := by
    intro t r1 r2 c ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases r1 <;> cases r2 <;> simp_all [ldpOff]
    · simp only [ldpOff, advance_mem, mem_writeReg64]
    · simp only [ldpOff, advance_status, status_writeReg64]
    · simp only [ldpOff, advance_pc, pc_writeReg64]
  have nsp : ∀ n, x n ≠ .sp := fun n h => by cases h
  have f1 := ldpFacts u (x 27) (x 28) 80#64 ⟨nsp _, nsp _⟩
  have f2 := ldpFacts t1 (x 25) (x 26) 64#64 ⟨nsp _, nsp _⟩
  have f3 := ldpFacts t2 (x 23) (x 24) 48#64 ⟨nsp _, nsp _⟩
  have f4 := ldpFacts t3 (x 21) (x 22) 32#64 ⟨nsp _, nsp _⟩
  have f5 := ldpFacts t4 (x 19) (x 20) 16#64 ⟨nsp _, nsp _⟩
  have readAt : ∀ (t : State), t.sp = u.sp → t.mem = u.mem → ∀ c, c + 16 ≤ 96 →
      t.mem.canRead (t.readReg64 .sp + BitVec.ofNat 64 c) 8 = true ∧
      t.mem.canRead (t.readReg64 .sp + BitVec.ofNat 64 c + 8#64) 8 = true := by
    intro t hsp hm c hc
    rw [readReg64_sp, hsp, hm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_lit]
    exact ⟨r c (by omega), r (c + 8) (by omega)⟩
  have alk : ∀ t : State, t.sp = u.sp → checkRegSPAligned t .sp = true := fun t h =>
    spAligned_of_toNat t (by rw [h]; exact ready.spAligned)
  have sp1 : t1.sp = u.sp := f1.1
  have sp2 : t2.sp = u.sp := f2.1.trans sp1
  have sp3 : t3.sp = u.sp := f3.1.trans sp2
  have sp4 : t4.sp = u.sp := f4.1.trans sp3
  have sp5 : t5.sp = u.sp := f5.1.trans sp4
  have m1 : t1.mem = u.mem := f1.2.1
  have m2 : t2.mem = u.mem := f2.2.1.trans m1
  have m3 : t3.mem = u.mem := f3.2.1.trans m2
  have m4 : t4.mem = u.mem := f4.2.1.trans m3
  have m5 : t5.mem = u.mem := f5.2.1.trans m4
  have st1 : t1.status = .Running := f1.2.2.1.trans ready.running
  have st2 : t2.status = .Running := f2.2.2.1.trans st1
  have st3 : t3.status = .Running := f3.2.2.1.trans st2
  have st4 : t4.status = .Running := f4.2.2.1.trans st3
  have st5 : t5.status = .Running := f5.2.2.1.trans st4
  have pc0 : u.pc = base + BitVec.ofNat 64 o := ready.pc
  have pc1 : t1.pc = base + BitVec.ofNat 64 (o + 4 * 1) := by
    rw [f1.2.2.2, pc0]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]
  have pc2 : t2.pc = base + BitVec.ofNat 64 (o + 4 * 2) := by rw [f2.2.2.2, pc1, pcs]
  have pc3 : t3.pc = base + BitVec.ofNat 64 (o + 4 * 3) := by rw [f3.2.2.2, pc2, pcs]
  have pc4 : t4.pc = base + BitVec.ofNat 64 (o + 4 * 4) := by rw [f4.2.2.2, pc3, pcs]
  have pc5 : t5.pc = base + BitVec.ofNat 64 (o + 4 * 5) := by rw [f5.2.2.2, pc4, pcs]
  have m6 : t6.mem = u.mem := by simp only [t6, ldpPost, advance_mem, mem_writeReg64, m5]
  have st6 : t6.status = .Running := by simp only [t6, ldpPost, advance_status, status_writeReg64, st5]
  have pc6 : t6.pc = base + BitVec.ofNat 64 (o + 4 * 6) := by
    simp only [t6, ldpPost, advance_pc, pc_writeReg64, pc5, pcs]
  have l : ∀ t : State, t.mem = u.mem → Linked base sha t.mem := fun t h => by rw [h]; exact ready.linked
  have dec := fun k (hk : k < 7) => code.plain k hk
  refine ⟨?_, by simp only [leaveState, setPC_mem]; exact m6, by simp only [leaveState, setPC_status]; exact st6⟩
  refine run_cons ready.linked ready.running pc0 (by omega) (by omega) (by simpa using dec 0 (by omega)) code.i0 ?_
  have c1 := readAt u rfl rfl 80 (by omega)
  rw [exec_ldp_off _ _ _ _ _ _ (alk u rfl) c1.1 c1.2]
  refine run_cons (l t1 m1) st1 pc1 (by omega) (by omega) (dec 1 (by omega)) code.i1 ?_
  have c2 := readAt t1 sp1 m1 64 (by omega)
  change Run _ _ ((program base sha).evalInst _ t1) _
  rw [exec_ldp_off _ _ _ _ _ _ (alk t1 sp1) c2.1 c2.2]
  refine run_cons (l t2 m2) st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 ?_
  have c3 := readAt t2 sp2 m2 48 (by omega)
  change Run _ _ ((program base sha).evalInst _ t2) _
  rw [exec_ldp_off _ _ _ _ _ _ (alk t2 sp2) c3.1 c3.2]
  refine run_cons (l t3 m3) st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 ?_
  have c4 := readAt t3 sp3 m3 32 (by omega)
  change Run _ _ ((program base sha).evalInst _ t3) _
  rw [exec_ldp_off _ _ _ _ _ _ (alk t3 sp3) c4.1 c4.2]
  refine run_cons (l t4 m4) st4 pc4 (by omega) (by omega) (dec 4 (by omega)) code.i4 ?_
  have c5 := readAt t4 sp4 m4 16 (by omega)
  change Run _ _ ((program base sha).evalInst _ t4) _
  rw [exec_ldp_off _ _ _ _ _ _ (alk t4 sp4) c5.1 c5.2]
  refine run_cons (l t5 m5) st5 pc5 (by omega) (by omega) (dec 5 (by omega)) code.i5 ?_
  have c6 : t5.mem.canRead t5.sp 8 = true ∧ t5.mem.canRead (t5.sp + 8#64) 8 = true := by
    rw [sp5, m5]
    exact ⟨by simpa using r 0 (by omega), r 8 (by omega)⟩
  change Run _ _ ((program base sha).evalInst _ t5) _
  rw [exec_ldp_post_sp _ _ _ _ _ (spAligned_of_toNat t5 (by rw [sp5]; exact ready.spAligned)) c6.1 c6.2]
  refine run_cons (l t6 m6) st6 pc6 (by omega) (by omega) (dec 6 (by omega)) code.i6 ?_
  change Run _ _ ((program base sha).evalInst _ t6) _
  rw [exec_ret]
  exact .refl _

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem read_write_ne (s : State) (i j : BitVec 5) (v : BitVec 64) (hi : i ≠ 31#5) (h : j ≠ i) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  rw [read_write_gpr s i j v hi, if_neg (fun hh => h hh.1)]

theorem read_write_eq (s : State) (i : BitVec 5) (v : BitVec 64) (hi : i ≠ 31#5) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr i) = v := by
  rw [read_write_gpr s i i v hi, if_pos ⟨rfl, hi⟩]

theorem read_write_sp_gpr (s : State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).readReg64 .sp = s.readReg64 .sp := by
  simp only [readReg64_sp, sp_writeReg64_gpr]

theorem leave_regs (u : State) (size : Nat) :
    (leaveState u size).sp = u.sp + BitVec.ofNat 64 size ∧
    (leaveState u size).pc = u.mem.read64 (u.sp + 8#64) ∧
    SlotsHold u.mem u.sp (fun n => (leaveState u size).readReg64 (x n)) ∧
    (∀ j : BitVec 5, j.toNat < 19 → (leaveState u size).readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [leaveState, ldpPost, ldpOff, x, setPC_sp, advance_sp, sp_writeReg64_gpr, sp_writeReg64_sp,
      readReg64_sp]
  · simp only [leaveState, ldpPost, ldpOff, x, setPC_pc, advance_read, advance_sp, advance_mem,
      sp_writeReg64_gpr, mem_writeReg64]
    simp (disch := decide) only [read_write_eq, read_write_ne]
  · simp only [SlotsHold, leaveState, ldpPost, ldpOff, x, setPC_read, advance_read, advance_sp, advance_mem,
      sp_writeReg64_gpr, mem_writeReg64, sp_writeReg64_sp, readReg64_sp, readReg64_sp_gpr, add_lit, Nat.reduceAdd]
    simp (disch := decide) only [read_write_eq, read_write_ne, readReg64_sp_gpr]
    simp
  · intro j hj
    have n : ∀ k : Nat, 19 ≤ k → k < 31 → j ≠ BitVec.ofNat 5 k := by
      intro k h1 h2 h; subst h; simp at hj; omega
    have n19 := n 19 (by omega) (by omega)
    have n20 := n 20 (by omega) (by omega)
    have n21 := n 21 (by omega) (by omega)
    have n22 := n 22 (by omega) (by omega)
    have n23 := n 23 (by omega) (by omega)
    have n24 := n 24 (by omega) (by omega)
    have n25 := n 25 (by omega) (by omega)
    have n26 := n 26 (by omega) (by omega)
    have n27 := n 27 (by omega) (by omega)
    have n28 := n 28 (by omega) (by omega)
    have n29 := n 29 (by omega) (by omega)
    have n30 := n 30 (by omega) (by omega)
    simp only [leaveState, ldpPost, ldpOff, x, setPC_read, advance_read]
    simp (disch := first | decide | assumption) only [read_write_ne, advance_read, readReg64_sp_gpr]

/-- ENTER, a body that keeps SP and the frame record, then LEAVE: the caller
gets back SP, X19 to X30, and control at its own X30. -/
theorem frame_restores (s u : State) (size : Nat)
    (sp : u.sp = s.sp + (0 - BitVec.ofNat 64 size))
    (slots : SlotsHold u.mem (s.sp + (0 - BitVec.ofNat 64 size)) (fun n => s.readReg64 (x n))) :
    (leaveState u size).sp = s.sp ∧ (leaveState u size).pc = s.readReg64 (x 30) ∧
    (∀ n, 19 ≤ n → n ≤ 30 → (leaveState u size).readReg64 (x n) = s.readReg64 (x n)) := by
  obtain ⟨lsp, lpc, lslots, _⟩ := leave_regs u size
  rw [sp] at lslots lpc
  refine ⟨by rw [lsp, sp]; bv_omega, by rw [lpc]; exact slots.2.1, ?_⟩
  intro n h1 h2
  obtain ⟨a29, a30, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := lslots
  obtain ⟨b29, b30, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28⟩ := slots
  interval_cases n
  · exact a19.symm.trans b19
  · exact a20.symm.trans b20
  · exact a21.symm.trans b21
  · exact a22.symm.trans b22
  · exact a23.symm.trans b23
  · exact a24.symm.trans b24
  · exact a25.symm.trans b25
  · exact a26.symm.trans b26
  · exact a27.symm.trans b27
  · exact a28.symm.trans b28
  · exact a29.symm.trans b29
  · exact a30.symm.trans b30

end Ssz.ARM64
