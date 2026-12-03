import SszProofs.ARM64.ssz_hash_pair.Run
import SszProofs.ARM64.TraceMacros
import SszProofs.ARM64.ShaTrace

/-!
The traced call of `ssz_hash_pair` on ARM64: the same steps as `body_run` and
`hash_pair_run`, as a `Walk` with its events in closed form.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The footprint of the `crypto_sha256` call of `ssz_hash_pair`. -/
def callFootprint (sha buf out fp : BitVec 64) : List DataAccess :=
  [⟨false, buf, 24⟩, ⟨false, buf + 24#64, 64⟩, ⟨false, sha, 896⟩,
   ⟨false, fp - 416#64, 416⟩, ⟨true, fp - 416#64, 416⟩, ⟨true, out, 32⟩]

/-- The events from the entry to the first instruction of `crypto_sha256`, from
public values: SP, the four arguments and the `sha` ByteList address. -/
def bodyTrace (base sha sp ctx left right out buf : BitVec 64) : List Event :=
  let fp := sp + (0 - BitVec.ofNat 64 96)
  enterTrace base 4704 sp 96 ++
  [⟨base + BitVec.ofNat 64 4732, fp, [⟨false, ctx + 32#64, 8⟩], none⟩,
   plainEvent (base + BitVec.ofNat 64 4736) fp] ++
  copyTrace base 4740 fp left (buf + 24#64) ++
  [plainEvent (base + BitVec.ofNat 64 4756) fp] ++
  copyTrace base 4760 fp right (buf + 24#64 + 32#64) ++
  [plainEvent (base + BitVec.ofNat 64 4776) fp, plainEvent (base + BitVec.ofNat 64 4780) fp,
   ⟨base + BitVec.ofNat 64 4784, fp - 416#64, callFootprint sha buf out fp, some sha⟩]

/-- The events after `crypto_sha256` returns: `mov x0, #0`, LEAVE and RET. -/
def tailTrace (base sp : BitVec 64) : List Event :=
  plainEvent (base + BitVec.ofNat 64 4788) (sp + (0 - BitVec.ofNat 64 96)) ::
    leaveTrace base 4792 (sp + (0 - BitVec.ofNat 64 96)) 96

theorem body_seg {base sha ret : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf) :
    ∃ t, (∀ u evs, RetSeg base sha t u evs → Seg base sha ret s u (bodyTrace base sha s.sp (s.readReg64 (x 0))
        (s.readReg64 (x 1)) (s.readReg64 (x 2)) (s.readReg64 (x 3)) buf ++ evs)) ∧ AtCall base sha s buf t ∧
      t.readReg64 (x 18) = s.readReg64 (x 18) := by
  have ts : textBytes = 10416 := rfl
  have ready : EnterReady base sha 4704 96 s :=
    ⟨e.linked, e.running, e.pc, e.spAligned, by decide, by decide, by have := e.spRoom; omega, e.frameWrite⟩
  obtain ⟨run7, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨sp7, pc7, _, x29_7, regs7, mem7⟩ := enter_regs s 96
  let s7 := enterState s 96
  have pc7' : s7.pc = base + BitVec.ofNat 64 4732 := by
    show (enterState s 96).pc = _
    rw [pc7, e.pc]; simp only [pc_step]
  obtain ⟨code8, code9, code14, code19, code20, code22⟩ := body_code
  have plain := body_plain
  -- ldr x9, [x0, #32]
  have x0_7 : s7.readReg64 (x 0) = s.readReg64 (x 0) := regs7 0#5 (by decide)
  have ctx8 : s7.mem.canRead (s7.readReg64 (x 0) + 32#64) 8 = true := by
    rw [x0_7, show s7.mem = _ from mem7]; exact enter_canRead _ _ _ _ _ e.ctxRead
  have bufv : s7.mem.read64 (s7.readReg64 (x 0) + 32#64) = buf := by
    rw [x0_7, show s7.mem = _ from mem7, read64_outside_frame s _ e.ctxFrame, e.ctxSha]
  let s8 := (s7.writeReg64 (x 9) (s7.mem.read64 (s7.readReg64 (x 0) + 32#64))).advancePC
  have f8 : s8.mem = s7.mem ∧ s8.sp = s7.sp ∧ s8.status = s7.status ∧ s8.pc = s7.pc + 4#64 :=
    simple_facts s7 9#5 _
  have run8 : Run (program base sha) 1 s7 s8 := by
    refine run_cons l7 st7 pc7' (by decide) (by decide) (plain 4732 (by simp)) code8 ?_
    rw [exec_ldr_off _ _ _ _ _ rfl ctx8]; exact .refl _
  have x9_8 : s8.readReg64 (x 9) = buf := by
    show ((s7.writeReg64 (x 9) _).advancePC).readReg64 (x 9) = _
    rw [advance_read, x, read_write_eq _ _ _ (by decide)]; exact bufv
  -- add x10, x9, #24
  let s9 := (s8.writeReg64 (x 10) (s8.readReg64 (x 9) + (24#12 : BitVec 12).zeroExtend 64)).advancePC
  have f9 : s9.mem = s8.mem ∧ s9.sp = s8.sp ∧ s9.status = s8.status ∧ s9.pc = s8.pc + 4#64 :=
    simple_facts s8 10#5 _
  have pc8 : s8.pc = base + BitVec.ofNat 64 4736 := by rw [f8.2.2.2, pc7', pc_step]
  have run9 : Run (program base sha) 1 s8 s9 := by
    refine run_cons (by rw [f8.1]; exact l7) (by rw [f8.2.2.1]; exact st7) pc8 (by decide) (by decide)
      (plain 4736 (by simp)) code9 ?_
    rw [exec_add_imm]; exact .refl _
  have x10_9 : s9.readReg64 (.gpr 10#5) = buf + 24#64 := by
    show ((s8.writeReg64 (x 10) _).advancePC).readReg64 (x 10) = _
    rw [advance_read, x, read_write_eq _ _ _ (by decide), x9_8]; rfl
  have keep89 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → s9.readReg64 (.gpr j) = s7.readReg64 (.gpr j) := by
    intro j h9 h10
    show ((s8.writeReg64 (x 10) _).advancePC).readReg64 (.gpr j) = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) h10]
    show ((s7.writeReg64 (x 9) _).advancePC).readReg64 (.gpr j) = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) h9]
  have mem9 : s9.mem = s7.mem := by rw [f9.1, f8.1]
  have sp9 : s9.sp = fpOf s := by rw [f9.2.1, f8.2.1]; exact sp7
  have st9 : s9.status = .Running := by rw [f9.2.2.1, f8.2.2.1]; exact st7
  have pc9 : s9.pc = base + BitVec.ofNat 64 4740 := by rw [f9.2.2.2, pc8, pc_step]
  -- COPY32 left into buf + 24
  have x1_9 : s9.readReg64 (.gpr 1#5) = s.readReg64 (x 1) := by
    rw [keep89 _ (by decide) (by decide)]; exact regs7 1#5 (by decide)
  have leftR : ∀ k, k < 32 → s9.mem.canRead (s9.readReg64 (.gpr 1#5) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk; rw [x1_9, mem9, show s7.mem = _ from mem7]; exact enter_canRead _ _ _ _ _ (e.leftRead k hk)
  have bufW : ∀ k, k < 32 → s9.mem.canWrite (s9.readReg64 (.gpr 10#5) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [show s9.readReg64 (.gpr 10#5) = buf + 24#64 from x10_9, mem9, show s7.mem = _ from mem7, enter_canWrite]
    exact e.bufWrite k (by omega)
  have ap1 : Apart (s9.readReg64 (.gpr 10#5)) 32 (s9.readReg64 (.gpr 1#5)) 32 := by
    rw [show s9.readReg64 (.gpr 10#5) = buf + 24#64 from x10_9, x1_9]; exact apart_mono e.leftData (by omega) le_rfl
  obtain ⟨run13, mem13, sp13, st13, pc13, regs13⟩ :=
    copy32_run copy_left (by rw [mem9]; exact l7) st9 pc9 leftR bufW ap1
  let s13 := copyState s9 1#5 10#5
  -- add x11, x10, #32
  have pc13' : s13.pc = base + BitVec.ofNat 64 4756 := by
    show (copyState s9 1#5 10#5).pc = _
    rw [pc13, pc9]; simp only [pc_step]
  let s14 := (s13.writeReg64 (x 11) (s13.readReg64 (x 10) + (32#12 : BitVec 12).zeroExtend 64)).advancePC
  have f14 : s14.mem = s13.mem ∧ s14.sp = s13.sp ∧ s14.status = s13.status ∧ s14.pc = s13.pc + 4#64 :=
    simple_facts s13 11#5 _
  have l13 : Linked base sha s13.mem := by
    show Linked base sha (copyState s9 1#5 10#5).mem
    rw [mem13]; apply copyMem_linked _ _ _ (by rw [mem9]; exact l7)
    intro k hk; exact bufW k hk
  have run14 : Run (program base sha) 1 s13 s14 := by
    refine run_cons l13 st13 pc13' (by decide) (by decide) (plain 4756 (by simp)) code14 ?_
    rw [exec_add_imm]; exact .refl _
  have x11_14 : s14.readReg64 (x 11) = buf + 24#64 + 32#64 := by
    show ((s13.writeReg64 (x 11) _).advancePC).readReg64 (x 11) = _
    rw [advance_read, x, read_write_eq _ _ _ (by decide)]
    show (copyState s9 1#5 10#5).readReg64 (.gpr _) + _ = _
    rw [regs13 _ (by decide) (by decide), x10_9]; rfl
  have keep14 : ∀ j : BitVec 5, j ≠ 11#5 → s14.readReg64 (.gpr j) = s13.readReg64 (.gpr j) := by
    intro j h
    show ((s13.writeReg64 (x 11) _).advancePC).readReg64 (.gpr j) = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) h]
  have mem14 : s14.mem = copyMem s7.mem (s.readReg64 (x 1)) (buf + 24#64) := by
    rw [f14.1]; show (copyState s9 1#5 10#5).mem = _
    rw [mem13, mem9, x1_9, show s9.readReg64 (.gpr 10#5) = buf + 24#64 from x10_9]
  have sp14 : s14.sp = fpOf s := by rw [f14.2.1]; show (copyState s9 1#5 10#5).sp = _; rw [sp13, sp9]
  have st14 : s14.status = .Running := by rw [f14.2.2.1]; exact st13
  have pc14 : s14.pc = base + BitVec.ofNat 64 4760 := by rw [f14.2.2.2, pc13', pc_step]
  -- COPY32 right into buf + 56
  have x2_14 : s14.readReg64 (.gpr 2#5) = s.readReg64 (x 2) := by
    rw [keep14 _ (by decide)]; show (copyState s9 1#5 10#5).readReg64 _ = _
    rw [regs13 _ (by decide) (by decide), keep89 _ (by decide) (by decide)]; exact regs7 2#5 (by decide)
  have rightR : ∀ k, k < 32 → s14.mem.canRead (s14.readReg64 (.gpr 2#5) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk; rw [x2_14, mem14, show s7.mem = _ from mem7]
    exact copyMem_canRead _ _ _ _ _ (enter_canRead _ _ _ _ _ (e.rightRead k hk))
  have bufW2 : ∀ k, k < 32 → s14.mem.canWrite (s14.readReg64 (.gpr 11#5) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [show s14.readReg64 (.gpr 11#5) = buf + 24#64 + 32#64 from x11_14, mem14, show s7.mem = _ from mem7,
      copyMem_canWrite, enter_canWrite, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_lit]
    exact e.bufWrite (32 + k) (by omega)
  have ap2 : Apart (s14.readReg64 (.gpr 11#5)) 32 (s14.readReg64 (.gpr 2#5)) 32 := by
    rw [show s14.readReg64 (.gpr 11#5) = buf + 24#64 + 32#64 from x11_14, x2_14]
    intro p ⟨h1, h2⟩
    apply e.rightData p
    refine ⟨?_, h2⟩
    unfold Within at *
    have : p - (buf + 24#64) = 32#64 + (p - (buf + 24#64 + 32#64)) := by bv_omega
    rw [this, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have l14 : Linked base sha s14.mem := by rw [f14.1]; exact l13
  obtain ⟨run18, mem18, sp18, st18, pc18, regs18⟩ := copy32_run copy_right l14 st14 pc14 rightR bufW2 ap2
  let s18 := copyState s14 2#5 11#5
  have pc18' : s18.pc = base + BitVec.ofNat 64 4776 := by
    show (copyState s14 2#5 11#5).pc = _
    rw [pc18, pc14]; simp only [pc_step]
  have l18 : Linked base sha s18.mem := by
    show Linked base sha (copyState s14 2#5 11#5).mem
    rw [mem18]; exact copyMem_linked _ _ _ l14 bufW2
  -- mov x0, x9 ; mov x1, x3
  let s19 := (s18.writeReg64 (x 0) (s18.readReg64 (x 9))).advancePC
  have f19 : s19.mem = s18.mem ∧ s19.sp = s18.sp ∧ s19.status = s18.status ∧ s19.pc = s18.pc + 4#64 :=
    simple_facts s18 0#5 _
  have run19 : Run (program base sha) 1 s18 s19 := by
    refine run_cons l18 st18 pc18' (by decide) (by decide) (plain 4776 (by simp)) code19 ?_
    rw [exec_mov_reg]; exact .refl _
  let s20 := (s19.writeReg64 (x 1) (s19.readReg64 (x 3))).advancePC
  have f20 : s20.mem = s19.mem ∧ s20.sp = s19.sp ∧ s20.status = s19.status ∧ s20.pc = s19.pc + 4#64 :=
    simple_facts s19 1#5 _
  have pc19 : s19.pc = base + BitVec.ofNat 64 4780 := by rw [f19.2.2.2, pc18', pc_step]
  have run20 : Run (program base sha) 1 s19 s20 := by
    refine run_cons (by rw [f19.1]; exact l18) (by rw [f19.2.2.1]; exact st18) pc19 (by decide) (by decide)
      (plain 4780 (by simp)) code20 ?_
    rw [exec_mov_reg]; exact .refl _
  have pc20 : s20.pc = base + BitVec.ofNat 64 4784 := by rw [f20.2.2.2, pc19, pc_step]
  -- bl crypto_sha256
  have reach := e.linked.reach ⟨4784, "crypto_sha256"⟩ (by decide)
  let s21 := (program base sha).evalInst (.bl (sha - s20.pc)) s20
  have run21 : Run (program base sha) 1 s20 s21 :=
    .single (step_call (o := 4784) (by rw [f20.1, f19.1]; exact l18) (by rw [f20.2.2.1, f19.2.2.1]; exact st18)
      pc20 (by decide) (by decide) call_site reach)
  -- registers back to s
  have back18 : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 17#5 → j ≠ 11#5 → j ≠ 9#5 → j ≠ 10#5 →
      s18.readReg64 (.gpr j) = s7.readReg64 (.gpr j) := by
    intro j h16 h17 h11 h9 h10
    show (copyState s14 2#5 11#5).readReg64 _ = _
    rw [regs18 _ h16 h17, keep14 _ h11]
    show (copyState s9 1#5 10#5).readReg64 _ = _
    rw [regs13 _ h16 h17, keep89 _ h9 h10]
  have x9_18 : s18.readReg64 (x 9) = buf := by
    show (copyState s14 2#5 11#5).readReg64 (.gpr 9#5) = _
    rw [regs18 _ (by decide) (by decide), keep14 _ (by decide)]
    show (copyState s9 1#5 10#5).readReg64 _ = _
    rw [regs13 _ (by decide) (by decide)]
    show ((s8.writeReg64 (x 10) _).advancePC).readReg64 _ = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) (by decide)]; exact x9_8
  have regs21 : ∀ j : BitVec 5, j ≠ 30#5 → s21.readReg64 (.gpr j) = s20.readReg64 (.gpr j) := by
    intro j h
    show ((program base sha).evalInst _ s20).readReg64 _ = _
    rw [exec_bl, setPC_read, show Reg.lr = .gpr 30#5 from rfl, read_write_ne _ _ _ _ (by decide) h]
  have regs20 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → s20.readReg64 (.gpr j) = s18.readReg64 (.gpr j) := by
    intro j h0 h1
    show ((s19.writeReg64 (x 1) _).advancePC).readReg64 _ = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) h1]
    show ((s18.writeReg64 (x 0) _).advancePC).readReg64 _ = _
    rw [advance_read, x, read_write_ne _ _ _ _ (by decide) h0]
  -- the traced segments
  have seg7 := enter_seg (ret := ret) enter_code ready
  have seg8 : Seg base sha ret s7 s8
      [⟨base + BitVec.ofNat 64 4732, fpOf s, [⟨false, s.readReg64 (x 0) + 32#64, 8⟩], none⟩] := by
    have h := seg_plain (ret := ret) (u := s8) (evs := []) l7 st7 pc7' (by decide) (by decide)
      (plain 4732 (by simp)) code8 rfl (by rw [exec_ldr_off _ _ _ _ _ rfl ctx8]; exact Seg.nil _)
    have ev : mkEvent sha (.ldr .W64 .X64 false (x 9) (.Offset (x 0) 32#64)) s7 =
        ⟨base + BitVec.ofNat 64 4732, fpOf s, [⟨false, s.readReg64 (x 0) + 32#64, 8⟩], none⟩ := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, MemWidth.bytes, pc7', x0_7]
      rw [sp7]
    rw [ev] at h
    exact h
  have seg9 : Seg base sha ret s8 s9 [plainEvent (base + BitVec.ofNat 64 4736) (fpOf s)] := by
    have h := seg_plain (ret := ret) (u := s9) (evs := []) (by rw [f8.1]; exact l7) (by rw [f8.2.2.1]; exact st7)
      pc8 (by decide) (by decide) (plain 4736 (by simp)) code9 rfl (by rw [exec_add_imm]; exact Seg.nil _)
    have ev : mkEvent sha (.addSubImm .W64 .ADD (x 10) (x 9) 24#12 false) s8 =
        plainEvent (base + BitVec.ofNat 64 4736) (fpOf s) := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent, pc8, f8.2.1]
      rw [sp7]
    rw [ev] at h
    exact h
  have seg13 := copy32_seg (ret := ret) copy_left (by rw [mem9]; exact l7) st9 pc9 leftR bufW ap1
  have seg14 : Seg base sha ret s13 s14 [plainEvent (base + BitVec.ofNat 64 4756) (fpOf s)] := by
    have h := seg_plain (ret := ret) (u := s14) (evs := []) l13 st13 pc13' (by decide) (by decide)
      (plain 4756 (by simp)) code14 rfl (by rw [exec_add_imm]; exact Seg.nil _)
    have ev : mkEvent sha (.addSubImm .W64 .ADD (x 11) (x 10) 32#12 false) s13 =
        plainEvent (base + BitVec.ofNat 64 4756) (fpOf s) := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent, pc13']
      rfl
    rw [ev] at h
    exact h
  have seg18 := copy32_seg (ret := ret) copy_right l14 st14 pc14 rightR bufW2 ap2
  have sp18' : s18.sp = fpOf s := by show (copyState s14 2#5 11#5).sp = _; rw [sp18, sp14]
  have seg19 : Seg base sha ret s18 s19 [plainEvent (base + BitVec.ofNat 64 4776) (fpOf s)] := by
    have h := seg_plain (ret := ret) (u := s19) (evs := []) l18 st18 pc18' (by decide) (by decide)
      (plain 4776 (by simp)) code19 rfl (by rw [exec_mov_reg]; exact Seg.nil _)
    have ev : mkEvent sha (.logicalShift .W64 .ORR (x 0) .xzr (x 9) .LSL 0) s18 =
        plainEvent (base + BitVec.ofNat 64 4776) (fpOf s) := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent, pc18', sp18']
    rw [ev] at h
    exact h
  have seg20 : Seg base sha ret s19 s20 [plainEvent (base + BitVec.ofNat 64 4780) (fpOf s)] := by
    have h := seg_plain (ret := ret) (u := s20) (evs := []) (by rw [f19.1]; exact l18)
      (by rw [f19.2.2.1]; exact st18) pc19 (by decide) (by decide)
      (plain 4780 (by simp)) code20 rfl (by rw [exec_mov_reg]; exact Seg.nil _)
    have ev : mkEvent sha (.logicalShift .W64 .ORR (x 1) .xzr (x 3) .LSL 0) s19 =
        plainEvent (base + BitVec.ofNat 64 4780) (fpOf s) := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent, pc19, f19.2.1, sp18']
    rw [ev] at h
    exact h
  have at21 : AtCall base sha s buf s21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ((program base sha).evalInst _ s20).pc = _
      rw [exec_bl, setPC_pc]; bv_omega
    · show ((program base sha).evalInst _ s20).sp = _
      rw [exec_bl, setPC_sp, show Reg.lr = .gpr 30#5 from rfl, sp_writeReg64_gpr, f20.2.1, f19.2.1]
      show (copyState s14 2#5 11#5).sp = _
      rw [sp18, sp14]
    · show ((program base sha).evalInst _ s20).status = _
      rw [exec_bl, setPC_status, status_writeReg64, f20.2.2.1, f19.2.2.1]; exact st18
    · show ((program base sha).evalInst _ s20).mem = _
      rw [exec_bl, setPC_mem, mem_writeReg64, f20.1, f19.1]
      show (copyState s14 2#5 11#5).mem = _
      rw [mem18, mem14, x2_14, show s14.readReg64 (.gpr 11#5) = buf + 24#64 + 32#64 from x11_14,
        show s7.mem = _ from mem7]
      rfl
    · rw [x, regs21 _ (by decide)]
      show ((s19.writeReg64 (x 1) _).advancePC).readReg64 _ = _
      rw [advance_read, x, read_write_ne _ _ _ _ (by decide) (by decide)]
      show ((s18.writeReg64 (x 0) _).advancePC).readReg64 _ = _
      rw [advance_read, x, read_write_eq _ _ _ (by decide)]; exact x9_18
    · rw [x, regs21 _ (by decide)]
      show ((s19.writeReg64 (x 1) _).advancePC).readReg64 _ = _
      rw [advance_read, x, read_write_eq _ _ _ (by decide)]
      show ((s18.writeReg64 (.gpr 0#5) _).advancePC).readReg64 (.gpr 3#5) = _
      rw [advance_read, read_write_ne _ _ _ _ (by decide) (by decide), back18 _ (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      exact regs7 3#5 (by decide)
    · rw [x, regs21 _ (by decide), regs20 _ (by decide) (by decide),
        back18 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact x29_7
    · show ((program base sha).evalInst _ s20).readReg64 _ = _
      rw [exec_bl, setPC_read, x, show Reg.lr = .gpr 30#5 from rfl, read_write_eq _ _ _ (by decide), pc20,
        pc_step]
    · intro k h1 h2
      have hk : BitVec.ofNat 5 k ≠ 30#5 ∧ BitVec.ofNat 5 k ≠ 0#5 ∧ BitVec.ofNat 5 k ≠ 1#5 ∧
          BitVec.ofNat 5 k ≠ 16#5 ∧ BitVec.ofNat 5 k ≠ 17#5 ∧ BitVec.ofNat 5 k ≠ 11#5 ∧
          BitVec.ofNat 5 k ≠ 9#5 ∧ BitVec.ofNat 5 k ≠ 10#5 ∧ BitVec.ofNat 5 k ≠ 29#5 := by
        interval_cases k <;> decide
      rw [x, regs21 _ hk.1, regs20 _ hk.2.1 hk.2.2.1,
        back18 _ hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.1]
      exact regs7 _ hk.2.2.2.2.2.2.2.2
    · show Linked base sha ((program base sha).evalInst _ s20).mem
      rw [exec_bl, setPC_mem, mem_writeReg64, f20.1, f19.1]; exact l18
  have x18 : s21.readReg64 (x 18) = s.readReg64 (x 18) := by
    rw [x, regs21 _ (by decide), regs20 _ (by decide) (by decide),
      back18 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact regs7 _ (by decide)
  have st20 : s20.status = .Running := by rw [f20.2.2.1, f19.2.2.1]; exact st18
  have fetched20 : (program base sha).fetchMem s20.mem s20.pc = some (.bl (sha - s20.pc)) := by
    rw [pc20]
    exact loaded_fetch_of_fetch (by rw [f20.1, f19.1]; exact l18.library)
      (fetch_call base sha 4784 (by decide) (by decide) call_site reach)
  have mem20 : s20.mem = s21.mem := by
    show _ = ((program base sha).evalInst _ s20).mem
    rw [exec_bl, setPC_mem, mem_writeReg64]
  have x0_20 : s20.readReg64 (x 0) = buf := by rw [x, ← regs21 _ (by decide)]; exact at21.x0
  have x1_20 : s20.readReg64 (x 1) = s.readReg64 (x 3) := by rw [x, ← regs21 _ (by decide)]; exact at21.x1
  have sp20 : s20.sp = fpOf s := by rw [f20.2.1, f19.2.1, sp18']
  have hsha : s20.pc + (sha - s20.pc) = sha := by bv_omega
  have off20 : s20.mem.read64 (buf + 8#64) = 24#64 := by
    rw [mem20, at21.mem]
    have h := header_read e 8 (by omega)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, h]
    exact e.offset
  have cnt20 : s20.mem.read64 (buf + 16#64) = 64#64 := by
    rw [mem20, at21.mem]
    have h := header_read e 16 (by omega)
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, h]
    exact e.count
  have seg21 : ∀ u evs, RetSeg base sha s21 u evs → Seg base sha ret s20 u
      (⟨base + BitVec.ofNat 64 4784, fpOf s - 416#64, callFootprint sha buf (s.readReg64 (x 3)) (fpOf s),
        some sha⟩ :: evs) := by
    intro u evs callee
    have h := Seg.call (ret := ret) st20 fetched20 rfl callee
    have ev : mkEvent sha (.bl (sha - s20.pc)) s20 =
        ⟨base + BitVec.ofNat 64 4784, fpOf s - 416#64, callFootprint sha buf (s.readReg64 (x 3)) (fpOf s),
          some sha⟩ := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, hsha, if_true, shaFootprint, inputPayload,
        entryStack, callFootprint]
      have x0' : s20.readReg64 .x0 = buf := x0_20
      have x1' : s20.readReg64 .x1 = s.readReg64 (x 3) := x1_20
      rw [x0', x1', off20, cnt20, sp20, pc20]
      rfl
    rw [ev] at h
    exact h
  refine ⟨s21, ?_, at21, x18⟩
  intro u evs callee
  have h := ((((((((seg7.trans seg8).trans seg9).trans seg13).trans seg14).trans seg18).trans seg19).trans
    seg20).trans (seg21 u evs callee))
  rw [sp9, x1_9, show s9.readReg64 (.gpr 10#5) = buf + 24#64 from x10_9, sp14, x2_14,
    show s14.readReg64 (.gpr 11#5) = buf + 24#64 + 32#64 from x11_14] at h
  simpa only [bodyTrace, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] using h

theorem hash_pair_walk {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf) :
    ∃ t shaEvs, Walk base sha (s.readReg64 (x 30)) s t
        (bodyTrace base sha s.sp (s.readReg64 (x 0)) (s.readReg64 (x 1)) (s.readReg64 (x 2))
          (s.readReg64 (x 3)) buf ++ shaEvs ++ tailTrace base s.sp) ∧
      shaEvs.length = 6264 ∧ (∀ ev ∈ shaEvs, (ev.pc - sha).toNat < 896) ∧
      t.sp = s.sp ∧ (∀ k, 19 ≤ k → k ≤ 30 → t.readReg64 (x k) = s.readReg64 (x k)) ∧
      t.readReg64 (x 18) = s.readReg64 (x 18) ∧ t.readReg64 (x 0) = 0#64 ∧
      memoryBytes32 t.mem (s.readReg64 (x 3)) =
        (Crypto.Reference.sha256 (pairMessage s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2)))).2.map UInt8.toBitVec ∧
      (∀ p, ¬Within (fpOf s) 96 p → 416 ≤ (p - (fpOf s - 416#64)).toNat → ¬Within (s.readReg64 (x 3)) 32 p →
        ¬Within (buf + 24#64) 64 p → t.mem.read8 p = s.mem.read8 p) := by
  obtain ⟨t21, seg21, at21, x18_21⟩ := body_seg (ret := s.readReg64 (x 30)) e
  have fpA : (fpOf s).toNat % 16 = 0 := aligned_sub _ _ e.spAligned (by decide) (by have := e.spRoom; omega)
  have x1r : t21.readReg64 .x1 = s.readReg64 (x 3) := at21.x1
  have stk : entryStack t21 = fpOf s - 416#64 := by rw [entryStack, at21.sp]
  have msgSize := msg_size s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))
  have entry := call_entry e at21
  obtain ⟨t22, shaEvs, seg22, len22, in22, ret⟩ :=
    sha_seg entry at21.linked
  rw [msgSize, shaSteps_64] at len22
  obtain ⟨_, _, _, _, _, code22⟩ := body_code
  have pc22 : t22.pc = base + BitVec.ofNat 64 4788 := by rw [ret.pc]; exact at21.x30
  let t23 := (t22.writeReg64 (x 0) ((0#16 : BitVec 16).zeroExtend 64)).advancePC
  have f23 : t23.mem = t22.mem ∧ t23.sp = t22.sp ∧ t23.status = t22.status ∧ t23.pc = t22.pc + 4#64 :=
    simple_facts t22 0#5 _
  have sp22 : t22.sp = fpOf s := by rw [ret.sp, at21.sp]
  have seg23 : Seg base sha (s.readReg64 (x 30)) t22 t23 [plainEvent (base + BitVec.ofNat 64 4788) (fpOf s)] := by
    have h := seg_plain (ret := s.readReg64 (x 30)) (u := t23) (evs := []) ret.linked ret.running pc22
      (by decide) (by decide) (body_plain 4788 (by simp)) code22 rfl (by rw [exec_movz]; exact Seg.nil _)
    have ev : mkEvent sha (.moveWide .W64 .MOVZ (x 0) 0#16 0) t22 =
        plainEvent (base + BitVec.ofNat 64 4788) (fpOf s) := by
      simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, plainEvent, pc22, sp22]
    rw [ev] at h
    exact h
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
  have sp23 : t23.sp = fpOf s := by rw [f23.2.1, sp22]
  have lready : LeaveReady base sha 4792 t23 :=
    ⟨by rw [f23.1]; exact ret.linked, by rw [f23.2.2.1]; exact ret.running,
      by rw [f23.2.2.2, pc22, pc_step], by rw [sp23]; exact fpA, frameRead23⟩
  have walkL := leave_walk (ret := s.readReg64 (x 30)) leave_code lready (by rw [sp23]; exact slots23.2.1)
  obtain ⟨_, memL, _⟩ := leave_run leave_code lready
  obtain ⟨spF, pcF, regsF⟩ := frame_restores s t23 96 sp23 slots23
  obtain ⟨_, _, _, lowF⟩ := leave_regs t23 96
  have walk := (seg21 _ _ seg22).walk (seg23.walk walkL)
  rw [sp23] at walk
  refine ⟨leaveState t23 96, shaEvs, ?_, len22, in22, spF, regsF, ?_, ?_, ?_, ?_⟩
  · simpa only [tailTrace, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append]
      using walk
  · rw [x, lowF 18#5 (by decide)]
    show ((t22.writeReg64 (.gpr 0#5) _).advancePC).readReg64 (.gpr 18#5) = _
    rw [advance_read, read_write_ne _ _ _ _ (by decide) (by decide), ret.saved 18#5 (by decide)]
    exact x18_21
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
