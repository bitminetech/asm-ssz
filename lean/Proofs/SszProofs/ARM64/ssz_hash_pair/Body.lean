import SszProofs.ARM64.ssz_hash_pair.Code
import Proofs.ARM64.ImportedVerifiedCall

/-!
`ssz_hash_pair` from its entry to the first instruction of `crypto_sha256`:
ENTER, the load of `ctx.sha`, the two COPY32 blocks, the argument moves and
the relocated BL. Twenty-one steps of the imported model.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The frame record address: SP at entry less 96. -/
abbrev fpOf (s : State) : BitVec 64 := s.sp + (0 - BitVec.ofNat 64 96)

/-- The 64 bytes `left || right` of memory `m`, as the 88-byte `sha` ByteList
that `crypto_sha256` hashes. -/
def pairMessage (m : Arm64.Memory) (left right : BitVec 64) : Crypto.Reference.ByteList :=
  ⟨88, 24, ⟨Array.ofFn fun i : Fin 64 =>
    UInt8.ofBitVec (if i.val < 32 then m.read8 (left + BitVec.ofNat 64 i.val)
      else m.read8 (right + BitVec.ofNat 64 (i.val - 32)))⟩⟩

/-- Caller must, at the machine level. `x0` to `x3` are `ctx`, `left`, `right`
and `out`; `buf` is the `sha` ByteList that `ctx.sha` names. -/
structure Entry (base sha : BitVec 64) (s : State) (buf : BitVec 64) : Prop where
  linked : Linked base sha s.mem
  running : s.status = .Running
  pc : s.pc = base + BitVec.ofNat 64 4704
  spAligned : s.sp.toNat % 16 = 0
  spRoom : 512 ≤ s.sp.toNat
  frameWrite : ∀ k, k < 96 → s.mem.canWrite (fpOf s + BitVec.ofNat 64 k) 1 = true
  frameRead : ∀ k, k < 96 → s.mem.canRead (fpOf s + BitVec.ofNat 64 k) 1 = true
  ctxRead : s.mem.canRead (s.readReg64 (x 0) + 32#64) 8 = true
  ctxSha : s.mem.read64 (s.readReg64 (x 0) + 32#64) = buf
  leftRead : ∀ k, k < 32 → s.mem.canRead (s.readReg64 (x 1) + BitVec.ofNat 64 k) 1 = true
  rightRead : ∀ k, k < 32 → s.mem.canRead (s.readReg64 (x 2) + BitVec.ofNat 64 k) 1 = true
  bufWrite : ∀ k, k < 64 → s.mem.canWrite (buf + 24#64 + BitVec.ofNat 64 k) 1 = true
  size : s.mem.read64 buf = 88#64
  offset : s.mem.read64 (buf + 8#64) = 24#64
  count : s.mem.read64 (buf + 16#64) = 64#64
  ctxFrame : Apart (fpOf s) 96 (s.readReg64 (x 0) + 32#64) 8
  leftFrame : Apart (fpOf s) 96 (s.readReg64 (x 1)) 32
  rightFrame : Apart (fpOf s) 96 (s.readReg64 (x 2)) 32
  bufFrame : Apart (fpOf s) 96 buf 88
  outFrame : Apart (fpOf s) 96 (s.readReg64 (x 3)) 32
  leftData : Apart (buf + 24#64) 64 (s.readReg64 (x 1)) 32
  rightData : Apart (buf + 24#64) 64 (s.readReg64 (x 2)) 32
  bufAligned : buf.toNat % 8 = 0
  outAligned : (s.readReg64 (x 3)).toNat % 8 = 0
  inputValid : (⟨buf, 88⟩ : Region).Valid
  outputValid : (⟨s.readReg64 (x 3), 32⟩ : Region).Valid
  stackValid : (⟨fpOf s - 416#64, 416⟩ : Region).Valid
  imageValid : (⟨sha, 896⟩ : Region).Valid
  outputInput : Region.Disjoint ⟨s.readReg64 (x 3), 32⟩ ⟨buf, 88⟩
  outputStack : Region.Disjoint ⟨s.readReg64 (x 3), 32⟩ ⟨fpOf s - 416#64, 416⟩
  outputImage : Region.Disjoint ⟨s.readReg64 (x 3), 32⟩ ⟨sha, 896⟩
  stackInput : Region.Disjoint ⟨fpOf s - 416#64, 416⟩ ⟨buf, 88⟩
  stackImage : Region.Disjoint ⟨fpOf s - 416#64, 416⟩ ⟨sha, 896⟩
  inputRead : ∀ p, (⟨buf, 88⟩ : Region).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (⟨fpOf s - 416#64, 416⟩ : Region).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (⟨fpOf s - 416#64, 416⟩ : Region).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (⟨s.readReg64 (x 3), 32⟩ : Region).Contains p → s.mem.canWrite p 1 = true

theorem apart_mono {a b : BitVec 64} {m n m' n' : Nat} (h : Apart a m b n) (hm : m' ≤ m) (hn : n' ≤ n) :
    Apart a m' b n' := fun p ⟨h1, h2⟩ => h p ⟨by unfold Within at *; omega, by unfold Within at *; omega⟩

theorem apart_comm {a b : BitVec 64} {m n : Nat} (h : Apart a m b n) : Apart b n a m :=
  fun p ⟨h1, h2⟩ => h p ⟨h2, h1⟩

theorem not_within_of_apart {a b p : BitVec 64} {m n : Nat} (h : Apart a m b n) (hp : Within b n p) :
    ¬Within a m p := fun hw => h p ⟨hw, hp⟩

theorem within_add (b : BitVec 64) (c k n : Nat) (h : c + k < n) (hn : n < 2 ^ 63) :
    Within b n (b + BitVec.ofNat 64 c + BitVec.ofNat 64 k) := by
  rw [add_lit]; exact within_offset b (c + k) n h (by omega)

/-- Bytes of the frame record and of the 64 input bytes after ENTER and both copies. -/
def bodyMem (s : State) (buf : BitVec 64) : Arm64.Memory :=
  copyMem (copyMem (enterMem s.mem (fpOf s) (fun n => s.readReg64 (x n))) (s.readReg64 (x 1)) (buf + 24#64))
    (s.readReg64 (x 2)) (buf + 24#64 + 32#64)

theorem read64_outside_frame (s : State) (a : BitVec 64) (apart : Apart (fpOf s) 96 a 8) :
    (enterMem s.mem (fpOf s) (fun n => s.readReg64 (x n))).read64 a = s.mem.read64 a := by
  apply read64_congr
  intro k hk
  exact enter_outside _ _ _ _ (not_within_of_apart apart (within_offset a k 8 hk (by omega)))

/-- One register write and a PC advance keeps memory, SP and status. -/
theorem simple_facts (t : State) (r : BitVec 5) (v : BitVec 64) :
    ((t.writeReg64 (.gpr r) v).advancePC).mem = t.mem ∧ ((t.writeReg64 (.gpr r) v).advancePC).sp = t.sp ∧
    ((t.writeReg64 (.gpr r) v).advancePC).status = t.status ∧
    ((t.writeReg64 (.gpr r) v).advancePC).pc = t.pc + 4#64 := by
  simp only [advance_mem, mem_writeReg64, advance_sp, sp_writeReg64_gpr, advance_status, status_writeReg64,
    advance_pc, pc_writeReg64, and_self]

theorem pc_step (base : BitVec 64) (o : Nat) : base + BitVec.ofNat 64 o + 4#64 = base + BitVec.ofNat 64 (o + 4) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]

/-- The state at the first instruction of `crypto_sha256`. -/
structure AtCall (base sha : BitVec 64) (s : State) (buf : BitVec 64) (t : State) : Prop where
  pc : t.pc = sha
  sp : t.sp = fpOf s
  running : t.status = .Running
  mem : t.mem = bodyMem s buf
  x0 : t.readReg64 (x 0) = buf
  x1 : t.readReg64 (x 1) = s.readReg64 (x 3)
  x29 : t.readReg64 (x 29) = fpOf s
  x30 : t.readReg64 (x 30) = base + BitVec.ofNat 64 4788
  saved : ∀ k, 19 ≤ k → k ≤ 28 → t.readReg64 (x k) = s.readReg64 (x k)
  linked : Linked base sha t.mem

theorem body_run {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf) :
    ∃ t, Run (program base sha) 21 s t ∧ AtCall base sha s buf t := by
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
  refine ⟨s21, ?_, ?_⟩
  · have r := ((((((((run7.trans run8).trans run9).trans run13).trans run14).trans run18).trans run19).trans
      run20).trans run21)
    exact r
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Ssz.ARM64.ssz_hash_pair
