import SszProofs.ARM64.Copy32
import SszProofs.ARM64.Trace

/-!
Traced ENTER, COPY32 and LEAVE: the same steps as `enter_run`, `copy32_run`
and `leave_run`, as call segments with their events in closed form. Each
event is `mkEvent` of the decoded instruction and the state before it.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- An event of one LDP or STP of two X registers at `a`. -/
def pairEvent (pc low : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨pc, low, [⟨write, a, 8⟩, ⟨write, a + 8#64, 8⟩], none⟩

/-- An event without memory access or call. -/
def plainEvent (pc low : BitVec 64) : Event := ⟨pc, low, [], none⟩

/-- The events of ENTER at text offset `o` from SP `sp`. -/
def enterTrace (base : BitVec 64) (o : Nat) (sp : BitVec 64) (size : Nat) : List Event :=
  let fp := sp + (0 - BitVec.ofNat 64 size)
  [pairEvent (base + BitVec.ofNat 64 o) sp true fp,
   plainEvent (base + BitVec.ofNat 64 (o + 4 * 1)) fp,
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 2)) fp true (fp + 16#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 3)) fp true (fp + 32#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 4)) fp true (fp + 48#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 5)) fp true (fp + 64#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 6)) fp true (fp + 80#64)]

/-- The events of COPY32 at text offset `o`. -/
def copyTrace (base : BitVec 64) (o : Nat) (sp src dst : BitVec 64) : List Event :=
  [pairEvent (base + BitVec.ofNat 64 o) sp false src,
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 1)) sp true dst,
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 2)) sp false (src + 16#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 3)) sp true (dst + 16#64)]

/-- The events of LEAVE and RET at text offset `o` from SP `sp`. -/
def leaveTrace (base : BitVec 64) (o : Nat) (sp : BitVec 64) (size : Nat) : List Event :=
  [pairEvent (base + BitVec.ofNat 64 o) sp false (sp + 80#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 1)) sp false (sp + 64#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 2)) sp false (sp + 48#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 3)) sp false (sp + 32#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 4)) sp false (sp + 16#64),
   pairEvent (base + BitVec.ofNat 64 (o + 4 * 5)) sp false sp,
   plainEvent (base + BitVec.ofNat 64 (o + 4 * 6)) (sp + BitVec.ofNat 64 size)]

theorem enter_seg {base sha ret : BitVec 64} {o size : Nat} {s : State}
    (code : EnterCode o size) (ready : EnterReady base sha o size s) :
    Seg base sha ret s (enterState s size) (enterTrace base o s.sp size) := by
  generalize hfp : s.sp + (0 - BitVec.ofNat 64 size) = fp
  have w : ∀ c, c + 8 ≤ 96 → s.mem.canWrite (fp + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range s.mem fp 96 c 8 hc (by rw [← hfp]; exact ready.writable)
  have w0 : s.mem.canWrite fp 8 = true := by simpa using w 0 (by omega)
  have fpAligned : fp.toNat % 16 = 0 := by
    rw [← hfp]; exact aligned_sub _ _ ready.spAligned ready.sizeAligned ready.room
  have al : s.spAligned = true := spAligned_of_toNat s ready.spAligned
  have ts : textBytes = 10480 := rfl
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
  have chain : Seg base sha ret s (enterState s size)
      [mkEvent sha (.stp .W64 (x 29) (x 30) (.PreIndex .sp (0 - BitVec.ofNat 64 size))) s,
       mkEvent sha (.addSubImm .W64 .ADD (x 29) .sp 0#12 false) s1,
       mkEvent sha (.stp .W64 (x 19) (x 20) (.Offset .sp 16#64)) s2,
       mkEvent sha (.stp .W64 (x 21) (x 22) (.Offset .sp 32#64)) s3,
       mkEvent sha (.stp .W64 (x 23) (x 24) (.Offset .sp 48#64)) s4,
       mkEvent sha (.stp .W64 (x 25) (x 26) (.Offset .sp 64#64)) s5,
       mkEvent sha (.stp .W64 (x 27) (x 28) (.Offset .sp 80#64)) s6] := by
    refine seg_plain ready.linked ready.running pc0 (by omega) (by omega) (by simpa using dec 0 (by omega))
      code.i0 rfl ?_
    rw [e1]
    refine seg_plain l1 st1 pc1 (by omega) (by omega) (dec 1 (by omega)) code.i1 rfl ?_
    rw [exec_add_imm]
    refine seg_plain l2 st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 rfl ?_
    have c3 := cwOff s2 cw2 sp2 16 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ s2) _ _
    rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s2 sp2) c3.1 c3.2]
    refine seg_plain l3 st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 rfl ?_
    have c4 := cwOff s3 cw3 sp3 32 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ s3) _ _
    rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s3 sp3) c4.1 c4.2]
    refine seg_plain l4 st4 pc4 (by omega) (by omega) (dec 4 (by omega)) code.i4 rfl ?_
    have c5 := cwOff s4 cw4 sp4 48 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ s4) _ _
    rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s4 sp4) c5.1 c5.2]
    refine seg_plain l5 st5 pc5 (by omega) (by omega) (dec 5 (by omega)) code.i5 rfl ?_
    have c6 := cwOff s5 cw5 sp5 64 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ s5) _ _
    rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s5 sp5) c6.1 c6.2]
    refine seg_plain l6 st6 pc6 (by omega) (by omega) (dec 6 (by omega)) code.i6 rfl ?_
    have c7 := cwOff s6 cw6 sp6 80 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ s6) _ _
    rw [exec_stp_off _ _ _ _ _ _ (show checkRegSPAligned _ .sp = true from alk s6 sp6) c7.1 c7.2]
    exact Seg.nil _
  have sp1' : s1.sp = fp := sp1
  have pc3' : s3.pc = base + BitVec.ofNat 64 (o + 4 * (2 + 1)) := pc3
  have pc4' : s4.pc = base + BitVec.ofNat 64 (o + 4 * (3 + 1)) := pc4
  have pc5' : s5.pc = base + BitVec.ofNat 64 (o + 4 * (4 + 1)) := pc5
  have pc6' : s6.pc = base + BitVec.ofNat 64 (o + 4 * (5 + 1)) := pc6
  have eq : [mkEvent sha (.stp .W64 (x 29) (x 30) (.PreIndex .sp (0 - BitVec.ofNat 64 size))) s,
       mkEvent sha (.addSubImm .W64 .ADD (x 29) .sp 0#12 false) s1,
       mkEvent sha (.stp .W64 (x 19) (x 20) (.Offset .sp 16#64)) s2,
       mkEvent sha (.stp .W64 (x 21) (x 22) (.Offset .sp 32#64)) s3,
       mkEvent sha (.stp .W64 (x 23) (x 24) (.Offset .sp 48#64)) s4,
       mkEvent sha (.stp .W64 (x 25) (x 26) (.Offset .sp 64#64)) s5,
       mkEvent sha (.stp .W64 (x 27) (x 28) (.Offset .sp 80#64)) s6] = enterTrace base o s.sp size := by
    simp only [enterTrace, mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, readReg64_sp,
      pairEvent, plainEvent, MemWidth.bytes, hfp, pc0, pc1, pc2, pc3', pc4', pc5', pc6', sp1', sp2, sp3, sp4,
      sp5, sp6]
  rw [eq] at chain
  exact chain

theorem copy32_seg {base sha ret : BitVec 64} {o : Nat} {rs rd : BitVec 5} {t : State}
    (code : CopyCode o rs rd) (linked : Linked base sha t.mem) (running : t.status = .Running)
    (pc : t.pc = base + BitVec.ofNat 64 o)
    (readable : ∀ k, k < 32 → t.mem.canRead (t.readReg64 (.gpr rs) + BitVec.ofNat 64 k) 1 = true)
    (writable : ∀ k, k < 32 → t.mem.canWrite (t.readReg64 (.gpr rd) + BitVec.ofNat 64 k) 1 = true)
    (apart : Apart (t.readReg64 (.gpr rd)) 32 (t.readReg64 (.gpr rs)) 32) :
    Seg base sha ret t (copyState t rs rd)
      (copyTrace base o t.sp (t.readReg64 (.gpr rs)) (t.readReg64 (.gpr rd))) := by
  generalize hsrc : t.readReg64 (.gpr rs) = src at readable apart
  generalize hdst : t.readReg64 (.gpr rd) = dst at writable apart
  have ts : textBytes = 10480 := rfl
  have inT := code.inText
  have al4 := code.aligned
  have rc : ∀ c, c + 8 ≤ 32 → t.mem.canRead (src + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canRead_range t.mem src 32 c 8 hc readable
  have wc : ∀ c, c + 8 ≤ 32 → t.mem.canWrite (dst + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range t.mem dst 32 c 8 hc writable
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have z : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  have keep : ∀ (u : State) (v w : BitVec 64) (j : BitVec 5), j ≠ 16#5 → j ≠ 17#5 →
      ((u.writeReg64 (x 16) v).writeReg64 (x 17) w).advancePC.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro u v w j h16 h17
    rw [advance_read, x, x, read_write_ne _ _ _ _ (by decide) h17, read_write_ne _ _ _ _ (by decide) h16]
  let t1 := ldpOff t (x 16) (x 17) (.gpr rs) 0#64
  let t2 := stpOff t1 (x 16) (x 17) (.gpr rd) 0#64
  let t3 := ldpOff t2 (x 16) (x 17) (.gpr rs) 16#64
  let t4 := stpOff t3 (x 16) (x 17) (.gpr rd) 16#64
  have src1 : t1.readReg64 (.gpr rs) = src := by rw [← hsrc]; exact keep t _ _ rs code.rs16 code.rs17
  have dst1 : t1.readReg64 (.gpr rd) = dst := by rw [← hdst]; exact keep t _ _ rd code.rd16 code.rd17
  have mem1 : t1.mem = t.mem := by simp only [t1, ldpOff, advance_mem, mem_writeReg64]
  have v1 : t1.readReg64 (x 16) = t.mem.read64 src ∧ t1.readReg64 (x 17) = t.mem.read64 (src + 8#64) := by
    simp only [t1, ldpOff, advance_read, x]
    rw [read_write_ne _ _ _ _ (by decide) (by decide), read_write_eq _ _ _ (by decide),
      read_write_eq _ _ _ (by decide), hsrc]
    simp
  have mem2 : t2.mem = (t.mem.write64 dst (t.mem.read64 src)).write64 (dst + 8#64) (t.mem.read64 (src + 8#64)) := by
    simp only [t2, stpOff, advance_mem, setMem_mem, dst1, mem1, v1.1, v1.2, BitVec.add_zero]
  have regs2 : ∀ r, t2.readReg64 r = t1.readReg64 r := by
    intro r; simp only [t2, stpOff, advance_read, setMem_read]
  have mem3 : t3.mem = t2.mem := by simp only [t3, ldpOff, advance_mem, mem_writeReg64]
  have v3 : t3.readReg64 (x 16) = t2.mem.read64 (src + 16#64) ∧
      t3.readReg64 (x 17) = t2.mem.read64 (src + 16#64 + 8#64) := by
    simp only [t3, ldpOff, advance_read, x]
    rw [read_write_ne _ _ _ _ (by decide) (by decide), read_write_eq _ _ _ (by decide),
      read_write_eq _ _ _ (by decide), regs2, src1]
    simp
  have src3 : t3.readReg64 (.gpr rd) = dst := by
    rw [show t3 = ldpOff t2 (x 16) (x 17) (.gpr rs) 16#64 from rfl, ldpOff, keep _ _ _ rd code.rd16 code.rd17,
      regs2, dst1]
  have mem4 : t4.mem = copyMem t.mem src dst := by
    simp only [t4, stpOff, advance_mem, setMem_mem, src3, mem3, v3.1, v3.2, mem2, copyMem]
  have st : ∀ u : State, u.status = .Running → ∀ r1 r2 b c, (ldpOff u r1 r2 b c).status = .Running ∧
      (stpOff u r1 r2 b c).status = .Running := by
    intro u h r1 r2 b c
    exact ⟨by simp only [ldpOff, advance_status, status_writeReg64, h],
      by simp only [stpOff, advance_status, setMem_status, h]⟩
  have st1 := (st t running (x 16) (x 17) (.gpr rs) 0#64).1
  have st2 := (st t1 st1 (x 16) (x 17) (.gpr rd) 0#64).2
  have st3 := (st t2 st2 (x 16) (x 17) (.gpr rs) 16#64).1
  have st4 := (st t3 st3 (x 16) (x 17) (.gpr rd) 16#64).2
  have pcl : ∀ u : State, ∀ r1 r2 b c, (ldpOff u r1 r2 b c).pc = u.pc + 4#64 ∧ (stpOff u r1 r2 b c).pc = u.pc + 4#64 := by
    intro u r1 r2 b c
    exact ⟨by simp only [ldpOff, advance_pc, pc_writeReg64], by simp only [stpOff, advance_pc, setMem_pc]⟩
  have pcs : ∀ k, base + BitVec.ofNat 64 (o + 4 * k) + 4#64 = base + BitVec.ofNat 64 (o + 4 * (k + 1)) := by
    intro k; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]; congr 2
  have pc1 : t1.pc = base + BitVec.ofNat 64 (o + 4 * 1) := by
    rw [(pcl t _ _ _ _).1, pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_lit]
  have pc2 : t2.pc = base + BitVec.ofNat 64 (o + 4 * 2) := by rw [(pcl t1 _ _ _ _).2, pc1, pcs]
  have pc3 : t3.pc = base + BitVec.ofNat 64 (o + 4 * 3) := by rw [(pcl t2 _ _ _ _).1, pc2, pcs]
  have l2 : Linked base sha t2.mem := by
    rw [mem2]
    apply linked_write64 (linked_write64 linked _ _ (by simpa using wc 0 (by omega)))
    rw [canWrite_write64, e8]; exact wc 8 (by omega)
  have l3 : Linked base sha t3.mem := by rw [mem3]; exact l2
  have dec := fun k (hk : k < 4) => code.plain k hk
  have chain : Seg base sha ret t (copyState t rs rd)
      [mkEvent sha (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 0#64)) t,
       mkEvent sha (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 0#64)) t1,
       mkEvent sha (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 16#64)) t2,
       mkEvent sha (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 16#64)) t3] := by
    refine seg_plain linked running pc (by omega) (by omega) (by simpa using dec 0 (by omega)) code.i0 rfl ?_
    rw [exec_ldp_off _ _ _ _ _ _ rfl (by rw [hsrc, z]; exact rc 0 (by omega))
      (by rw [hsrc, z, e8, add_lit]; exact rc 8 (by omega))]
    refine seg_plain (show Linked base sha t1.mem by rw [mem1]; exact linked) st1 pc1 (by omega) (by omega)
      (dec 1 (by omega)) code.i1 rfl ?_
    change Seg _ _ _ ((program base sha).evalInst _ t1) _ _
    rw [exec_stp_off _ _ _ _ _ _ rfl (by rw [dst1, mem1, z]; exact wc 0 (by omega))
      (by rw [dst1, mem1, z, e8, add_lit]; exact wc 8 (by omega))]
    refine seg_plain l2 st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 rfl ?_
    change Seg _ _ _ ((program base sha).evalInst _ t2) _ _
    rw [exec_ldp_off _ _ _ _ _ _ rfl
      (by rw [regs2, src1, mem2, e16]; exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 16 (by omega))))
      (by rw [regs2, src1, mem2, e16, e8, add_lit]
          exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 24 (by omega))))]
    refine seg_plain l3 st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 rfl ?_
    change Seg _ _ _ ((program base sha).evalInst _ t3) _ _
    rw [exec_stp_off _ _ _ _ _ _ rfl
      (by rw [src3, mem3, mem2, canWrite_write64, canWrite_write64, e16]; exact wc 16 (by omega))
      (by rw [src3, mem3, mem2, canWrite_write64, canWrite_write64, e16, e8, add_lit]; exact wc 24 (by omega))]
    exact Seg.nil _
  have src2 : t2.readReg64 (.gpr rs) = src := by rw [regs2, src1]
  have sps : t1.sp = t.sp ∧ t2.sp = t.sp ∧ t3.sp = t.sp := by
    simp only [t1, t2, t3, ldpOff, stpOff, x, advance_sp, setMem_sp, sp_writeReg64_gpr, and_self]
  have eq : [mkEvent sha (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 0#64)) t,
       mkEvent sha (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 0#64)) t1,
       mkEvent sha (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 16#64)) t2,
       mkEvent sha (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 16#64)) t3] =
      copyTrace base o t.sp src dst := by
    simp only [copyTrace, mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEvent,
      MemWidth.bytes, hsrc, pc, pc1, pc2, pc3, sps.1, sps.2.1, sps.2.2, dst1, src2, src3,
      BitVec.add_zero, Bool.false_eq_true, ite_false]
  rw [eq] at chain
  exact chain

theorem leave_walk {base sha ret : BitVec 64} {o size : Nat} {u : State}
    (code : LeaveCode o size) (ready : LeaveReady base sha o u)
    (back : u.mem.read64 (u.sp + 8#64) = ret) :
    Walk base sha ret u (leaveState u size) (leaveTrace base o u.sp size) := by
  have r : ∀ c, c + 8 ≤ 96 → u.mem.canRead (u.sp + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canRead_range u.mem u.sp 96 c 8 hc ready.readable
  have ts : textBytes = 10480 := rfl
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
  have chain : Seg base sha ret u t6
      [mkEvent sha (.ldp .W64 false (x 27) (x 28) (.Offset .sp 80#64)) u,
       mkEvent sha (.ldp .W64 false (x 25) (x 26) (.Offset .sp 64#64)) t1,
       mkEvent sha (.ldp .W64 false (x 23) (x 24) (.Offset .sp 48#64)) t2,
       mkEvent sha (.ldp .W64 false (x 21) (x 22) (.Offset .sp 32#64)) t3,
       mkEvent sha (.ldp .W64 false (x 19) (x 20) (.Offset .sp 16#64)) t4,
       mkEvent sha (.ldp .W64 false (x 29) (x 30) (.PostIndex .sp (BitVec.ofNat 64 size))) t5] := by
    refine seg_plain ready.linked ready.running pc0 (by omega) (by omega) (by simpa using dec 0 (by omega))
      code.i0 rfl ?_
    have c1 := readAt u rfl rfl 80 (by omega)
    rw [exec_ldp_off _ _ _ _ _ _ (alk u rfl) c1.1 c1.2]
    refine seg_plain (l t1 m1) st1 pc1 (by omega) (by omega) (dec 1 (by omega)) code.i1 rfl ?_
    have c2 := readAt t1 sp1 m1 64 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ t1) _ _
    rw [exec_ldp_off _ _ _ _ _ _ (alk t1 sp1) c2.1 c2.2]
    refine seg_plain (l t2 m2) st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 rfl ?_
    have c3 := readAt t2 sp2 m2 48 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ t2) _ _
    rw [exec_ldp_off _ _ _ _ _ _ (alk t2 sp2) c3.1 c3.2]
    refine seg_plain (l t3 m3) st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 rfl ?_
    have c4 := readAt t3 sp3 m3 32 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ t3) _ _
    rw [exec_ldp_off _ _ _ _ _ _ (alk t3 sp3) c4.1 c4.2]
    refine seg_plain (l t4 m4) st4 pc4 (by omega) (by omega) (dec 4 (by omega)) code.i4 rfl ?_
    have c5 := readAt t4 sp4 m4 16 (by omega)
    change Seg _ _ _ ((program base sha).evalInst _ t4) _ _
    rw [exec_ldp_off _ _ _ _ _ _ (alk t4 sp4) c5.1 c5.2]
    refine seg_plain (l t5 m5) st5 pc5 (by omega) (by omega) (dec 5 (by omega)) code.i5 rfl ?_
    have c6 : t5.mem.canRead t5.sp 8 = true ∧ t5.mem.canRead (t5.sp + 8#64) 8 = true := by
      rw [sp5, m5]
      exact ⟨by simpa using r 0 (by omega), r 8 (by omega)⟩
    change Seg _ _ _ ((program base sha).evalInst _ t5) _ _
    rw [exec_ldp_post_sp _ _ _ _ _ (spAligned_of_toNat t5 (by rw [sp5]; exact ready.spAligned)) c6.1 c6.2]
    exact Seg.nil _
  have fetched6 : (program base sha).fetchMem t6.mem t6.pc = some (.ret (x 30)) := by
    rw [pc6]
    exact loaded_fetch_of_fetch (l t6 m6).library
      ((fetch_plain base sha _ (by omega) (by omega) (dec 6 (by omega))).trans code.i6)
  have final : (program base sha).evalInst (.ret (x 30)) t6 = leaveState u size := by rw [exec_ret]; rfl
  have w := chain.close st6 fetched6 rfl
    (by rw [final, (leave_regs u size).2.1]; exact back)
    (by rw [final]; simp only [leaveState, setPC_status]; exact st6)
  rw [final] at w
  have sp6 : t6.sp = u.sp + BitVec.ofNat 64 size := by
    simp only [t6, ldpPost, advance_sp, x, sp_writeReg64_gpr, sp_writeReg64_sp, sp5]
  have eq : [mkEvent sha (.ldp .W64 false (x 27) (x 28) (.Offset .sp 80#64)) u,
       mkEvent sha (.ldp .W64 false (x 25) (x 26) (.Offset .sp 64#64)) t1,
       mkEvent sha (.ldp .W64 false (x 23) (x 24) (.Offset .sp 48#64)) t2,
       mkEvent sha (.ldp .W64 false (x 21) (x 22) (.Offset .sp 32#64)) t3,
       mkEvent sha (.ldp .W64 false (x 19) (x 20) (.Offset .sp 16#64)) t4,
       mkEvent sha (.ldp .W64 false (x 29) (x 30) (.PostIndex .sp (BitVec.ofNat 64 size))) t5] ++
      [mkEvent sha (.ret (x 30)) t6] = leaveTrace base o u.sp size := by
    have pc0' : u.pc = base + BitVec.ofNat 64 (o + 4 * 0) := by simpa using pc0
    simp only [leaveTrace, mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEvent,
      plainEvent, MemWidth.bytes, readReg64_sp, pc0, pc1, pc2, pc3, pc4, pc5, pc6, sp1, sp2, sp3, sp4,
      sp5, sp6, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
  rw [eq] at w
  exact w

end Ssz.ARM64
