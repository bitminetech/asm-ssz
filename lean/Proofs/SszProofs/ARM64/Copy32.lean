import SszProofs.ARM64.FrameMacros

/-!
The COPY32 macro of asm/core/arm64/ssz.s under the imported model:

    ldp x16, x17, [src]
    stp x16, x17, [dst]
    ldp x16, x17, [src, #16]
    stp x16, x17, [dst, #16]

`copy32_run`: four steps copy the 32 bytes at `src` to `dst` when the two
ranges share no byte, change no other byte, and write only X16 and X17.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem read64_byte (m : Memory) (a : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.read64 a).extractLsb' (8 * k) 8 = m.read8 (a + BitVec.ofNat 64 k) := by
  simp only [Memory.read64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases k <;> interval_cases i <;>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp (config := { decide := true })

theorem copy8 (m m' : Memory) (a b : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.write64 a (m'.read64 b)).read8 (a + BitVec.ofNat 64 k) = m'.read8 (b + BitVec.ofNat 64 k) := by
  rw [read8_write64_at m a _ k hk, read64_byte m' b k hk]

theorem within_iff (a p : BitVec 64) (n : Nat) : Within a n p ↔ (p - a).toNat < n := Iff.rfl

theorem not_within_offset (a : BitVec 64) (c k : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63)
    (h : k < c ∨ c + 8 ≤ k) : ¬Within (a + BitVec.ofNat 64 c) 8 (a + BitVec.ofNat 64 k) := by
  unfold Within
  rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rcases h with h | h
  · rw [show 2 ^ 64 - c + k = 2 ^ 64 - (c - k) by omega, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - c + k = 2 ^ 64 + (k - c) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

/-- The memory COPY32 leaves. -/
def copyMem (m : Memory) (src dst : BitVec 64) : Memory :=
  let m1 := (m.write64 dst (m.read64 src)).write64 (dst + 8#64) (m.read64 (src + 8#64))
  (m1.write64 (dst + 16#64) (m1.read64 (src + 16#64))).write64 (dst + 16#64 + 8#64)
    (m1.read64 (src + 16#64 + 8#64))

theorem within_shift_n {d p : BitVec 64} {c n : Nat} (h : Within (d + BitVec.ofNat 64 c) 8 p) (hc : c + 8 ≤ n)
    (hn : n < 2 ^ 63) : Within d n p := by
  unfold Within at *
  have e : p - d = BitVec.ofNat 64 c + (p - (d + BitVec.ofNat 64 c)) := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem apart_read8 {m : Memory} {v d : BitVec 64} {n : Nat} {src : BitVec 64} {k : Nat}
    (apart : Apart d n src 32) (hk : k < 32) (c : Nat) (hc : c + 8 ≤ n) (hn : n < 2 ^ 63) :
    (m.write64 (d + BitVec.ofNat 64 c) v).read8 (src + BitVec.ofNat 64 k) = m.read8 (src + BitVec.ofNat 64 k) := by
  apply read8_write64_out
  intro h
  apply apart (src + BitVec.ofNat 64 k)
  exact ⟨within_shift_n h hc hn, within_offset src k 32 hk (by omega)⟩

theorem read64_apart {m : Memory} {v d src : BitVec 64} {n c j : Nat}
    (apart : Apart d n src 32) (hc : c + 8 ≤ n) (hn : n < 2 ^ 63) (hj : j + 8 ≤ 32) :
    (m.write64 (d + BitVec.ofNat 64 c) v).read64 (src + BitVec.ofNat 64 j) = m.read64 (src + BitVec.ofNat 64 j) := by
  apply read64_congr
  intro k hk
  rw [add_lit]
  exact apart_read8 apart (by omega) c hc hn

/-- COPY32 copies the 32 bytes when the ranges are apart. -/
theorem copyMem_bytes (m : Memory) (src dst : BitVec 64) (apart : Apart dst 32 src 32) (k : Nat) (hk : k < 32) :
    (copyMem m src dst).read8 (dst + BitVec.ofNat 64 k) = m.read8 (src + BitVec.ofNat 64 k) := by
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have r16 : ((m.write64 dst (m.read64 src)).write64 (dst + 8#64) (m.read64 (src + 8#64))).read64 (src + 16#64) =
      m.read64 (src + 16#64) := by
    rw [e8, e16, read64_apart apart (by omega) (by omega) (by omega)]
    have := read64_apart (m := m) (v := m.read64 src) apart (c := 0) (j := 16) (by omega) (by omega) (by omega)
    simpa using this
  have r24 : ((m.write64 dst (m.read64 src)).write64 (dst + 8#64) (m.read64 (src + 8#64))).read64 (src + 16#64 + 8#64) =
      m.read64 (src + 16#64 + 8#64) := by
    rw [e8, e16, add_lit, read64_apart apart (by omega) (by omega) (by omega)]
    have := read64_apart (m := m) (v := m.read64 src) apart (c := 0) (j := 24) (by omega) (by omega) (by omega)
    simpa using this
  simp only [copyMem]
  rw [r16, r24]
  have z : dst = dst + BitVec.ofNat 64 0 := by simp
  by_cases h8 : k < 8
  · rw [read8_write64_out _ _ _ _ (by rw [e16, e8, add_lit]; exact not_within_offset dst 24 k (by omega) (by omega) (by omega)),
      read8_write64_out _ _ _ _ (by rw [e16]; exact not_within_offset dst 16 k (by omega) (by omega) (by omega)),
      read8_write64_out _ _ _ _ (by rw [e8]; exact not_within_offset dst 8 k (by omega) (by omega) (by omega))]
    conv => lhs; rw [z, add_lit, Nat.zero_add]
    have := copy8 m m (dst + BitVec.ofNat 64 0) src k h8
    simpa using this
  by_cases h16 : k < 16
  · rw [read8_write64_out _ _ _ _ (by rw [e16, e8, add_lit]; exact not_within_offset dst 24 k (by omega) (by omega) (by omega)),
      read8_write64_out _ _ _ _ (by rw [e16]; exact not_within_offset dst 16 k (by omega) (by omega) (by omega))]
    obtain ⟨j, rfl⟩ : ∃ j, k = 8 + j := ⟨k - 8, by omega⟩
    rw [← add_lit, ← e8, copy8 _ _ _ _ _ (by omega), e8, add_lit]
  by_cases h24 : k < 24
  · rw [read8_write64_out _ _ _ _ (by rw [e16, e8, add_lit]; exact not_within_offset dst 24 k (by omega) (by omega) (by omega))]
    obtain ⟨j, rfl⟩ : ∃ j, k = 16 + j := ⟨k - 16, by omega⟩
    rw [← add_lit, ← e16, copy8 _ _ _ _ _ (by omega), e16, add_lit]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 24 + j := ⟨k - 24, by omega⟩
    rw [show (24 : Nat) = 16 + 8 from rfl, ← add_lit, ← add_lit, ← e16, ← e8, copy8 _ _ _ _ _ (by omega),
      e16, e8, add_lit, add_lit, Nat.add_assoc]

/-- COPY32 changes no byte outside the destination. -/
theorem copyMem_outside (m : Memory) (src dst p : BitVec 64) (out : ¬Within dst 32 p) :
    (copyMem m src dst).read8 p = m.read8 p := by
  have o : ∀ c, c + 8 ≤ 32 → ¬Within (dst + BitVec.ofNat 64 c) 8 p := fun c hc h =>
    out (within_shift_n h hc (by omega))
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  simp only [copyMem]
  rw [read8_write64_out _ _ _ _ (by rw [e16, e8, add_lit]; exact o 24 (by omega)),
    read8_write64_out _ _ _ _ (by rw [e16]; exact o 16 (by omega)),
    read8_write64_out _ _ _ _ (by rw [e8]; exact o 8 (by omega)),
    read8_write64_out _ _ _ _ (fun h => out (by unfold Within at *; omega))]

theorem copyMem_perm (m : Memory) (src dst p : BitVec 64) : (copyMem m src dst).perm p = m.perm p := by
  simp only [copyMem, perm_write64]

theorem copyMem_canRead (m : Memory) (src dst p : BitVec 64) (n : Nat) (h : m.canRead p n = true) :
    (copyMem m src dst).canRead p n = true := by
  simp only [copyMem]
  repeat apply canRead_write64
  exact h

theorem copyMem_canWrite (m : Memory) (src dst p : BitVec 64) (n : Nat) :
    (copyMem m src dst).canWrite p n = m.canWrite p n := by
  simp only [copyMem, canWrite_write64]

theorem copyMem_linked {base sha : BitVec 64} (m : Memory) (src dst : BitVec 64) (linked : Linked base sha m)
    (w : ∀ k, k < 32 → m.canWrite (dst + BitVec.ofNat 64 k) 1 = true) : Linked base sha (copyMem m src dst) := by
  have wc : ∀ c, c + 8 ≤ 32 → m.canWrite (dst + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range m dst 32 c 8 hc w
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  simp only [copyMem]
  apply linked_write64
  · apply linked_write64
    · apply linked_write64
      · apply linked_write64 linked
        simpa using wc 0 (by omega)
      · rw [canWrite_write64, e8]; exact wc 8 (by omega)
    · rw [canWrite_write64, canWrite_write64, e16]; exact wc 16 (by omega)
  · rw [canWrite_write64, canWrite_write64, canWrite_write64, e16, e8, add_lit]; exact wc 24 (by omega)

end Ssz.ARM64

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The four COPY32 words at offset `o` with source register `rs` and destination `rd`. -/
structure CopyCode (o : Nat) (rs rd : BitVec 5) : Prop where
  aligned : o % 4 = 0
  inText : o + 16 ≤ textBytes
  plain : ∀ k, k < 4 → relocations.any (·.offset == o + 4 * k) = false
  i0 : instrAt o = some (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 0#64))
  i1 : instrAt (o + 4) = some (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 0#64))
  i2 : instrAt (o + 8) = some (.ldp .W64 false (x 16) (x 17) (.Offset (.gpr rs) 16#64))
  i3 : instrAt (o + 12) = some (.stp .W64 (x 16) (x 17) (.Offset (.gpr rd) 16#64))
  rs16 : rs ≠ 16#5
  rs17 : rs ≠ 17#5
  rd16 : rd ≠ 16#5
  rd17 : rd ≠ 17#5
  rs31 : rs ≠ 31#5
  rd31 : rd ≠ 31#5

def copyState (t : State) (rs rd : BitVec 5) : State :=
  let t1 := ldpOff t (x 16) (x 17) (.gpr rs) 0#64
  let t2 := stpOff t1 (x 16) (x 17) (.gpr rd) 0#64
  let t3 := ldpOff t2 (x 16) (x 17) (.gpr rs) 16#64
  stpOff t3 (x 16) (x 17) (.gpr rd) 16#64

theorem copy32_run {base sha : BitVec 64} {o : Nat} {rs rd : BitVec 5} {t : State}
    (code : CopyCode o rs rd) (linked : Linked base sha t.mem) (running : t.status = .Running)
    (pc : t.pc = base + BitVec.ofNat 64 o)
    (readable : ∀ k, k < 32 → t.mem.canRead (t.readReg64 (.gpr rs) + BitVec.ofNat 64 k) 1 = true)
    (writable : ∀ k, k < 32 → t.mem.canWrite (t.readReg64 (.gpr rd) + BitVec.ofNat 64 k) 1 = true)
    (apart : Apart (t.readReg64 (.gpr rd)) 32 (t.readReg64 (.gpr rs)) 32) :
    Run (program base sha) 4 t (copyState t rs rd) ∧
      (copyState t rs rd).mem = copyMem t.mem (t.readReg64 (.gpr rs)) (t.readReg64 (.gpr rd)) ∧
      (copyState t rs rd).sp = t.sp ∧ (copyState t rs rd).status = .Running ∧
      (copyState t rs rd).pc = t.pc + 4#64 + 4#64 + 4#64 + 4#64 ∧
      (∀ j : BitVec 5, j ≠ 16#5 → j ≠ 17#5 → (copyState t rs rd).readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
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
  refine ⟨?_, mem4, ?_, st4, ?_, ?_⟩
  · refine run_cons linked running pc (by omega) (by omega) (by simpa using dec 0 (by omega)) code.i0 ?_
    rw [exec_ldp_off _ _ _ _ _ _ rfl (by rw [hsrc, z]; exact rc 0 (by omega))
      (by rw [hsrc, z, e8, add_lit]; exact rc 8 (by omega))]
    refine run_cons (show Linked base sha t1.mem by rw [mem1]; exact linked) st1 pc1 (by omega) (by omega) (dec 1 (by omega)) code.i1 ?_
    change Run _ _ ((program base sha).evalInst _ t1) _
    rw [exec_stp_off _ _ _ _ _ _ rfl (by rw [dst1, mem1, z]; exact wc 0 (by omega))
      (by rw [dst1, mem1, z, e8, add_lit]; exact wc 8 (by omega))]
    refine run_cons l2 st2 pc2 (by omega) (by omega) (dec 2 (by omega)) code.i2 ?_
    change Run _ _ ((program base sha).evalInst _ t2) _
    rw [exec_ldp_off _ _ _ _ _ _ rfl
      (by rw [regs2, src1, mem2, e16]; exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 16 (by omega))))
      (by rw [regs2, src1, mem2, e16, e8, add_lit]
          exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 24 (by omega))))]
    refine run_cons l3 st3 pc3 (by omega) (by omega) (dec 3 (by omega)) code.i3 ?_
    change Run _ _ ((program base sha).evalInst _ t3) _
    rw [exec_stp_off _ _ _ _ _ _ rfl
      (by rw [src3, mem3, mem2, canWrite_write64, canWrite_write64, e16]; exact wc 16 (by omega))
      (by rw [src3, mem3, mem2, canWrite_write64, canWrite_write64, e16, e8, add_lit]; exact wc 24 (by omega))]
    exact .refl _
  · simp only [copyState, stpOff, ldpOff, advance_sp, setMem_sp, x, sp_writeReg64_gpr]
  · simp only [copyState, stpOff, ldpOff, advance_pc, setMem_pc, pc_writeReg64]
  · intro j h16 h17
    show t4.readReg64 (.gpr j) = _
    rw [show t4 = stpOff t3 (x 16) (x 17) (.gpr rd) 16#64 from rfl, stpOff, advance_read, setMem_read,
      show t3 = ldpOff t2 (x 16) (x 17) (.gpr rs) 16#64 from rfl, ldpOff, keep _ _ _ j h16 h17, regs2,
      show t1 = ldpOff t (x 16) (x 17) (.gpr rs) 0#64 from rfl, ldpOff, keep _ _ _ j h16 h17]

end Ssz.ARM64
