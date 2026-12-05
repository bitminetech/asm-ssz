import SszProofs.RISCV64.ssz_verify_merkle_proof.Ops2

/-! Segment lemmas for the byte load and store of the packed leaf copy (`lbu`, `sb`), in the
style of `Ops.lean`. -/

namespace Ssz.RISCV64.ssz_level_leaf.OpsB

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Ops (pc_add off_toNat span_small fetch_ok)

variable {base : Addr} {m0 : Memory} {s : CPU} {N k : Nat}

theorem readB_ok {m : Memory} {a : Addr} (canR : m.canRead a 1 = true) :
    (Access.read a .byte).permitted m = true := by
  simp only [Access.permitted, Width.bytes, canR, Nat.mod_one]; rfl

theorem writeB_ok {m : Memory} {a : Addr} (canW : m.canWrite a 1 = true) :
    (Access.write a .byte).permitted m = true := by
  simp only [Access.permitted, Width.bytes, canW, Nat.mod_one]; rfl

/-- `lbu dst, imm(b)`. -/
theorem lbu {dst b : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.load .byte dst b imm, k⟩)))
    (canR : m0.canRead (s.reg b + imm) 1 = true) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k, .read (s.reg b + imm) .byte] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then (s.mem.read8 (s.reg b + imm)).zeroExtend 64 else s.reg x) ∧
      t.mem = s.mem := by
  have e : (Op.base (.scalar ⟨.load .byte dst b imm, k⟩)).accesses s =
      [.fetch s.pc k, .read (s.reg b + imm) .byte] := rfl
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp only [List.all_cons, List.all_nil, fetch_ok placed hN even, readB_ok canR, Bool.and_self]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => ?_, rfl⟩
  · show s.pc + BitVec.ofNat 64 k = _
    rw [pc, pc_add]
  · show ((s.advance k).put dst (Width.load .byte s.mem (s.reg b + imm))).reg x = _
    simp [Width.load]

/-- `sb r, imm(b)`. -/
theorem sb {r b : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.store .byte r b imm, k⟩)))
    (canW : m0.canWrite (s.reg b + imm) 1 = true) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k, .write (s.reg b + imm) .byte] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧ (∀ x, t.reg x = s.reg x) ∧
      t.mem = s.mem.write8 (s.reg b + imm) ((s.reg r).setWidth 8) := by
  have e : (Op.base (.scalar ⟨.store .byte r b imm, k⟩)).accesses s =
      [.fetch s.pc k, .write (s.reg b + imm) .byte] := rfl
  have canW' : s.mem.canWrite (s.reg b + imm) 1 = true := by
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact canW
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp only [List.all_cons, List.all_nil, fetch_ok placed hN even, writeB_ok canW, Bool.and_self]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => rfl, rfl⟩
  show s.pc + BitVec.ofNat 64 k = _
  rw [pc, pc_add]

end Ssz.RISCV64.ssz_level_leaf.OpsB
