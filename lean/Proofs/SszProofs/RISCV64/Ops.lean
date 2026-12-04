import SszProofs.RISCV64.Seg

/-! One segment lemma per instruction form used by the function proofs.

Each lemma takes the instruction listed at image offset `N`, the pc at
`base + N`, the placement of the entry memory `m0` (for the fetch) and the data
permissions in `m0`, and gives an opaque end state with explicit facts: pc,
registers and memory. -/

namespace Ssz.RISCV64.Ops

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt runCall shaBase)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)

theorem pc_add (base : Addr) (N k : Nat) :
    base + BitVec.ofNat 64 N + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (N + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem off_toNat (base : Addr) {N : Nat} (h : N < 2 ^ 64) : (base + BitVec.ofNat 64 N - base).toNat = N :=
  Ssz.RISCV64.Bytes.offset_toNat base h

theorem span_small {base : Addr} {m0 : Memory} (placed : Placed base m0) : imageSpan < 2 ^ 32 := by
  have := placed.window.1
  have := placed.window.2
  omega

theorem addr_toNat {base : Addr} {m0 : Memory} (placed : Placed base m0) {N : Nat} (hN : N ≤ imageSpan) :
    (base + BitVec.ofNat 64 N).toNat = base.toNat + N := by
  have w := placed.window.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- A fetch inside the placed image is permitted. -/
theorem fetch_ok {base : Addr} {m0 : Memory} (placed : Placed base m0) {N w : Nat}
    (hN : N + w ≤ imageSpan) (even : N % 2 = 0) :
    (Access.fetch (base + BitVec.ofNat 64 N) w).permitted m0 = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rw [addr_toNat placed (by omega)]
    have := placed.aligned
    omega
  · unfold Arm64.Memory.canExec
    apply (Crypto.ARM64.Imported.allPerm_true_iff m0 _ _ w).mpr
    intro i hi
    have := (Crypto.ARM64.Imported.allPerm_true_iff m0 (·.x) base imageSpan).mp placed.exec (N + i) (by omega)
    rwa [pc_add]

theorem write_ok {m0 : Memory} {a : Addr} (align : a.toNat % 8 = 0) (canW : m0.canWrite a 8 = true) :
    (Access.write a .double).permitted m0 = true := by
  simp only [Access.permitted, Width.bytes, align, canW]; rfl

theorem read_ok {m0 : Memory} {a : Addr} (align : a.toNat % 8 = 0) (canR : m0.canRead a 8 = true) :
    (Access.read a .double).permitted m0 = true := by
  simp only [Access.permitted, Width.bytes, align, canR]; rfl

section
variable {base : Addr} {m0 : Memory} {s : CPU} {N k : Nat}

/-- `sd r, imm(b)`. -/
theorem sd {r b : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.store .double r b imm, k⟩)))
    (align : (s.reg b + imm).toNat % 8 = 0) (canW : m0.canWrite (s.reg b + imm) 8 = true) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k, .write (s.reg b + imm) .double] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧ (∀ x, t.reg x = s.reg x) ∧
      t.mem = s.mem.write64 (s.reg b + imm) (s.reg r) := by
  have e : (Op.base (.scalar ⟨.store .double r b imm, k⟩)).accesses s =
      [.fetch s.pc k, .write (s.reg b + imm) .double] := rfl
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp only [List.all_cons, List.all_nil, fetch_ok placed hN even, write_ok align canW, Bool.and_self]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => rfl, rfl⟩
  show s.pc + BitVec.ofNat 64 k = _
  rw [pc, pc_add]

/-- `ld dst, imm(b)`. -/
theorem ld {dst b : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩)))
    (align : (s.reg b + imm).toNat % 8 = 0) (canR : m0.canRead (s.reg b + imm) 8 = true) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k, .read (s.reg b + imm) .double] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then s.mem.read64 (s.reg b + imm) else s.reg x) ∧
      t.mem = s.mem := by
  have e : (Op.base (.scalar ⟨.load .double dst b imm, k⟩)).accesses s =
      [.fetch s.pc k, .read (s.reg b + imm) .double] := rfl
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp only [List.all_cons, List.all_nil, fetch_ok placed hN even, read_ok align canR, Bool.and_self]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => ?_, rfl⟩
  · show s.pc + BitVec.ofNat 64 k = _
    rw [pc, pc_add]
  · show ((s.advance k).put dst (Width.load .double s.mem (s.reg b + imm))).reg x = _
    simp [Width.load]

/-- `addi dst, src, imm` (also `li` and `mv`). -/
theorem addi {dst src : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then s.reg src + imm else s.reg x) ∧
      t.mem = s.mem := by
  have e : (Op.base (.scalar ⟨.addi dst src imm, k⟩)).accesses s = [.fetch s.pc k] := rfl
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [fetch_ok placed hN even]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => ?_, rfl⟩
  · show s.pc + BitVec.ofNat 64 k = _
    rw [pc, pc_add]
  · show ((s.advance k).put dst (s.reg src + imm)).reg x = _
    simp

/-- `add dst, x, y` (also `mv dst, y` as `add dst, zero, y`). -/
theorem add {dst x y : Reg} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ r, t.reg r = if r = 0 then 0 else if r = dst then s.reg x + s.reg y else s.reg r) ∧
      t.mem = s.mem := by
  have e : (Op.base (.scalar ⟨.add dst x y, k⟩)).accesses s = [.fetch s.pc k] := rfl
  have g := Seg.plain (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [fetch_ok placed hN even]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun r => ?_, rfl⟩
  · show s.pc + BitVec.ofNat 64 k = _
    rw [pc, pc_add]
  · show ((s.advance k).put dst (s.reg x + s.reg y)).reg r = _
    simp

/-- `jal ra, rel`: a call; the depth grows by one. -/
theorem jal {rel : Addr} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.jal 1 rel))) :
    ∃ t, Seg base m0 s d t (d + 1) [.fetch (base + BitVec.ofNat 64 N) 4] 1
        [Machine.calleeName base (base + BitVec.ofNat 64 N + rel)] ∧
      t.pc = base + BitVec.ofNat 64 N + rel ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = 1 then base + BitVec.ofNat 64 (N + 4) else s.reg x) ∧
      t.mem = s.mem := by
  have e : (Op.base (.jal 1 rel)).accesses s = [.fetch s.pc 4] := rfl
  have g := Seg.call (base := base) d auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [fetch_ok placed hN even]) rfl
  have tpc : ((Op.base (.jal 1 rel)).step s).pc = base + BitVec.ofNat 64 N + rel := by
    show s.pc + rel = _
    rw [pc]
  rw [e, pc, tpc] at g
  refine ⟨_, g, tpc, fun x => ?_, rfl⟩
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put, pc]
  rw [show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, pc_add]

/-- `ret` at depth 0: the run ends. -/
theorem ret (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 2 ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.ret, 2⟩))) :
    ∃ t, Done base s t [.fetch (base + BitVec.ofNat 64 N) 2] 1 [] ∧
      t.pc = s.reg 1 &&& ~~~(1 : Addr) ∧ (∀ x, t.reg x = s.reg x) ∧ t.mem = s.mem := by
  have e : (Op.base (.scalar ⟨.ret, 2⟩)).accesses s = [.fetch s.pc 2] := rfl
  have g := Done.ret (base := base) auth (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [fetch_ok placed hN even]) rfl
  rw [e, pc] at g
  exact ⟨_, g, rfl, fun x => rfl, rfl⟩

end

end Ssz.RISCV64.Ops
