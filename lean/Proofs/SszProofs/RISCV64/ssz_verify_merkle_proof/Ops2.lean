import SszProofs.RISCV64.Ops

/-! Segment lemmas for the instruction forms that `ssz_verify_merkle_proof` uses
and `Ops.lean` lacks: conditional branches, `j`, `srli`, `srl`, `andi`, `xor`,
`or` and `seqz` (`sltiu dst, src, 1`). Each gives an opaque end state with
explicit facts, in the style of `Ops.lean`. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof.Ops2

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt runCall shaBase)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Ops (pc_add off_toNat span_small fetch_ok)

section
variable {base : Addr} {m0 : Memory} {s : CPU} {N : Nat}

/-- An instruction with no data access that neither calls nor returns. -/
theorem plainOp {op : Op} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + op.width ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some op) (noData : op.dataAccesses s = []) (plain : op.kind = .plain) :
    Seg base m0 s d (op.step s) d [.fetch (base + BitVec.ofNat 64 N) op.width] 1 [] := by
  have e : op.accesses s = [.fetch s.pc op.width] := by
    show .fetch s.pc op.width :: op.dataAccesses s = _
    rw [noData]
  have g := Seg.plain (base := base) d auth
    (by rw [pc, off_toNat base (by have := span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [fetch_ok placed hN even]) plain
  rw [e, pc] at g
  exact g

/-- A conditional branch: `b<test> x, y, imm`. -/
theorem branch {test : Branch} {x y : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.branch test x y imm, 4⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) 4] 1 [] ∧
      t.pc = (if test.taken (s.reg x) (s.reg y) then base + BitVec.ofNat 64 N + imm
        else base + BitVec.ofNat 64 (N + 4)) ∧
      (∀ r, t.reg r = s.reg r) ∧ t.mem = s.mem := by
  have g := plainOp (op := .base (.scalar ⟨.branch test x y imm, 4⟩)) d placed auth pc hN even listed
    rfl rfl
  refine ⟨_, g, ?_, ?_, ?_⟩
  · show (if test.taken (s.reg x) (s.reg y) then { s with pc := s.pc + imm } else s.advance 4).pc = _
    split <;> simp [pc, pc_add]
  · intro r
    show (if test.taken (s.reg x) (s.reg y) then { s with pc := s.pc + imm } else s.advance 4).reg r = _
    split <;> rfl
  · show (if test.taken (s.reg x) (s.reg y) then { s with pc := s.pc + imm } else s.advance 4).mem = _
    split <;> rfl

/-- A conditional branch that is taken, to `base + M`. -/
theorem br_t {test : Branch} {x y : Reg} {imm : Addr} {M : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.branch test x y imm, 4⟩)))
    (target : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 M)
    (taken : test.taken (s.reg x) (s.reg y) = true) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) 4] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 M ∧ (∀ r, t.reg r = s.reg r) ∧ t.mem = s.mem := by
  obtain ⟨t, g, p, r, m⟩ := branch d placed auth pc hN even listed
  rw [if_pos taken, BitVec.add_assoc, target] at p
  exact ⟨t, g, p, r, m⟩

/-- A conditional branch that falls through. -/
theorem br_f {test : Branch} {x y : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.branch test x y imm, 4⟩)))
    (fall : test.taken (s.reg x) (s.reg y) = false) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) 4] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 4) ∧ (∀ r, t.reg r = s.reg r) ∧ t.mem = s.mem := by
  obtain ⟨t, g, p, r, m⟩ := branch d placed auth pc hN even listed
  rw [if_neg (by simp [fall])] at p
  exact ⟨t, g, p, r, m⟩

/-- `j imm` to `base + M`. -/
theorem jump {imm : Addr} {k M : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩)))
    (target : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 M) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 M ∧ (∀ r, t.reg r = s.reg r) ∧ t.mem = s.mem := by
  have g := plainOp (op := .base (.scalar ⟨.jump imm, k⟩)) d placed auth pc hN even listed rfl rfl
  refine ⟨_, g, ?_, fun r => rfl, rfl⟩
  show s.pc + imm = _
  rw [pc, BitVec.add_assoc, target]

/-- A one-register-result instruction of width `k` with no data access: the
result `v` lands in `dst`. -/
theorem setReg {op : Op} {dst : Reg} {v : Addr} {k : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hW : op.width = k)
    (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (listed : localAt N = some op)
    (noData : op.dataAccesses s = []) (plain : op.kind = .plain)
    (step : op.step s = (s.advance k).put dst v) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then v else s.reg x) ∧ t.mem = s.mem := by
  have g := plainOp d placed auth pc (by rw [hW]; exact hN) even listed noData plain
  rw [hW, step] at g
  refine ⟨_, g, ?_, fun x => ?_, rfl⟩
  · show s.pc + BitVec.ofNat 64 k = _
    rw [pc, pc_add]
  · simp

/-- `srli dst, src, n`. -/
theorem srli {dst src : Reg} {n : BitVec 6} {k : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.srli dst src n, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then s.reg src >>> n.toNat else s.reg x) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

/-- `andi dst, src, imm`. -/
theorem andi {dst src : Reg} {imm : Addr} {k : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.andi dst src imm, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ x, t.reg x = if x = 0 then 0 else if x = dst then s.reg src &&& imm else s.reg x) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

/-- `xor dst, x, y`. -/
theorem xor {dst x y : Reg} {k : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.xor dst x y, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ r, t.reg r = if r = 0 then 0 else if r = dst then s.reg x ^^^ s.reg y else s.reg r) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

/-- `or dst, x, y`. -/
theorem or {dst x y : Reg} {k : Nat} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + k) ∧
      (∀ r, t.reg r = if r = 0 then 0 else if r = dst then s.reg x ||| s.reg y else s.reg r) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

/-- `srl dst, x, y`. -/
theorem srl {dst x y : Reg} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.alu .srl dst x y)) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) 4] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 4) ∧
      (∀ r, t.reg r = if r = 0 then 0 else if r = dst then s.reg x >>> ((s.reg y).setWidth 6).toNat
        else s.reg r) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

/-- `sltiu dst, src, imm` (`seqz` is `sltiu dst, src, 1`). -/
theorem sltiu {dst src : Reg} {imm : Addr} (d : Nat) (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.alui .sltiu dst src imm)) :
    ∃ t, Seg base m0 s d t d [.fetch (base + BitVec.ofNat 64 N) 4] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 4) ∧
      (∀ r, t.reg r = if r = 0 then 0 else if r = dst then
        (if (s.reg src).toNat < imm.toNat then 1 else 0) else s.reg r) ∧
      t.mem = s.mem :=
  setReg d placed auth pc rfl hN even listed rfl rfl rfl

end

end Ssz.RISCV64.ssz_verify_merkle_proof.Ops2
