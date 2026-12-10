import SszProofs.RISCV64.ssz_get_generalized_index.Run

/-! One `Run` lemma per instruction form of `ssz_get_generalized_index`: register
instructions (`addi`, `add`, `or`, `slli`, `srli`, `sub`, `sll`, `srl`, `sltu`,
`mul`, `mulhu`), branches (`beq`, `bne`, `bgeu`, `bge`) taken and not taken, and `j`. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt Alu)
open Ssz.RISCV64.SailRun (Placed imageSpan)

section
variable {base : Addr} {Ctx : Memory → Memory → Prop} {Rd : Addr → Prop} {N k : Nat} {R : Regs}

theorem addiR {dst src : Reg} {imm v : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hv : R src = some v) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (v + imm))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg src + imm) = _; rw [hs src v hv]

theorem addR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (vx + vy))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x + s.reg y) = _; rw [hs x vx hx, hs y vy hy]

/-- `mv dst, y` (`add dst, zero, y`). -/
theorem mvR {dst y : Reg} {vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst 0 y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some vy)) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg 0 + s.reg y) = _
    rw [hs y vy hy, show s.reg 0 + vy = vy by simp [CPU.reg]]

theorem orR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (vx ||| vy))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x ||| s.reg y) = _; rw [hs x vx hx, hs y vy hy]

theorem slliR {dst x : Reg} {c : BitVec 6} {vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.slli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (vx <<< c.toNat))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x <<< c.toNat) = _; rw [hs x vx hx]

theorem srliR {dst x : Reg} {c : BitVec 6} {vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.srli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (vx >>> c.toNat))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x >>> c.toNat) = _; rw [hs x vx hx]

theorem subR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + 4) (Function.update R dst (some (vx - vy))) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (s.reg x - s.reg y) = _; rw [hs x vx hx, hs y vy hy]

theorem aluR {a : Alu} {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.alu a dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + 4) (Function.update R dst (some (a.eval vx vy))) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (a.eval (s.reg x) (s.reg y)) = _; rw [hs x vx hx, hs y vy hy]

theorem mulR {high : Bool} {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.mul high dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + 4) (Function.update R dst (some (BitVec.ofNat 64
      (if high then vx.toNat * vy.toNat / 2 ^ 64 else vx.toNat * vy.toNat))))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (BitVec.ofNat 64 (if high then (s.reg x).toNat * (s.reg y).toNat / 2 ^ 64
      else (s.reg x).toNat * (s.reg y).toNat)) = _
    rw [hs x vx hx, hs y vy hy]

theorem mulLoR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.mul false dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + 4) (Function.update R dst (some (BitVec.ofNat 64 (vx.toNat * vy.toNat))))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  mulR listed hN even hd hd0 hx hy

theorem mulHiR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.mul true dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run base Ctx Rd N R (N + 4) (Function.update R dst (some (BitVec.ofNat 64 (vx.toNat * vy.toNat / 2 ^ 64))))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  mulR listed hN even hd hd0 hx hy

theorem andiR {dst src : Reg} {imm vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.andi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R src = some vx) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some (vx &&& imm))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg src &&& imm) = _; rw [hs src vx hx]

theorem pc_imm (base : Addr) {N T : Nat} {imm : Addr} (h : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    base + BitVec.ofNat 64 N + imm = base + BitVec.ofNat 64 T := by
  rw [BitVec.add_assoc, h]

/-- A branch that is taken. -/
theorem brT {c : Branch} {x y : Reg} {imm vx vy : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (taken : c.taken vx vy = true)
    (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    Run base Ctx Rd N R T R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = { s with pc := s.pc + imm } := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_pos taken]
    rw [e, pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

/-- A branch that falls through. -/
theorem brF {c : Branch} {x y : Reg} {imm vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (nt : c.taken vx vy = false) :
    Run base Ctx Rd N R (N + k) R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = s.advance k := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_neg (by rw [nt]; decide)]
    rw [e]; exact ⟨by rw [pc_advance, pc, Ssz.RISCV64.Ops.pc_add], rfl, rfl⟩

theorem jumpR {imm : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    Run base Ctx Rd N R T R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc _ => by
    show s.pc + imm = _ ∧ _
    rw [pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

/-- `bge x, y` taken (signed). -/
theorem bgeT {x y : Reg} {imm vx vy : Addr} {T : Nat}
    (listed : localAt N = some (.bge x y imm)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (taken : vy.toInt ≤ vx.toInt)
    (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    Run base Ctx Rd N R T R [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.bge x y imm).step s = { s with pc := s.pc + imm } := by
      show (if (s.reg y).toInt ≤ (s.reg x).toInt then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_pos taken]
    rw [e, pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

theorem bgeF {x y : Reg} {imm vx vy : Addr}
    (listed : localAt N = some (.bge x y imm)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (nt : ¬vy.toInt ≤ vx.toInt) :
    Run base Ctx Rd N R (N + 4) R [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.bge x y imm).step s = s.advance 4 := by
      show (if (s.reg y).toInt ≤ (s.reg x).toInt then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_neg nt]
    rw [e]; exact ⟨by rw [pc_advance, pc, Ssz.RISCV64.Ops.pc_add], rfl, rfl⟩

end

end Ssz.RISCV64.GG
