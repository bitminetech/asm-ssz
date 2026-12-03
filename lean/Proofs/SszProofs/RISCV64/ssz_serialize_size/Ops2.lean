import SszProofs.RISCV64.ssz_value_level.Core

/-! Two register instructions for `VL.Run`: `auipc` (reads the pc) and `sltiu`. -/

namespace Ssz.RISCV64.VL2

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)

section
variable {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

/-- A register instruction whose result may read the pc. -/
theorem pureP {op : Op} {dst : Reg} {val : Addr}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (plain : op.kind = .plain) (hd : Tr dst = true) (hd0 : dst ≠ 0)
    (hstep : ∀ s : CPU, s.pc = base + BitVec.ofNat 64 N → (∀ x v, R x = some v → s.reg x = v) →
      op.step s = (s.advance k).put dst val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  intro pl s st
  have e : op.accesses s = [.fetch s.pc k] := by simp [Op.accesses, hw, hdata]
  have g := Seg.plain (base := base) 0 st.auth (st.listed (by have := span_lt pl; omega) listed)
    (by rw [e, st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl hN even]) plain
  have au := g.auth
  rw [e, st.pc, hstep s st.pc st.known] at g
  rw [hstep s st.pc st.known] at au
  refine ⟨_, g, ⟨?_, ?_, au, ?_, ?_⟩⟩
  · simp [st.pc, Ssz.RISCV64.Ops.pc_add]
  · simp [st.mem]
  · intro x hx
    have h1 : x ≠ dst := by intro h; rw [h, hd] at hx; cases hx
    by_cases h0 : x = 0
    · subst h0; simp [CPU.reg]
    · rw [reg_put, if_neg h0, if_neg h1, reg_advance, st.frame x hx]
  · intro x v hx
    rw [reg_put, reg_advance]
    by_cases e1 : x = dst
    · subst e1; simp at hx; subst hx; rw [if_neg hd0, if_pos rfl]
    · rw [Function.update_of_ne e1] at hx
      have := st.known x v hx
      by_cases e0 : x = 0
      · subst e0; simp [CPU.reg] at this; rw [if_pos rfl]; exact this
      · rw [if_neg e0, if_neg e1, this]

/-- `auipc dst, imm`. -/
theorem auipcR {dst : Reg} {imm : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.auipc dst imm, 4⟩))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (base + BitVec.ofNat 64 N + imm)))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pureP listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s pc _ => by
    show (s.advance 4).put dst (s.pc + imm) = _; rw [pc]

/-- `sltiu dst, x, imm`. -/
theorem sltiuR {dst x : Reg} {imm vx : Addr}
    (listed : localAt N = some (.alui .sltiu dst x imm)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (if vx.toNat < imm.toNat then 1 else 0)))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pureP listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s _ hs => by
    show (s.advance 4).put dst (if (s.reg x).toNat < imm.toNat then 1 else 0) = _; rw [hs x vx hx]

end

end Ssz.RISCV64.VL2
