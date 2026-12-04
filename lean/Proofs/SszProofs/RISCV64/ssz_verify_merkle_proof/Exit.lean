import SszProofs.RISCV64.ssz_verify_merkle_proof.Pre

/-! The exits of `ssz_verify_merkle_proof`: `li a0, <status>`, the jump to
label 90, and LEAVE 128. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc InTop)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The facts at return that every exit gives. -/
structure Fin (e : Env) (u f : CPU) : Prop where
  pc : f.pc = e.cpu.reg 1
  sp : f.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, f.reg r = e.cpu.reg r
  mem : f.mem = u.mem

/-- LEAVE 128 at label 90. -/
theorem leave90 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {u : CPU}
    (auth : Auth e.cpu.mem u.mem) (pc : u.pc = e.base + BitVec.ofNat 64 0x1c46)
    (r2 : u.reg 2 = fr (e.cpu.reg 2).toNat 0) (slots : Slots e u)
    (r8 : u.reg 8 = e.cpu.reg 8) (r27 : u.reg 27 = e.cpu.reg 27) :
    ∃ f, Done e.base u f (leaveAcc e.base 0x1c46 (e.cpu.reg 2)) 13 [] ∧ Fin e u f ∧ f.reg 10 = u.reg 10 := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have hS : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  obtain ⟨f, gf, pf, r2f, rkf, rxf, mf⟩ := Ssz.RISCV64.FrameMacros.leave (N := 0x1c46) (F := 224) (e.cpu.reg 2)
    placed auth pc (by omega) (by decide) (by decide) (by decide) (by omega) F.spA
    (by rw [r2, sp_fr (by omega)])
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact Listed.at_176
      | 1, _ => exact Listed.at_178
      | 2, _ => exact Listed.at_17a
      | 3, _ => exact Listed.at_17c
      | 4, _ => exact Listed.at_17e
      | 5, _ => exact Listed.at_180
      | 6, _ => exact Listed.at_182
      | 7, _ => exact Listed.at_184
      | 8, _ => exact Listed.at_186
      | 9, _ => exact Listed.at_188
      | 10, _ => exact Listed.at_18a)
    (by rw [Listed.at_18c]; rfl) Listed.at_18e
    (fun j h0 h1 => (adm.stackPerm _ (stack_sub e h0 (by omega) hS)).1)
  have notS : ∀ x : Reg, x = 8 ∨ x = 10 ∨ x = 27 → ∀ k, k < 11 → x ≠ savedReg k := by decide
  refine ⟨f, gf, ⟨?_, r2f, ?_, mf⟩, rxf 10 (by decide) (notS 10 (by simp))⟩
  · rw [pf, slots 0 (by decide)]
    exact aligned_return _ adm.raEven
  · intro r hr
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rxf 8 (by decide) (notS 8 (by simp)), r8]
    · exact (rkf 1 (by decide)).trans (slots 1 (by decide))
    · exact (rkf 2 (by decide)).trans (slots 2 (by decide))
    · exact (rkf 3 (by decide)).trans (slots 3 (by decide))
    · exact (rkf 4 (by decide)).trans (slots 4 (by decide))
    · exact (rkf 5 (by decide)).trans (slots 5 (by decide))
    · exact (rkf 6 (by decide)).trans (slots 6 (by decide))
    · exact (rkf 7 (by decide)).trans (slots 7 (by decide))
    · exact (rkf 8 (by decide)).trans (slots 8 (by decide))
    · exact (rkf 9 (by decide)).trans (slots 9 (by decide))
    · exact (rkf 10 (by decide)).trans (slots 10 (by decide))
    · rw [rxf 27 (by decide) (notS 27 (by simp)), r27]

/-- The state at a status exit: the frame intact. -/
structure AtExit (e : Env) (u : CPU) : Prop where
  auth : Auth e.cpu.mem u.mem
  sp : u.reg 2 = fr (e.cpu.reg 2).toNat 0
  slots : Slots e u
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27

def exitAcc (base sp : Addr) (N : Nat) (jump : Bool) : List Access :=
  [.fetch (base + BitVec.ofNat 64 N) 2] ++
    (if jump then [.fetch (base + BitVec.ofNat 64 (N + 2)) 2] else []) ++ leaveAcc base 0x1c46 sp

/-- `li a0, code`, then `j 90f` when `N + 2 ≠ 0x1c46`, then LEAVE. -/
theorem exitAt {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {u : CPU}
    (x : AtExit e u) {N code : Nat} {jump : Bool} {rel : Addr}
    (pc : u.pc = e.base + BitVec.ofNat 64 N) (hN : N + 2 ≤ 0x1c46) (even : N % 2 = 0)
    (li : localAt N = some (.base (.scalar ⟨.addi 10 0 (BitVec.ofNat 64 code), 2⟩)))
    (hj : jump = decide (N + 2 ≠ 0x1c46))
    (jl : jump = true → localAt (N + 2) = some (.base (.scalar ⟨.jump rel, 2⟩)))
    (jt : BitVec.ofNat 64 (N + 2) + rel = BitVec.ofNat 64 0x1c46) :
    ∃ f, Done e.base u f (exitAcc e.base (e.cpu.reg 2) N jump) (if jump then 15 else 14) [] ∧
      Fin e u f ∧ f.reg 10 = BitVec.ofNat 64 code := by
  have placed := adm.placed
  have sp := span
  obtain ⟨t, g, p, r, mm⟩ := Ssz.RISCV64.Ops.addi (N := N) (k := 2) 0 placed x.auth pc (by omega) even li
  have keep : ∀ y, y ≠ 10 → t.reg y = u.reg y := fun y h => regKeep r y h
  have v10 : t.reg 10 = BitVec.ofNat 64 code := by rw [regSet (by decide) r]; simp [CPU.reg]
  cases jump with
  | true =>
    obtain ⟨t', g', p', r', m'⟩ := Ops2.jump (N := N + 2) (k := 2) 0 placed g.auth p (by omega) (by omega)
      (jl rfl) jt
    obtain ⟨f, gf, fin, f10⟩ := leave90 ent adm g'.auth p' (by rw [r', keep 2 (by decide), x.sp])
      (fun k hk => by rw [m', mm]; exact x.slots k hk) (by rw [r', keep 8 (by decide), x.r8])
      (by rw [r', keep 27 (by decide), x.r27])
    refine ⟨f, ((g.trans g').done gf).cast ?_ rfl rfl, ⟨fin.pc, fin.sp, fin.saved, by rw [fin.mem, m', mm]⟩,
      by rw [f10, r', v10]⟩
    simp [exitAcc]
  | false =>
    have hN2 : N + 2 = 0x1c46 := by simp at hj; omega
    obtain ⟨f, gf, fin, f10⟩ := leave90 ent adm g.auth (by rw [p, hN2])
      (by rw [keep 2 (by decide), x.sp])
      (fun k hk => by rw [mm]; exact x.slots k hk) (by rw [keep 8 (by decide), x.r8])
      (by rw [keep 27 (by decide), x.r27])
    refine ⟨f, (g.done gf).cast ?_ rfl rfl, ⟨fin.pc, fin.sp, fin.saved, by rw [fin.mem, mm]⟩, by rw [f10, v10]⟩
    simp [exitAcc]

end Ssz.RISCV64.ssz_verify_merkle_proof
