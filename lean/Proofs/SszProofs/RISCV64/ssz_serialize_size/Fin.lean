import SszProofs.RISCV64.ssz_serialize_size.Pre
import SszProofs.RISCV64.LocalCallL

/-! The two ends of `ssz_serialize_size`: after the call (linked 0x1418: the cursor plus 24
into `size`, `SSZ_OK`) and the `BUFFER_TOO_SMALL` path (0x1424), both through LEAVE 48. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_serialize_size.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x1426 + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_b6
  | 1, _ => exact at_b8
  | 2, _ => exact at_ba
  | 3, _ => exact at_bc
  | 4, _ => exact at_be
  | 5, _ => exact at_c0
  | 6, _ => exact at_c2
  | 7, _ => exact at_c4
  | 8, _ => exact at_c6
  | 9, _ => exact at_c8
  | 10, _ => exact at_ca

/-- A segment under a later memory authority is one under an earlier one. -/
theorem Seg.reauth {base : Addr} {m0 m1 : Memory} {s t : CPU} {d d' n : Nat} {acc : List Access}
    {cs : List String} (h : Seg base m1 s d t d' acc n cs) (a : Auth m0 m1) : Seg base m0 s d t d' acc n cs :=
  ⟨h.run, Ssz.RISCV64.LocalCallL.Auth.trans a h.auth⟩

/-- `j imm`. -/
theorem jmp {base : Addr} {m0 : Memory} {s : CPU} {N k T : Nat} {imm : Addr} (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    ∃ t, Seg base m0 s 0 t 0 [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 T ∧ (∀ x, t.reg x = s.reg x) ∧ t.mem = s.mem := by
  have e : (Ssz.RISCV64.Op.base (.scalar ⟨.jump imm, k⟩)).accesses s = [.fetch s.pc k] := rfl
  have g := Seg.plain (base := base) 0 auth (by
    rw [pc, Ssz.RISCV64.Ops.off_toNat base (by have := Ssz.RISCV64.Ops.span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [Ssz.RISCV64.Ops.fetch_ok placed hN even]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => rfl, rfl⟩
  show s.pc + imm = _
  rw [pc, BitVec.add_assoc, ht]

/-- The `BUFFER_TOO_SMALL` end: `li a0, 1` and LEAVE. -/
theorem finSmall {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x1424) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t ([.fetch (base + ofN 0x1424) 2] ++ leaveAcc base 0x1426 sp) 14 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 1 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by imgS) (by decide) at_b4
  have u12 : u1.reg 2 = u.reg 2 := by rw [r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed g1.auth p1 (by imgS)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u12, spNow]) listed_leave at_cc at_ce canR
  refine ⟨t, (g1.done g).cast rfl rfl rfl, ?_, t2, ?_, ?_, ?_, by rw [tm, m1]⟩
  · rw [pt, m1]
  · intro k hk; rw [tk k hk, m1]
  · have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
    rw [tx 10 (by decide) ne, r1]; simp [CPU.reg]
  · intro x h2 h10 hs
    rw [tx x h2 hs, r1, if_neg h10]
    split
    · next z => subst z; simp [CPU.reg]
    · rfl

/-- The `SSZ_OK` end after the call: `size = cursor + 24`, `li a0, 0`, the jump and LEAVE. -/
theorem finOk {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x1418) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true)
    (canRc : m0.canRead (sp + -(ofN 144) + 0x20) 8 = true) {sz : Addr} (hsz : u.reg 20 = sz)
    (szA : (sz + 0x0).toNat % 8 = 0) (canW : m0.canWrite (sz + 0x0) 8 = true)
    (hsep : ∀ k, k < 11 → ∀ i, i < 8 → 8 ≤ (slot sp k + ofN i - (sz + 0x0)).toNat) :
    ∃ t, Done base u t ([.fetch (base + ofN 0x1418) 2, .read (sp + -(ofN 144) + 0x20) .double,
        .fetch (base + ofN 0x141a) 2, .fetch (base + ofN 0x141c) 4, .write (sz + 0x0) .double,
        .fetch (base + ofN 0x1420) 2, .fetch (base + ofN 0x1422) 2] ++ leaveAcc base 0x1426 sp) 18 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0 ∧
      (∀ x, x ≠ 2 → x ≠ 5 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧
      t.mem = u.mem.write64 (sz + 0x0) (u.mem.read64 (sp + -(ofN 144) + 0x20) + 0x18) := by
  have al : (sp + -(ofN 144) + 0x20).toNat % 8 = 0 := by bv_omega
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.ld 0 placed auth pc (by imgS) (by decide) at_a8
    (by rw [spNow]; exact al) (by rw [spNow]; exact canRc)
  obtain ⟨u2, g2, p2, r2, m2⟩ := Ssz.RISCV64.Ops.addi 0 placed g1.auth p1 (by imgS) (by decide) at_aa
  have u2_20 : u2.reg 20 = sz := by simp [r2, r1]; exact hsz
  obtain ⟨u3, g3, p3, r3, m3⟩ := Ssz.RISCV64.Ops.sd 0 placed g2.auth p2 (by imgS) (by decide) at_ac
    (by rw [u2_20]; exact szA) (by rw [u2_20]; exact canW)
  obtain ⟨u4, g4, p4, r4, m4⟩ := Ssz.RISCV64.Ops.addi 0 placed g3.auth p3 (by imgS) (by decide) at_b0
  obtain ⟨u5, g5, p5, r5, m5⟩ := jmp (T := 0x1426) placed g4.auth p4 (by imgS) (by decide) at_b2 (by decide)
  have u5_2 : u5.reg 2 = u.reg 2 := by simp [r5, r4, r3, r2, r1]
  have u5m : u5.mem = u.mem.write64 (sz + 0x0) (u.mem.read64 (sp + -(ofN 144) + 0x20) + 0x18) := by
    rw [m5, m4, m3, m2, m1, u2_20, r2, r1, spNow]; simp
  have hsl : ∀ k, k < 11 → u5.mem.read64 (slot sp k) = u.mem.read64 (slot sp k) := by
    intro k hk
    rw [u5m, show ∀ (M : Memory) (A V : Addr), M.write64 A V = Ssz.RISCV64.Mem.writes M [(A, V)] from
      fun _ _ _ => rfl, Ssz.RISCV64.Mem.writes_read64_outside]
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact hsep k hk i hi
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed g5.auth p5 (by imgS)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u5_2, spNow]) listed_leave at_cc at_ce canR
  refine ⟨t, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.done g).cast ?_ rfl rfl, ?_, t2, ?_, ?_, ?_, ?_⟩
  · rw [spNow]; simp; exact u2_20
  · rw [pt, hsl 0 (by omega)]
  · intro k hk; rw [tk k hk, hsl k hk]
  · have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
    rw [tx 10 (by decide) ne, r5, r4]; simp [CPU.reg]
  · intro x h2 h5 h10 hs
    rw [tx x h2 hs, r5, r4, if_neg h10, r3, r2, if_neg h5, r1, if_neg h5]
    by_cases z : x = 0
    · subst z; simp [CPU.reg]
    · rw [if_neg z, if_neg z, if_neg z]
  · rw [tm, u5m]

theorem r0_zero (u : CPU) : u.reg 0 = 0 := by simp [CPU.reg]

/-- `bnez a0, LEAVE` at 0x1416 with `a0 = 0`: falls through to the size store (0x1418). -/
theorem bneFall {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x1416) (h0 : u.reg 10 = 0) :
    ∃ t, Seg base m0 u 0 t 0 [.fetch (base + ofN 0x1416) 2] 1 [] ∧ t.pc = base + ofN 0x1418 ∧
      (∀ x, t.reg x = u.reg x) ∧ t.mem = u.mem := by
  have e : (Ssz.RISCV64.Op.base (.scalar ⟨.branch .ne 10 0 0x10, 2⟩)).accesses u = [.fetch u.pc 2] := rfl
  have g := Seg.plain (base := base) 0 auth (by
    rw [pc, Ssz.RISCV64.Ops.off_toNat base (by have := Ssz.RISCV64.Ops.span_small placed; omega)]; exact at_a6)
    (by rw [e, pc]; simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x1416) (w := 2) (by imgS) (by decide)]) rfl
  rw [e, pc] at g
  have st : (Ssz.RISCV64.Op.base (.scalar ⟨.branch .ne 10 0 0x10, 2⟩)).step u = u.advance 2 := by
    show (if Branch.taken .ne (u.reg 10) (u.reg 0) then _ else _) = _
    rw [h0, r0_zero, if_neg (by simp [Branch.taken])]
  refine ⟨_, g, ?_, fun x => ?_, ?_⟩
  · rw [st]; show u.pc + BitVec.ofNat 64 2 = _
    rw [pc, Ssz.RISCV64.Ops.pc_add]
  · rw [st] <;> rfl
  · rw [st] <;> rfl

/-- `bnez a0, LEAVE` at 0x1416 with `a0 ≠ 0`: jumps to LEAVE (0x1426). -/
theorem bneTaken {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x1416) (h0 : u.reg 10 ≠ 0) :
    ∃ t, Seg base m0 u 0 t 0 [.fetch (base + ofN 0x1416) 2] 1 [] ∧ t.pc = base + ofN 0x1426 ∧
      (∀ x, t.reg x = u.reg x) ∧ t.mem = u.mem := by
  have e : (Ssz.RISCV64.Op.base (.scalar ⟨.branch .ne 10 0 0x10, 2⟩)).accesses u = [.fetch u.pc 2] := rfl
  have g := Seg.plain (base := base) 0 auth (by
    rw [pc, Ssz.RISCV64.Ops.off_toNat base (by have := Ssz.RISCV64.Ops.span_small placed; omega)]; exact at_a6)
    (by rw [e, pc]; simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x1416) (w := 2) (by imgS) (by decide)]) rfl
  rw [e, pc] at g
  have st : (Ssz.RISCV64.Op.base (.scalar ⟨.branch .ne 10 0 0x10, 2⟩)).step u = { u with pc := u.pc + 0x10 } := by
    show (if Branch.taken .ne (u.reg 10) (u.reg 0) then _ else _) = _
    rw [r0_zero, if_pos (by simp [Branch.taken]; exact h0)]
  refine ⟨_, g, ?_, fun x => ?_, ?_⟩
  · rw [st]; show u.pc + 0x10 = _
    rw [pc, BitVec.add_assoc]; rfl
  · rw [st] <;> rfl
  · rw [st] <;> rfl

/-- The refusal end: LEAVE at 0x1426 with `a0` and the memory as they are. -/
theorem finLeave {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x1426) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (leaveAcc base 0x1426 sp) 13 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = u.reg 10 ∧
      (∀ x, x ≠ 2 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed auth pc (by imgS)
    (by decide) (by decide) (by decide) (by omega) spA spNow listed_leave at_cc at_ce canR
  refine ⟨t, g, pt, t2, tk, ?_, tx, tm⟩
  have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
  exact tx 10 (by decide) ne

end Ssz.RISCV64.ssz_serialize_size
