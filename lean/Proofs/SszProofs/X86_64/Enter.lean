import SszProofs.X86_64.Block

/-! The ENTER frame macro: six pushes of RBX, RBP, R12-R15, then
`sub $(locals + 8), %rsp`. The pushes land in the 48 bytes below the entry
RSP; the run leaves every other register and byte unchanged. -/
namespace Ssz.X86_64
open X86

def savedRegs : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Memory after the six pushes from entry stack pointer `sp`. -/
def pushMem (m : Mem) (sp : Val) (s : Cpu) : Mem :=
  ((((((m.writeSize .q (sp - 8) (s.regs.get .rbx)).writeSize .q (sp - 16) (s.regs.get .rbp)).writeSize .q
    (sp - 24) (s.regs.get .r12)).writeSize .q (sp - 32) (s.regs.get .r13)).writeSize .q
    (sp - 40) (s.regs.get .r14)).writeSize .q (sp - 48) (s.regs.get .r15))

def enterCode (frame : Val) (subLen : Nat) : List Instr := [
  ⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩,
  ⟨.push .q (.reg .r13), 2⟩, ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
  ⟨.bin .sub .q (.reg .rsp) (.imm frame), subLen⟩]

/-- One `push` of a register other than RSP. -/
theorem push_facts (s : Cpu) (live : s.ms = none) (g : GPR) (len : Nat) (hg : g ≠ .rsp) :
    (X86.step ⟨.push .q (.reg g), len⟩ s).ms = none ∧
    (X86.step ⟨.push .q (.reg g), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.push .q (.reg g), len⟩ s).regs.get .rsp = s.regs.get .rsp - 8 ∧
    (∀ q, q ≠ .rsp → (X86.step ⟨.push .q (.reg g), len⟩ s).regs.get q = s.regs.get q) ∧
    (X86.step ⟨.push .q (.reg g), len⟩ s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8) (s.regs.get g) := by
  rw [push_step s live]
  exact ⟨live, rfl, by simp, fun q hq => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)], rfl⟩

theorem sub_facts (s : Cpu) (live : s.ms = none) (imm : Val) (len : Nat) :
    (X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s).ms = none ∧
    (X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s).regs.get .rsp = s.regs.get .rsp - imm ∧
    (∀ q, q ≠ .rsp → (X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s).regs.get q = s.regs.get q) ∧
    (X86.step ⟨.bin .sub .q (.reg .rsp) (.imm imm), len⟩ s).mem = s.mem := by
  rw [subRsp_step s live]
  exact ⟨live, rfl, by simp, fun q hq => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)], rfl⟩

theorem pc_next {base pc : Val} {o j : Nat} (h : pc = base + BitVec.ofNat 64 (o + j)) (len : Nat) :
    pc + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (o + (j + len)) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-- The ENTER block of routine `r` at offset 0 runs to offset `10 + subLen`. -/
theorem enter_run (link : Link) (r : Routine) (member : r ∈ routines) (s : Cpu) (frame : Val) (subLen : Nat)
    (live : s.ms = none) (text : TextLoaded link s.mem)
    (pc : s.rip = link.base + BitVec.ofNat 64 (r.offset + 0)) (small : r.offset + 10 + subLen < 2 ^ 64)
    (found : ∀ j, j ≤ 10 → routineAt (r.offset + j) = some r)
    (decoded : ∀ j i, (j, i) ∈ [(0, (⟨.push .q (.reg .rbx), 1⟩ : Instr)), (1, ⟨.push .q (.reg .rbp), 1⟩),
      (2, ⟨.push .q (.reg .r12), 2⟩), (4, ⟨.push .q (.reg .r13), 2⟩), (6, ⟨.push .q (.reg .r14), 2⟩),
      (8, ⟨.push .q (.reg .r15), 2⟩), (10, ⟨.bin .sub .q (.reg .rsp) (.imm frame), subLen⟩)] →
      instrAt link r j = some i)
    (fits : 10 + subLen ≤ r.bytes.size)
    (apart : ∀ k, 1 ≤ k → k ≤ 6 → TextApart link (s.regs.get .rsp - BitVec.ofNat 64 (8 * k))) :
    ∃ trace t, Run link s trace t ∧ trace.length = 7 ∧ t.ms = none ∧
      t.rip = link.base + BitVec.ofNat 64 (r.offset + (10 + subLen)) ∧
      t.regs.get .rsp = s.regs.get .rsp - 48 - frame ∧
      (∀ g, g ≠ .rsp → t.regs.get g = s.regs.get g) ∧
      t.mem = pushMem s.mem (s.regs.get .rsp) s := by
  have ap (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) (x : Val) (hx : x = s.regs.get .rsp - BitVec.ofNat 64 (8 * k)) :
      TextApart link x := hx ▸ apart k lo hi
  obtain ⟨l1, p1, r1, g1, m1⟩ := push_facts s live .rbx 1 (by decide)
  generalize h1 : X86.step ⟨.push .q (.reg .rbx), 1⟩ s = s1 at l1 p1 r1 g1 m1
  obtain ⟨l2, p2, r2, g2, m2⟩ := push_facts s1 l1 .rbp 1 (by decide)
  generalize h2 : X86.step ⟨.push .q (.reg .rbp), 1⟩ s1 = s2 at l2 p2 r2 g2 m2
  obtain ⟨l3, p3, r3, g3, m3⟩ := push_facts s2 l2 .r12 2 (by decide)
  generalize h3 : X86.step ⟨.push .q (.reg .r12), 2⟩ s2 = s3 at l3 p3 r3 g3 m3
  obtain ⟨l4, p4, r4, g4, m4⟩ := push_facts s3 l3 .r13 2 (by decide)
  generalize h4 : X86.step ⟨.push .q (.reg .r13), 2⟩ s3 = s4 at l4 p4 r4 g4 m4
  obtain ⟨l5, p5, r5, g5, m5⟩ := push_facts s4 l4 .r14 2 (by decide)
  generalize h5 : X86.step ⟨.push .q (.reg .r14), 2⟩ s4 = s5 at l5 p5 r5 g5 m5
  obtain ⟨l6, p6, r6, g6, m6⟩ := push_facts s5 l5 .r15 2 (by decide)
  generalize h6 : X86.step ⟨.push .q (.reg .r15), 2⟩ s5 = s6 at l6 p6 r6 g6 m6
  obtain ⟨l7, p7, r7, g7, m7⟩ := sub_facts s6 l6 frame subLen
  generalize h7 : X86.step ⟨.bin .sub .q (.reg .rsp) (.imm frame), subLen⟩ s6 = s7 at l7 p7 r7 g7 m7
  have q1 := p1.trans (pc_next pc 1)
  have q2 := p2.trans (pc_next q1 1)
  have q3 := p3.trans (pc_next q2 2)
  have q4 := p4.trans (pc_next q3 2)
  have q5 := p5.trans (pc_next q4 2)
  have q6 := p6.trans (pc_next q5 2)
  have q7 := p7.trans (pc_next q6 subLen)
  have sp1 : s1.regs.get .rsp = s.regs.get .rsp - 8 := r1
  have sp2 : s2.regs.get .rsp = s.regs.get .rsp - 16 := by rw [r2, sp1]; first | rfl | (rw [BitVec.sub_sub]; rfl)
  have sp3 : s3.regs.get .rsp = s.regs.get .rsp - 24 := by rw [r3, sp2]; first | rfl | (rw [BitVec.sub_sub]; rfl)
  have sp4 : s4.regs.get .rsp = s.regs.get .rsp - 32 := by rw [r4, sp3]; first | rfl | (rw [BitVec.sub_sub]; rfl)
  have sp5 : s5.regs.get .rsp = s.regs.get .rsp - 40 := by rw [r5, sp4]; first | rfl | (rw [BitVec.sub_sub]; rfl)
  have sp6 : s6.regs.get .rsp = s.regs.get .rsp - 48 := by rw [r6, sp5, BitVec.sub_sub]; rfl
  have t1 : TextLoaded link s1.mem := by rw [m1]; exact text.store (ap 1 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have t2 : TextLoaded link s2.mem := by rw [m2, sp1]; exact t1.store (ap 2 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have t3 : TextLoaded link s3.mem := by rw [m3, sp2]; exact t2.store (ap 3 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have t4 : TextLoaded link s4.mem := by rw [m4, sp3]; exact t3.store (ap 4 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have t5 : TextLoaded link s5.mem := by rw [m5, sp4]; exact t4.store (ap 5 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have t6 : TextLoaded link s6.mem := by rw [m6, sp5]; exact t5.store (ap 6 (by omega) (by omega) _ (by first | rfl | (rw [BitVec.sub_sub]; rfl)))
  have k7 : BlockOk link r 10 [⟨.bin .sub .q (.reg .rsp) (.imm frame), subLen⟩] s6 :=
    ⟨l6, t6, q6, by omega, found 10 (by omega), decoded _ _ (by simp), by dsimp only; omega, trivial⟩
  have k6 : BlockOk link r 8 [⟨.push .q (.reg .r15), 2⟩, ⟨.bin .sub .q (.reg .rsp) (.imm frame), subLen⟩] s5 :=
    ⟨l5, t5, q5, by omega, found 8 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h6]; exact k7⟩
  have k5 : BlockOk link r 6 ((enterCode frame subLen).drop 4) s4 :=
    ⟨l4, t4, q4, by omega, found 6 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h5]; exact k6⟩
  have k4 : BlockOk link r 4 ((enterCode frame subLen).drop 3) s3 :=
    ⟨l3, t3, q3, by omega, found 4 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h4]; exact k5⟩
  have k3 : BlockOk link r 2 ((enterCode frame subLen).drop 2) s2 :=
    ⟨l2, t2, q2, by omega, found 2 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h3]; exact k4⟩
  have k2 : BlockOk link r 1 ((enterCode frame subLen).drop 1) s1 :=
    ⟨l1, t1, q1, by omega, found 1 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h2]; exact k3⟩
  have ok : BlockOk link r 0 (enterCode frame subLen) s :=
    ⟨live, text, pc, by omega, found 0 (by omega), decoded _ _ (by simp), by dsimp only; omega, by rw [h1]; exact k2⟩
  obtain ⟨trace, run, len⟩ := run_block link r member _ 0 s ok
  have final : runBlock (enterCode frame subLen) s = s7 := by
    simp only [runBlock, enterCode, List.foldl, h1, h2, h3, h4, h5, h6, h7]
  rw [final] at run
  refine ⟨trace, s7, run, len, l7, q7, by rw [r7, sp6], ?_, ?_⟩
  · intro g hg
    rw [g7 g hg, g6 g hg, g5 g hg, g4 g hg, g3 g hg, g2 g hg, g1 g hg]
  · rw [m7, m6, m5, m4, m3, m2, m1, sp5, sp4, sp3, sp2, sp1, g1 .rbp (by decide),
      g2 .r12 (by decide), g1 .r12 (by decide), g3 .r13 (by decide), g2 .r13 (by decide), g1 .r13 (by decide),
      g4 .r14 (by decide), g3 .r14 (by decide), g2 .r14 (by decide), g1 .r14 (by decide),
      g5 .r15 (by decide), g4 .r15 (by decide), g3 .r15 (by decide), g2 .r15 (by decide), g1 .r15 (by decide)]
    simp only [pushMem, BitVec.sub_sub]
    rw [show (8 : Val) + 8 = 16 from rfl, show (16 : Val) + 8 = 24 from rfl, show (24 : Val) + 8 = 32 from rfl,
      show (32 : Val) + 8 = 40 from rfl, show (40 : Val) + 8 = 48 from rfl]

end Ssz.X86_64
