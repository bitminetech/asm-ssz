import SszProofs.ARM64.ssz_progressive_root.Base

/-!
`ssz_progressive_root` from its entry to the `b.hs` on `lo >= count` (1984): ENTER 48,
X19 := ctx, X20 := level, X21 := `range.lo`, X22 := `range.depth`, X23 := work,
X24 := out, X25 := `range.depth`, X26 := `level.count`, the flags of `cmp x21, x26`.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The entry registers. -/
abbrev rC (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rL (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rR (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rK (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)
abbrev rO (s : State) : BitVec 64 := s.readReg64 (.gpr 4#5)

/-- Nothing written yet. -/
abbrev W0 (s : State) : BitVec 64 → Prop := Ws s (fun _ => False) 0

/-- The events from ENTER's end to the `b.hs`. -/
def headTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 1948 (S0 s), pev base 1952 (S0 s), aev base 1956 (S0 s) false (rR s + 0#64),
   aev base 1960 (S0 s) false (rR s + 8#64), pev base 1964 (S0 s), pev base 1968 (S0 s), pev base 1972 (S0 s),
   aev base 1976 (S0 s) false (rL s + 8#64), pev base 1980 (S0 s)]

/-- The state at the `b.hs`. -/
structure HeadOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 1984
  mem : u.mem = (s0 s).mem
  sp : u.sp = S0 s
  x26 : u.readReg64 (.gpr 26#5) = (s0 s).mem.read64 (rL s + 8#64)
  x19 : u.readReg64 (.gpr 19#5) = rC s
  x20 : u.readReg64 (.gpr 20#5) = rL s
  x21 : u.readReg64 (.gpr 21#5) = (s0 s).mem.read64 (rR s + 0#64)
  x22 : u.readReg64 (.gpr 22#5) = (s0 s).mem.read64 (rR s + 8#64)
  x23 : u.readReg64 (.gpr 23#5) = rK s
  x24 : u.readReg64 (.gpr 24#5) = rO s
  x25 : u.readReg64 (.gpr 25#5) = (s0 s).mem.read64 (rR s + 8#64)
  pstate : u.pstate = subFlags ((s0 s).mem.read64 (rR s + 0#64)) ((s0 s).mem.read64 (rL s + 8#64))

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem pre (c : Ctx base sha (s0 s) F18 W (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 1948)
    (okLo : RdOk (s0 s) W (rR s + 0#64)) (okDp : RdOk (s0 s) W (rR s + 8#64)) (okC : RdOk (s0 s) W (rL s + 8#64)) :
    ∃ u, Seg base sha ret (s0 s) u (headTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧ HeadOut base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i1948 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i1952 (by decide) (by decide)
  have x2 : u2.readReg64 (.gpr 2#5) = rR s := by
    rw [r2.other _ (by decide), r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 r2.pc (by decide) i1956 (by decide) (by decide) x2 okLo
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i1960 (by decide) (by decide)
    (by rw [r3.other _ (by decide), x2]) okDp
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c4 r4.pc (by decide) i1964 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret) c5 r5.pc (by decide) i1968 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_mov (ret := ret) c6 r6.pc (by decide) i1972 (by decide) (by decide)
  have x20 : u7.readReg64 (.gpr 20#5) = rL s := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), r2.val, r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c7 r7.pc (by decide) i1976 (by decide) (by decide) x20 okC
  obtain ⟨u9, s9, c9, r9⟩ := step_cmp (ret := ret) c8 r8.pc (by decide) i1980
  have x21 : u8.readReg64 (.gpr 21#5) = (s0 s).mem.read64 (rR s + 0#64) := by
    rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.val]
  have x22 : u8.readReg64 (.gpr 22#5) = (s0 s).mem.read64 (rR s + 8#64) := by
    rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]
  refine ⟨u9, ?_, c9, ⟨r9.pc, ?_, c9.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))
    simp only [headTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [r9.regs, r8.val]
  · rw [r9.regs, r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val, ne _ (by decide)]
  · rw [r9.regs, r8.other _ (by decide), x20]
  · rw [r9.regs, x21]
  · rw [r9.regs, x22]
  · rw [r9.regs, r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val, r4.other _ (by decide),
      r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), ne _ (by decide)]
  · rw [r9.regs, r8.other _ (by decide), r7.other _ (by decide), r6.val, r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), ne _ (by decide)]
  · rw [r9.regs, r8.other _ (by decide), r7.val, r6.other _ (by decide), r5.other _ (by decide), r4.val]
  · rw [r9.pstate, x21, r8.val]

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem rL_add (A : Adm e m a) (k : Nat) : rL e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.level + k) := by
  show e.state.readReg64 (.gpr 1#5) + _ = _
  rw [reg1 A, ← BitVec.ofNat_add]

theorem rR_add (A : Adm e m a) (k : Nat) : rR e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.range + k) := by
  show e.state.readReg64 (.gpr 2#5) + _ = _
  rw [reg2 A, ← BitVec.ofNat_add]

theorem level_fit (he : ProgressiveRoot.entry m a) : a.level + 96 ≤ 2 ^ 64 := by
  have := he.2.2.2.1; unfold Fits levelSize at this; exact this

theorem range_fit (he : ProgressiveRoot.entry m a) : a.range + 16 ≤ 2 ^ 64 := by
  have := he.2.2.2.2.2.1; unfold Fits at this; exact this

theorem w0_stack (he : ProgressiveRoot.entry m a) (A : Adm e m a) {p : BitVec 64} (hw : W0 e.state p) : stack e p := by
  rcases hw with hf | ⟨h1, h2⟩ | hw
  · exact hf.elim
  · rw [stack_iff A]; have := S0_toNat (room he A).1; omega
  · exact local_stack he A hw

/-- `RdOk` after ENTER of 8 readable contract bytes, nothing written. -/
theorem rdok_w0 (he : ProgressiveRoot.entry m a) (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → ProgressiveRoot.readable m a p) :
    RdOk (s0 e.state) (W0 e.state) (BitVec.ofNat 64 N) :=
  rdok0 A hN h fun p hp hw => notStack A (Or.inl (h p hp)) (w0_stack he A hw)

end

end Ssz.ARM64.ssz_progressive_root
