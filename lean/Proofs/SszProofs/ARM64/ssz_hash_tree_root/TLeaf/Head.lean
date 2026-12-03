import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Facts
import SszProofs.ARM64.MerkleRecStep4

/-!
`ssz_level_leaf` from its entry to the CBNZ on `level.mode` (5588): ENTER 0, X19 to
X23 := ctx, level, index, work, out, and X9 := `level.mode`.
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The entry registers. -/
abbrev rC (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rL (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rI (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rK (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)
abbrev rO (s : State) : BitVec 64 := s.readReg64 (.gpr 4#5)

/-- Nothing written yet: the empty set of bytes. -/
abbrev W0 (s : State) : BitVec 64 → Prop := Wl s (fun _ => False) 0

/-- The events from ENTER's end to the CBNZ. -/
def headTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 5564 (S0 s), pev base 5568 (S0 s), pev base 5572 (S0 s), pev base 5576 (S0 s), pev base 5580 (S0 s),
   aev base 5584 (S0 s) false (rL s + 0#64)]

/-- The state at the CBNZ. -/
structure HeadOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 5588
  mem : u.mem = (s0 s).mem
  sp : u.sp = S0 s
  x9 : u.readReg64 (.gpr 9#5) = (s0 s).mem.read64 (rL s + 0#64)
  x19 : u.readReg64 (.gpr 19#5) = rC s
  x20 : u.readReg64 (.gpr 20#5) = rL s
  x21 : u.readReg64 (.gpr 21#5) = rI s
  x22 : u.readReg64 (.gpr 22#5) = rK s
  x23 : u.readReg64 (.gpr 23#5) = rO s
  pstate : u.pstate = (s0 s).pstate

variable {base sha ret : BitVec 64} {s : State} {Wc : BitVec 64 → Prop} {B : Nat}

theorem pre (c : Ctx base sha (s0 s) F18 (Wl s Wc B) (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 5564)
    (okM : RdOk (s0 s) (Wl s Wc B) (rL s + 0#64)) :
    ∃ u, Seg base sha ret (s0 s) u (headTr base s) ∧ Ctx base sha (s0 s) F18 (Wl s Wc B) u ∧ HeadOut base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i5564 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i5568 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i5572 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret) c3 r3.pc (by decide) i5576 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c4 r4.pc (by decide) i5580 (by decide) (by decide)
  have x20 : u5.readReg64 (.gpr 20#5) = rL s := by
    rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide),
      ne _ (by decide)]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 r5.pc (by decide) i5584 (by decide) (by decide) x20 okM
  refine ⟨u6, ?_, c6, ⟨r6.pc, ?_, c6.sp, r6.val, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    simp only [headTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.other _ (by decide), r1.val, ne _ (by decide)]
  · rw [r6.other _ (by decide), x20]
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val, r2.other _ (by decide),
      r1.other _ (by decide), ne _ (by decide)]
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.val, r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide), ne _ (by decide)]
  · rw [r6.other _ (by decide), r5.val, r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide), ne _ (by decide)]
  · rw [r6.pstate, r5.pstate, r4.pstate, r3.pstate, r2.pstate, r1.pstate]

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem rL_add (A : Adm e m a) (k : Nat) :
    rL e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.level + k) := by
  show e.state.readReg64 (.gpr 1#5) + _ = _
  rw [reg1 A, ← BitVec.ofNat_add]

theorem level_fit (he : LevelLeaf.entry m a) : a.level + 96 ≤ 2 ^ 64 := by
  have := he.2.2.2.1; unfold Fits levelSize at this; exact this

/-- A `Level` doubleword `k` (below the walk fields) is not in `Wall`. -/
theorem level_notW (he : LevelLeaf.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    ∀ p, Ssz.Layout.Within (a.level + k) 8 p → ¬Wall e m a p := by
  obtain ⟨_, _, _, hLF, _, _, _, hW, _, hOL, _, _, hSL, _⟩ := id he
  intro p hp hw
  have hl : Ssz.Layout.Within a.level levelSize p := by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega
  have ns : ¬stack e p := notStack A (Or.inl (Or.inr (Or.inl hl)))
  rcases hw with hw | ⟨h1', h2'⟩
  · unfold Ssz.Layout.Within at hp hl
    unfold levelSize at hOL hSL
    rcases hw with hw | ⟨hmode, hw⟩ | hw | hw
    · unfold Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at hOL; omega
    · obtain ⟨_, _, hWL, _⟩ := hW hmode
      unfold Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at hWL; unfold levelSize at hWL; omega
    · unfold walkBytes Ssz.Layout.Within at hw; omega
    · obtain ⟨_, _, hs, _⟩ := hSL
      unfold shaInput Ssz.Layout.Within at hw; unfold Ssz.Layout.Apart at hs; omega
  · exact ns (by rw [stack_iff A]; have := S0_toNat (room he A).1; omega)

theorem level_rd (he : LevelLeaf.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    RdOk (s0 e.state) (Wall e m a) (BitVec.ofNat 64 (a.level + k)) := by
  have hF := level_fit he
  exact rdok0 A (by omega) (fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))) (level_notW he A hk)

theorem level_val (he : LevelLeaf.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 96) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 (a.level + k)) = BitVec.ofNat 64 (u64At m (a.level + k)) := by
  have hF := level_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem w0_empty {s : State} (h : 96 ≤ s.sp.toNat) (p : BitVec 64) : ¬W0 s p := by
  rintro (hf | ⟨h1, h2⟩)
  · exact hf
  · have := S0_toNat h; omega

end

end Ssz.ARM64.ssz_level_leaf.T
