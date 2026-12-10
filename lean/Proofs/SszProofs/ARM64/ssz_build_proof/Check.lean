import SszProofs.ARM64.ssz_build_proof.Head
import SszProofs.ARM64.ssz_hash_tree_root.Tail
import SszProofs.ARM64.ssz_value_level.Mid

/-!
`ssz_build_proof`: the index checks and the size check (3444 to 3468) and the status
ends. `checks`: from the head to label 82 (index word 0, 4440), label 81 (index word 1,
4432), label 80 (`scratch.size` below the root node's `scratch`, 4424) or SETUP_CTX
(3472). `tail_status`: MOV X0, #imm; B 90f; LEAVE 96 (label 90 = 4476).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut FlagOut subFlags pc_next)
open Ssz.ARM64.ssz_hash_tree_root (EndOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `scratch.size`. -/
abbrev szW (s : State) : BitVec 64 := (m0 s).read64 (rS s + 0#64)
/-- The root node's `scratch` field. -/
abbrev needW (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 64#64)

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

/-- LEAVE 96 at label 90. -/
theorem tail_end {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 4476)
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 208) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (leaveTrace base 4476 (S0 s) 208) ∧
      EndOut s u f (u.readReg64 (x 0)) := by
  obtain ⟨w, sp, regs, r18, r0, mem⟩ := leave_ctx leave_code c pc al frameOut perm rfl
  exact ⟨_, w, ⟨sp, regs, r18, r0, mem, w.2⟩⟩

/-- A status label: MOV X0, #imm and B 90f, then LEAVE. -/
theorem tail_status {u : State} {o : Nat} {imm : BitVec 16} {off : BitVec 64}
    (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 o) (ho : HPlain o) (hb : HPlain (o + 4))
    (i0 : instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0)) (i1 : instrAt (o + 4) = some (.b off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 4476) (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 208) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f
      ([pev base o (S0 s), pev base (o + 4) (S0 s)] ++ leaveTrace base 4476 (S0 s) 208) ∧
      EndOut s u f (imm.zeroExtend 64) := by
  obtain ⟨u1, s1, c1, r1⟩ := hstep_movz (ret := s.readReg64 (x 30)) c pc ho i0 (by decide) (by decide)
  obtain ⟨u2, s2, c2, j2⟩ := hstep_b (ret := s.readReg64 (x 30)) (d := 4476) c1 r1.pc hb i1 hd
  obtain ⟨f, w, out⟩ := tail_end c2 j2.pc al frameOut perm
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, j2.mem, r1.mem], out.pc⟩⟩
  · have h := s1.walk (s2.walk w)
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u2.readReg64 (.gpr 0#5) = _
    rw [j2.regs, r1.val]

/-- An event of the checks. -/
def ChkEv (base : BitVec 64) (s : State) (ev : Event) : Prop :=
  (∃ o, ev = pev base o (S0 s)) ∨ ev = aev base 3456 (S0 s) false (rS s + 0#64) ∨
    ev = aev base 3460 (S0 s) false (nodeA s + 64#64)

/-- Where the checks go. -/
def ChkEnd (base : BitVec 64) (s v : State) : Prop :=
  (gW s = 0#64 ∧ v.pc = base + BitVec.ofNat 64 4440) ∨
  (gW s ≠ 0#64 ∧ gW s = 1#64 ∧ v.pc = base + BitVec.ofNat 64 4432) ∨
  (gW s ≠ 0#64 ∧ gW s ≠ 1#64 ∧ ConditionHolds .CC (subFlags (szW s) (needW s)) = true ∧
    v.pc = base + BitVec.ofNat 64 4424) ∨
  (gW s ≠ 0#64 ∧ gW s ≠ 1#64 ∧ ConditionHolds .CC (subFlags (szW s) (needW s)) = false ∧
    v.pc = base + BitVec.ofNat 64 3472)

theorem checks {u : State} (c : Ctx base sha (s0 s) F18 W u) (ho : HeadOut base s u)
    (okS : RdOk (s0 s) W (rS s + 0#64)) (okN : RdOk (s0 s) W (nodeA s + 64#64)) :
    ∃ v L, Seg base sha ret u v L ∧ Ctx base sha (s0 s) F18 W v ∧ v.mem = m0 s ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      L.length ≤ 7 ∧ (∀ ev ∈ L, ChkEv base s ev) ∧ ChkEnd base s v := by
  by_cases h0 : gW s = 0#64
  · obtain ⟨u1, s1, c1, j1⟩ := hstep_cbz_taken (ret := ret) (d := 4440) c ho.pc (by decide) i3444 (by decide)
      (by rw [ho.x24]; exact h0)
    refine ⟨u1, _, s1, c1, by rw [j1.mem, ho.mem], fun j _ _ => j1.regs j, by simp, ?_, Or.inl ⟨h0, j1.pc⟩⟩
    intro ev hev
    simp only [List.mem_singleton] at hev
    exact Or.inl ⟨_, hev⟩
  obtain ⟨u1, s1, c1, j1⟩ := hstep_cbz_next (ret := ret) c ho.pc (by decide) i3444 (by rw [ho.x24]; exact h0)
  obtain ⟨u2, s2, c2, f2⟩ := hstep_cmpi (ret := ret) c1 j1.pc (by decide) i3448
  have x24 : u1.readReg64 (.gpr 24#5) = gW s := by rw [j1.regs, ho.x24]
  have m2 : u2.mem = m0 s := by rw [f2.mem, j1.mem, ho.mem]
  by_cases h1 : gW s = 1#64
  · obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_taken (ret := ret) (d := 4432) c2 f2.pc (by decide) i3452 (by decide)
      (by rw [f2.pstate, Ssz.ARM64.ssz_value_level.eq_iff, x24, h1]; rfl)
    have h := s1.trans (s2.trans s3)
    refine ⟨u3, _, h, c3, by rw [j3.mem, m2], fun j _ _ => by rw [j3.regs, f2.regs, j1.regs], by simp, ?_,
      Or.inr (Or.inl ⟨h0, h1, j3.pc⟩)⟩
    intro ev hev
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_next (ret := ret) c2 f2.pc (by decide) i3452
    (by rw [f2.pstate, Ssz.ARM64.ssz_value_level.eq_iff, x24]; exact decide_eq_false (by
      intro h; exact h1 (by rw [h]; rfl)))
  have x23 : u3.readReg64 (.gpr 23#5) = rS s := by rw [j3.regs, f2.regs, j1.regs, ho.x23]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ld (ret := ret) c3 j3.pc (by decide) i3456 (by decide) (by decide) x23 okS
  have x25 : u4.readReg64 (.gpr 25#5) = nodeA s := by rw [r4.other _ (by decide), j3.regs, f2.regs, j1.regs, ho.x25]
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ld (ret := ret) c4 r4.pc (by decide) i3460 (by decide) (by decide) x25 okN
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret) c5 r5.pc (by decide) i3464
  have fl : u6.pstate = subFlags (szW s) (needW s) := by rw [f6.pstate, r5.other _ (by decide), r4.val, r5.val]
  have m6 : u6.mem = m0 s := by rw [f6.mem, r5.mem, r4.mem, j3.mem, m2]
  have g6 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h9 h10
    rw [f6.regs, r5.other _ h10, r4.other _ h9, j3.regs, f2.regs, j1.regs]
  have hev : ∀ L, (L = [pev base 3444 (S0 s), pev base 3448 (S0 s), pev base 3452 (S0 s),
      aev base 3456 (S0 s) false (rS s + 0#64), aev base 3460 (S0 s) false (nodeA s + 64#64),
      pev base 3464 (S0 s), pev base 3468 (S0 s)]) → ∀ ev ∈ L, ChkEv base s ev := by
    rintro L rfl ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  by_cases hc : ConditionHolds .CC (subFlags (szW s) (needW s)) = true
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret) (d := 4424) c6 f6.pc (by decide) i3468 (by decide)
      (by rw [fl]; exact hc)
    have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
    simp only [List.cons_append, List.nil_append] at h
    refine ⟨u7, _, h, c7, by rw [j7.mem, m6], fun j h9 h10 => by rw [j7.regs, g6 j h9 h10], by simp,
      hev _ rfl, Or.inr (Or.inr (Or.inl ⟨h0, h1, hc, j7.pc⟩))⟩
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret) c6 f6.pc (by decide) i3468
      (by rw [fl]; simpa using hc)
    have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
    simp only [List.cons_append, List.nil_append] at h
    refine ⟨u7, _, h, c7, by rw [j7.mem, m6], fun j h9 h10 => by rw [j7.regs, g6 j h9 h10], by simp,
      hev _ rfl, Or.inr (Or.inr (Or.inr ⟨h0, h1, by simpa using hc, j7.pc⟩))⟩

end Ssz.ARM64.ssz_build_proof
