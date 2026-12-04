import SszProofs.ARM64.ssz_get_generalized_index.Iter

/-!
The loop of `ssz_get_generalized_index` (`loop_lands`), the block `90:` with
its store, and the refusal exits, ending in the RET to the caller.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {C : Ctx} {r : BitVec 5 → BitVec 64} {p : PState} {s : State}

/-- The loop from `1:`, while `fuel` passes suffice. -/
theorem loop_lands {K : Kc} {rd : BitVec 64 → BitVec 64} (L : Linked C.base C.sha C.mem) :
    ∀ (fuel : Nat) {r : BitVec 5 → BitVec 64} {p : PState} {s : State} {l : Lp},
      St C 6760 r p s → Live r l → KOk r K → RdOk C rd (loop K rd fuel l).1 →
      (∀ o, (loop K rd fuel l).2 ≠ .fail o ∨ o ≠ 0) → Lands C r s (loop K rd fuel l)
  | 0, _, _, _, _, _, _, _, _, nz => by
    exact absurd rfl ((nz 0).resolve_right (by decide))
  | fuel + 1, r, p, s, l, h, hl, hk, ok, nz => by
    unfold loop at ok nz ⊢
    have okI : RdOk C rd (iter K rd l).1 := by
      intro a ha
      apply ok a
      split
      · rename_i e l' he
        rw [he] at ha
        simp only [pre, loads, List.filterMap_append, List.mem_append]
        exact Or.inl ha
      · exact ha
    have it := iter_lands h L hl hk okI
    split
    · rename_i e l' he
      rw [he] at it ok nz
      obtain ⟨t, r', p', g, k, h', hl'⟩ := it
      exact Lands.pre g k (loop_lands L fuel h' hl' (hk.keep k) ok.right nz)
    · rename_i res hres
      exact it

/-- The RET to the caller. -/
theorem ret_walk (h : St C o r p s) (c : Code o (.ret (.gpr 30#5))) (L : Linked C.base C.sha C.mem)
    (hr : r 30#5 = C.ret) :
    Walk C.base C.sha C.ret s ((program C.base C.sha).evalInst (.ret (.gpr 30#5)) s) [pl C o] := by
  have fetched : (program C.base C.sha).fetchMem s.mem s.pc = some (.ret (.gpr 30#5)) := by
    rw [h.pc]
    exact loaded_fetch_of_fetch (by rw [h.mem]; exact L.library)
      ((fetch_plain C.base C.sha o c.aligned c.inText c.plain).trans c.decoded)
  have ev := h.event (.ret (.gpr 30#5)) [] rfl (fun _ => nofun)
  rw [show pl C o = mkEvent C.sha (.ret (.gpr 30#5)) s from ev.symm]
  refine Walk.last h.running fetched rfl ?_ ?_
  · rw [exec_ret, setPC_pc, h.read 30#5 (by decide), hr]
  · rw [exec_ret, setPC_status]; exact h.running

/-- A refusal exit: `mov x0, #code; ret`. -/
theorem exit_walk {o : Nat} {imm : BitVec 16} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c1 : Code o (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0)) (c2 : Code (o + 4) (.ret (.gpr 30#5)))
    (hr : r 30#5 = C.ret) :
    ∃ t, Walk C.base C.sha C.ret s t (evs C (Ps [o, o + 4])) ∧ t.mem = C.mem ∧ t.sp = C.sp ∧
      t.readReg64 (.gpr 0#5) = imm.zeroExtend 64 ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 31#5 → t.readReg64 (.gpr j) = r j) := by
  obtain ⟨t1, g1, h1⟩ := step_movz h L c1 (by decide)
  refine ⟨_, g1.walk (ret_walk h1 c2 L (by rv; exact hr)), ?_, ?_, ?_, ?_⟩
  · rw [exec_ret, setPC_mem]; exact h1.mem
  · rw [exec_ret, setPC_sp]; exact h1.sp
  · rw [exec_ret, setPC_read, h1.read 0#5 (by decide)]; rv
  · intro j h0 h31
    rw [exec_ret, setPC_read, h1.read j h31]
    simp only [upd, h0, ite_false]

theorem step_str {o : Nat} (h : St C o r p s) (L : Linked C.base C.sha C.mem)
    (c : Code o (.str .X64 (.gpr 15#5) (.Offset (.gpr 2#5) 0#64))) (perm : C.mem.canWrite (r 2#5) 8 = true) :
    ∃ u, Seg C.base C.sha C.ret s u [ev C o [⟨true, r 2#5, 8⟩]] ∧
      St { C with mem := C.mem.write64 (r 2#5) (r 15#5) } (o + 4) r p u := by
  have r2 := h.read 2#5 (by decide)
  have r15 := h.read 15#5 (by decide)
  have g := h.seg L c rfl
  rw [h.event _ [⟨true, r 2#5, 8⟩] (by simp only [dataAccesses, evalAddrMode, r2, BitVec.add_zero, MemWidth.bytes])
    (fun _ e => by cases e)] at g
  refine ⟨_, g, ?_⟩
  have perm' : s.mem.canWrite (s.readReg64 (.gpr 2#5) + 0#64) 8 = true := by
    rw [r2, BitVec.add_zero, h.mem]; exact perm
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, MemWidth.bytes, perm', Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false]
  rw [r2, r15, BitVec.add_zero, h.mem]
  exact
    { running := h.running
      pc := by simp only [advance_pc, setMem_pc]; rw [h.pc, pc_next]
      mem := by simp only [advance_mem, setMem_mem, Memory.writeSized]
      sp := by simp only [advance_sp, setMem_sp]; exact h.sp
      regs := h.regs
      flags := h.flags }

/-- The prologue: from the entry to `1:`. -/
theorem pro_lands (h : St C 6704 r p s) (L : Linked C.base C.sha C.mem) {rd : BitVec 64 → BitVec 64}
    (ok : RdOk C rd (proEvs (r 0#5) (r 1#5))) :
    ∃ t r' p', Seg C.base C.sha C.ret s t (evs C (proEvs (r 0#5) (r 1#5))) ∧ St C 6760 r' p' t ∧
      Keeps [1, 3, 9, 10, 11, 12, 13, 14, 15] r r' ∧ Live r' (proL rd (r 0#5)) ∧ KOk r' (proK rd (r 0#5) (r 1#5)) := by
  have a8 := ok.at 6704 (r 0#5 + 8#64) (by simp [proEvs, R])
  have a24 := ok.at 6712 (r 0#5 + 24#64) (by simp [proEvs, R])
  have a40 := ok.at 6720 (r 0#5 + 40#64) (by simp [proEvs, R])
  have b8 := ok.at 6732 (r 1#5 + 8#64) (by simp [proEvs, R])
  have b16 := ok.at 6740 (r 1#5 + 16#64) (by simp [proEvs, R])
  obtain ⟨t1, g1, h1⟩ := step_ldrOff h L c6704 (by decide) (by decide) a8.2
  obtain ⟨t2, g2, h2⟩ := step_addReg h1 L c6708 (by decide) (by decide) (by decide)
  obtain ⟨t3, g3, h3⟩ := step_ldrOff h2 L c6712 (by decide) (by decide) (by rv; exact a24.2)
  rva at g3 h3
  obtain ⟨t4, g4, h4⟩ := step_addReg h3 L c6716 (by decide) (by decide) (by decide)
  obtain ⟨t5, g5, h5⟩ := step_ldrOff h4 L c6720 (by decide) (by decide) (by rv; exact a40.2)
  rva at g5 h5
  obtain ⟨t6, g6, h6⟩ := step_movz h5 L c6724 (by decide)
  obtain ⟨t7, g7, h7⟩ := step_madd h6 L c6728 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t8, g8, h8⟩ := step_ldrOff h7 L c6732 (by decide) (by decide) (by rv; exact b8.2)
  rva at g8 h8
  obtain ⟨t9, g9, h9⟩ := step_addReg h8 L c6736 (by decide) (by decide) (by decide)
  obtain ⟨t10, g10, h10⟩ := step_ldrOff h9 L c6740 (by decide) (by decide) (by rv; exact b16.2)
  rva at g10 h10
  obtain ⟨t11, g11, h11⟩ := step_movz h10 L c6744 (by decide)
  obtain ⟨t12, g12, h12⟩ := step_movz h11 L c6748 (by decide)
  obtain ⟨t13, g13, h13⟩ := step_movz h12 L c6752 (by decide)
  obtain ⟨t14, g14, h14⟩ := step_movz h13 L c6756 (by decide)
  obtain ⟨r', h14, er⟩ := h14.gen
  refine ⟨t14, r', _, ?_, h14, ?_, ?_, ?_⟩
  · exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans
      (g10.trans (g11.trans (g12.trans (g13.trans g14))))))))))))
  · rw [er]
    exact (((((((((((((((Keeps.refl _ r).upd 9#5 (by decide) _).upd 9#5 (by decide) _).upd 10#5 (by decide) _).upd
      10#5 (by decide) _).upd 11#5 (by decide) _).upd 12#5 (by decide) _).upd 11#5 (by decide) _).upd 12#5
      (by decide) _).upd 12#5 (by decide) _).upd 13#5 (by decide) _).upd 14#5 (by decide) _).upd 15#5
      (by decide) _).upd 3#5 (by decide) _).upd 1#5 (by decide) _)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [er] <;> rv
    all_goals simp only [proL, ← a8.1, ← a40.1, imm16_ext 0 (by decide), imm16_ext 1 (by decide),
      imm16_ext 72 (by decide), Nat.zero_mod, BitVec.shiftLeft_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [er] <;> rv
    all_goals simp only [proK, ← a8.1, ← a24.1, ← b8.1, ← b16.1, Nat.zero_mod, BitVec.shiftLeft_zero]

/-- `90:` (offset 7124): the overflow test, the store of the index, the return. -/
theorem done_walk (h : St C 7124 r p s) (L : Linked C.base C.sha C.mem) (hr : r 30#5 = C.ret)
    (perm : C.mem.canWrite (r 2#5) 8 = true) :
    ∃ t, Walk C.base C.sha C.ret s t
        (if r 1#5 = 0#64 then
          evs C (Ps [7124]) ++ ev C 7128 [⟨true, r 2#5, 8⟩] :: evs C (Ps [7132, 7136])
        else evs C (Ps [7124, 7180, 7184])) ∧
      t.mem = (if r 1#5 = 0#64 then C.mem.write64 (r 2#5) (r 15#5) else C.mem) ∧ t.sp = C.sp ∧
      t.readReg64 (.gpr 0#5) = (if r 1#5 = 0#64 then 0#64 else 23#64) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 31#5 → t.readReg64 (.gpr j) = r j) := by
  by_cases z : r 1#5 = 0#64
  · obtain ⟨t1, g1, h1⟩ := step_cbz_no h L c7124 (by decide) (by simp [z])
    obtain ⟨t2, g2, h2⟩ := step_str h1 L c7128 perm
    have L' : Linked C.base C.sha (C.mem.write64 (r 2#5) (r 15#5)) := linked_write64 L _ _ perm
    obtain ⟨t3, w, m3, sp3, x0, regs⟩ := exit_walk (C := { C with mem := C.mem.write64 (r 2#5) (r 15#5) })
      h2 L' c7132 c7136 hr
    simp only [z, ite_true]
    refine ⟨t3, g1.walk (g2.walk w), m3, sp3, ?_, regs⟩
    rw [x0, imm16_ext 0 (by decide)]
  · obtain ⟨t1, g1, h1⟩ := step_cbz_yes (o' := 7180) h L c7124 (by decide) (by simpa using z) (by decide)
    obtain ⟨t3, w, m3, sp3, x0, regs⟩ := exit_walk h1 L c7180 c7184 hr
    simp only [z, ite_false]
    refine ⟨t3, g1.walk w, m3, sp3, ?_, regs⟩
    rw [x0, imm16_ext 23 (by decide)]

end Ssz.ARM64.ssz_get_generalized_index

