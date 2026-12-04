import SszProofs.ARM64.ssz_decode_value.DispN
import SszProofs.ARM64.ssz_decode_value.PathsN

/-!
Group (a) for `PathsN`: `PathAN stB` from `PathA stB` (`an_of_a`), so that group A's
statement stays as it is.

- `J30` holds with nothing to prove when the call is not a part (`j30_void`): its
  hypothesis `PartAt` then fails. `PathA` is used there.
- For a part the dispatch goes to label 30 alone, in at most 3 events (in place: 5276,
  5312, 5316; `disp_partN`) or 9 events (nested, not a container: 5276 to 5308;
  `disp_nestedN`), from at most 16: within the 32 of `J30N`. These are the proofs of
  `disp_place` (DispA.lean) and `disp_nested` (DispN.lean) for those branches, with `J30N`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- `J30` with nothing to prove for a call that is not a part. -/
theorem j30_void (h1 : ¬((slotRef m a).form ≠ Ssz.Layout.formPlace ∧ (nd m a).kind ≠ Ssz.Layout.kindContainer))
    (h2 : ¬((slotRef m a).form = Ssz.Layout.formPlace ∧ (nd m a).sszSize = 0)) : J30 stB e m a := by
  intro u evs r b stp _ _ _ hP
  rcases hP with ⟨k1, k2, _⟩ | ⟨k1, k2, _⟩
  · exact absurd ⟨k1, k2⟩ h1
  · exact absurd ⟨k1, k2⟩ h2

/-- A variable-size value in place: 5276 to 5316, then label 30 (`disp_place`, its first branch). -/
theorem disp_partN (he : entry m a) (A : Adm e m a) (j30 : J30N stB e m a) {u : State} {evs : List Event}
    (core : Core e m a u evs)
    (hl : evs.length ≤ 16) (pc : u.pc = e.base + BitVec.ofNat 64 5276)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize = 0) : Done e m a stB := by
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 5312) core.ctx pc (by decide) i5276 (by decide)
    (by rw [r9, hpl]; rfl)
  obtain ⟨ok, val, g2⟩ := node_word he A (c := 24) (by omega) 5312
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i5312 rfl (by decide)
    (by rw [j1.regs]; exact core.x20) ok
  have hs : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [r2.val, val, nd, (node_of he).2.2]; rfl
  have k2 : ∀ j, j ≠ 10#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have m2 : u2.mem = u.mem := by rw [r2.mem, j1.mem]
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (ret := ret e) (d := 5572) c2 r2.pc (by decide) i5316 (by decide)
    (by rw [hs, hz])
  have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by rw [j3.regs, k2 j hj]
  have core3 := core.ext (s1.trans (s2.trans s3)) c3
    ((good_pev1 A 5276).append (g2.append (good_pev1 A 5316))) (keep_regs k3)
    (fun p _ => by rw [j3.mem, m2])
  exact j30 u3 _ _ _ _ core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    j3.pc (Or.inr ⟨hpl, hz, rfl, rfl, rfl⟩) (partRegs_keep k3 pr) (cur.mem_eq (by rw [j3.mem, m2]))

/-- A nested or top value that is not a container: 5276 to 5308, then label 30
(`disp_nested`, its second branch). -/
theorem disp_nestedN (he : entry m a) (A : Adm e m a) (fit : NestFit) (j30 : J30N stB e m a)
    {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 16) (pc : u.pc = e.base + BitVec.ofNat 64 5276)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) : Done e m a stB := by
  have klt := kind_lt he
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have hfit := fit m a he hpl
  have flt : (slotRef m a).form < 2 ^ 64 := u64_lt m _
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i5276
    (by rw [r9]; intro h; exact hpl ((ofNat_eq_iff flt (by decide)).mp h))
  obtain ⟨ok, val, g2⟩ := node_word he A (c := 48) (by omega) 5280
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i5280 rfl (by decide)
    (by rw [j1.regs]; exact core.x20) ok
  have hv : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).valueFixed := by
    rw [r2.val, val, nd, (node_of he).2.2]; rfl
  obtain ⟨u3, s3, c3, r3⟩ := step_addr (ret := ret e) c2 r2.pc (by decide) i5284 rfl (by decide)
  have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := by
    rw [r2.other _ (by decide), j1.regs]; exact pr.x22
  have x21 : u3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
    rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs]; exact core.x21
  have v3 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((slotRef m a).p + (nd m a).valueFixed) := by
    rw [r3.val, x22, hv, ofNat_add]
  have cw : ∀ k, k < 16 → u3.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => cur_wr_u A hc c3 hk
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := step_str (ret := ret e) c3 r3.pc (by decide) i5288
    (by rw [x21]; exact canWrite_range _ _ 16 8 8 (by omega) cw)
    (by rw [x21]; intro p hp; refine Or.inl (Or.inl ?_)
        rw [ofNat_add, within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega)
  rw [x21, v3] at m4
  rw [x21] at s4
  have k4 : ∀ j, j ≠ 10#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [g4, r3.other _ hj, r2.other _ hj, j1.regs]
  have cur4 : CurAt m a u4 { st0 m a with next := (slotRef m a).p + (nd m a).valueFixed } :=
    cur_next he cur (by rw [m4, r3.mem, r2.mem, j1.mem]) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit])
  have fr4 : ∀ p, Within (S0 e.state + 128#64) 32 p → u4.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [m4, r3.mem, r2.mem, j1.mem]
    apply read8_write64_out
    intro hw
    apply cur_not_fr A (p := p) _ (by rw [sp_T0]; exact hp)
    rw [ofNat_add, within_nat_iff (by omega)] at hw; unfold Ssz.Layout.Within at hw ⊢; omega
  have g' := (good_pev1 A 5276).append (g2.append ((good_pev1 A 5284).append (good_cur he A (c := 8) (by omega) 5288 true)))
  obtain ⟨u5, s5, c5, f5⟩ := step_cmpi (ret := ret e) c4 pc4 (by decide) i5292
  have x24 : u4.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [k4 _ (by decide)]; exact pr.x24
  obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) c5 f5.pc (by decide) i5296
    (by rw [f5.pstate, eq_iff', x24]; simp only [decide_eq_false_iff_not]; intro h
        exact hk9 ((ofNat_eq_iff klt (by decide)).mp h))
  obtain ⟨u7, s7, c7, r7⟩ := step_mov (ret := ret e) c6 j6.pc (by decide) i5300 rfl (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_addi (ret := ret e) c7 r7.pc (by decide) i5304 rfl (by decide)
  obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := ret e) (d := 5572) c8 r8.pc (by decide) i5308 (by decide)
  have x22' : u6.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := by
    rw [j6.regs, f5.regs, k4 _ (by decide)]; exact pr.x22
  have k9 : ∀ j, j ≠ 10#5 → j ≠ 22#5 → j ≠ 23#5 → u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h10 h22 h23 => by
      rw [j9.regs, r8.other _ h22, r7.other _ h23, j6.regs, f5.regs, k4 j h10]
  have m9 : u9.mem = u4.mem := by rw [j9.mem, r8.mem, r7.mem, j6.mem, f5.mem]
  have core9 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))))
    c9 (g'.append ((good_pev1 A 5292).append ((good_pev1 A 5296).append ((good_pev1 A 5300).append
      ((good_pev1 A 5304).append (good_pev1 A 5308))))))
    (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact k9 _ (by decide) (by decide) (by decide))
    (fun p hp => by rw [m9]; exact fr4 p hp)
  refine j30 u9 _ ((slotRef m a).p + 8) (slotRef m a).p _ core9
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j9.pc
    (Or.inl ⟨hpl, hk9, rfl, rfl, rfl⟩) ⟨?_, ?_, ?_, ?_⟩ (cur4.mem_eq m9)
  · rw [j9.regs, r8.val, r7.other _ (by decide), x22', BitVec.ofNat_add]; rfl
  · rw [j9.regs, r8.other _ (by decide), r7.val, x22']
  · rw [k9 _ (by decide) (by decide) (by decide)]; exact pr.x24
  · rw [k9 _ (by decide) (by decide) (by decide)]; exact pr.x25

end

/-- **Group (a) for `PathsN`**: `PathAN stB` from `PathA stB`, for every `stB` (`NestFit` is
the reference lemma `DecodeRequests.nest_fit`). -/
theorem an_of_a {stB : Bytes → Args → Nat} (fit : NestFit) (pa : PathA stB) : PathAN stB := by
  intro e m a he adm j20 j30 j40 j288 u evs core hl pc r22 r23 r9 r25 r24 cur
  have A : Adm e m a := adm
  have pr : PartRegs m a u (slotRef m a).p (slotRef m a).b := ⟨r22, r23, r24, r25⟩
  by_cases h1 : (slotRef m a).form ≠ Ssz.Layout.formPlace ∧ (nd m a).kind ≠ Ssz.Layout.kindContainer
  · exact disp_nestedN he A fit j30 core hl pc pr r9 cur h1.1 h1.2
  by_cases h2 : (slotRef m a).form = Ssz.Layout.formPlace ∧ (nd m a).sszSize = 0
  · exact disp_partN he A j30 core hl pc pr r9 cur h2.1 h2.2
  exact pa e m a he adm j20 (j30_void h1 h2) j40 j288 u evs core hl pc r22 r23 r9 r25 r24 cur

end Ssz.ARM64.ssz_decode_value
