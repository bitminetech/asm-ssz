import SszProofs.ARM64.ssz_decode_value.DispA

/-!
Group (a), the dispatch at 5276 for a nested or top value (`slot.form ≠ SSZ_FORM_PLACE`):
5280 `value_fixed`, 5288 `cursor.next := slot.p + value_fixed`, 5296 to label 40
(container), else 5300 to 5308: X23 = `slot.p`, X22 = `slot.p + 8`, to label 30.

- `NestFit`: `slot.p + value_fixed` is below 2^64 for such a value (a reference request:
  in read mode it follows from `MeasureOk` and `NodeBounds`, in write mode from `WriteOk`
  and the growth of `cursor.next` along the walk).
- `disp_nested`, and `path_a_of`: `PathA` from the leaf continuation and `NestFit`.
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

/-- A nested or top value starts its parts below 2^64. -/
def NestFit : Prop :=
  ∀ m a, entry m a → (slotRef m a).form ≠ Ssz.Layout.formPlace → (slotRef m a).p + (nd m a).valueFixed < 2 ^ 64

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- The cursor after `cursor.next := v` at 5288. -/
theorem cur_next {u v : State} {x : BitVec 64} (he : entry m a) (cur : CurAt m a u (st0 m a))
    (hm : v.mem = u.mem.write64 (BitVec.ofNat 64 a.cursor + 8#64) x) {n : Nat} (hx : x.toNat = n) :
    CurAt m a v { st0 m a with next := n } := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  refine ⟨?_, ?_, fun _ p y h => by simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at h⟩
  · rw [← cur.pos]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    rw [hm]
    apply read8_write64_out
    unfold Within Ssz.Layout.addr; bv_omega
  · rw [u64At_read64 _ v.mem (fun _ => rfl), ← ofNat_add, hm, read64_write64_same, hx]

theorem disp_nested (he : entry m a) (A : Adm e m a) (fit : NestFit) (j30 : J30 stB e m a) (j40 : J40 stB e m a)
    {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 16) (pc : u.pc = e.base + BitVec.ofNat 64 5276)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace) : Done e m a stB := by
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
  by_cases hk9 : (nd m a).kind = Ssz.Layout.kindContainer
  · obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret e) (d := 6028) c5 f5.pc (by decide) i5296 (by decide)
      (by rw [f5.pstate, eq_iff', x24, hk9]; rfl)
    have k6 : ∀ j, j ≠ 10#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [j6.regs, f5.regs, k4 j hj]
    have core6 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))) c6
      (g'.append ((good_pev1 A 5292).append (good_pev1 A 5296))) (keep_regs k6)
      (fun p hp => by rw [j6.mem, f5.mem]; exact fr4 p hp)
    exact j40 u6 _ _ _ core6 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j6.pc ⟨hk9, rfl, Or.inl ⟨hpl, rfl⟩⟩ (by rw [k6 _ (by decide)]; exact pr.x22)
      (by rw [k6 _ (by decide)]; exact pr.x24) (by rw [k6 _ (by decide)]; exact pr.x25)
      (cur4.mem_eq (by rw [j6.mem, f5.mem]))
  · obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) c5 f5.pc (by decide) i5296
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

/-- **Group (a), given the leaf**: `PathA` from the leaf continuation at 5336 and `NestFit`. -/
theorem path_a_of (fit : NestFit) (leaf : ∀ e m a, entry m a → bmachine.admissible e m a → J288 stB e m a →
    JLeaf stB e m a) : PathA stB := by
  intro e m a he adm j20 j30 j40 j288 u evs core hl pc r22 r23 r9 r25 r24 cur
  have A : Adm e m a := adm
  have pr : PartRegs m a u (slotRef m a).p (slotRef m a).b := ⟨r22, r23, r24, r25⟩
  by_cases hpl : (slotRef m a).form = Ssz.Layout.formPlace
  · exact disp_place he A j20 j30 j40 (leaf e m a he adm j288) core hl pc pr r9 cur hpl
  · exact disp_nested he A fit j30 j40 core hl pc pr r9 cur hpl

end

end Ssz.ARM64.ssz_decode_value
