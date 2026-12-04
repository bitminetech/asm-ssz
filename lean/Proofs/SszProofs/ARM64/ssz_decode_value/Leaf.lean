import SszProofs.ARM64.ssz_decode_value.DispN

/-!
Group (a), the head of the fixed size leaf (label 10, 1640 to 1664): the `SCOPE` and
`TRUNCATED` checks.

- `step_leaf`: the walk of a leaf call is `decLeaf`.
- `cur_pos_val`, `cur_rd`: the cursor word `pos` at a label, and its read permission.
- `JLeaf2`: the continuation at 1668 (scope = `ssz_size`, `pos + ssz_size ≤ ctx.end`,
  X11 = `pos`, X12 = `pos + ssz_size`).
- `leaf_head : JLeaf2 → JLeaf` for every bound of at least 2^8 events.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem step_leaf {D : Ssz.Layout.Descriptor} {mm : Crypto.Baseline.Memory} {c : DecChild} {e i : Nat}
    {s : Ssz.Layout.SlotRef} {sc : Nat} {st : DState} (hpl : s.form = Ssz.Layout.formPlace)
    (hz : (nodeRec D i).sszSize ≠ 0) (hk9 : (nodeRec D i).kind ≠ Ssz.Layout.kindContainer)
    (hk7 : (nodeRec D i).kind ≠ Ssz.Layout.kindVector) :
    decStep D mm c e i s sc st = decFinish s (decLeaf mm (nodeRec D i) s.p sc e st) := by
  unfold decStep; dsimp only
  rw [if_neg (fun h => h hpl), if_neg hz, if_neg hk9, if_neg hk7]

/-- 1668, after the `SCOPE` and `TRUNCATED` checks of the leaf. -/
def JLeaf2 (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 96 → u.pc = e.base + BitVec.ofNat 64 1668 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindVector →
    scope m a = (nd m a).sszSize → pos m a + (nd m a).sszSize ≤ endAddr m a →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize) →
    CurAt m a u (st0 m a) → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem cur_pos_val {u : State} {st : DState} (cur : CurAt m a u st) :
    u.mem.read64 (BitVec.ofNat 64 a.cursor + 0#64) = BitVec.ofNat 64 st.pos := by
  have h := u64At_read64 _ u.mem (fun _ => rfl) a.cursor
  rw [cur.pos] at h
  rw [BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem cur_rd (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (c : Ctx e.base e.sha (T0 e) F W u) : u.mem.canRead (BitVec.ofNat 64 a.cursor + 0#64) 8 = true := by
  have h : ∀ k, k < 16 → u.mem.canRead (BitVec.ofNat 64 a.cursor + 0#64 + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (c.keep _).1 (cur_rd_T0 he A hk)
  simpa using canRead_range _ _ 16 0 8 (by omega) h

theorem ssz_lt (he : entry m a) : (nd m a).sszSize < 2 ^ 62 := by
  have hn := (node_of he).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nb, _⟩ := he
  exact ((nodeBounds_iff m a).mp nb).1 _ _ (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hn)

theorem leaf_head (hB : ∀ m a, 256 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j2 : JLeaf2 stB e m a) :
    JLeaf stB e m a := by
  intro u evs core hl pc hpl hz hk9 hk7 pr r10 cur
  have hw := wv_eq m a
  rw [step_leaf hpl hz hk9 hk7] at hw
  have sclt : scope m a < 2 ^ 64 := u64_lt m _
  have sslt := ssz_lt he
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have hB' := hB m a
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i1640
  have k1 : ∀ j, u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := f1.regs
  have core1 := core.ext s1 c1 (good_pev1 A 1640) (fun j _ => k1 j) (fun p _ => by rw [f1.mem])
  by_cases hsc : scope m a = (nd m a).sszSize
  · obtain ⟨u2, s2, c2, j2'⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1644
      (by rw [f1.pstate, ne_iff', pr.x25, r10, hsc]; simp)
    have core2 := core1.ext s2 c2 (good_pev1 A 1644) (fun j _ => j2'.regs j) (fun p _ => by rw [j2'.mem])
    have x21 : u2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core2.x21
    have m2 : u2.mem = u.mem := by rw [j2'.mem, f1.mem]
    obtain ⟨u3, s3, c3, r3⟩ := step_ldr (ret := ret e) c2 j2'.pc (by decide) i1648 rfl (by decide)
      (by rw [x21]; exact cur_rd he A c2)
    rw [x21] at s3 r3
    have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
      rw [r3.val, m2]; exact cur_pos_val cur
    have core3 := core2.ext s3 c3 (good_cur he A (c := 0) (by omega) 1648 false)
      (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
    obtain ⟨u4, s4, c4, r4⟩ := step_addr (ret := ret e) c3 r3.pc (by decide) i1652 rfl (by decide)
    have v12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize) := by
      rw [r4.val, v11, r3.other _ (by decide), j2'.regs, k1, r10, ofNat_add]
    have core4 := core3.ext s4 c4 (good_pev1 A 1652)
      (fun j hj => r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r4.mem])
    have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
    have okE := rdok he A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hq ⊢; omega))))
    have vE := rd_val0 A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hq ⊢; omega))))
    have gE := good_rd A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hq ⊢; omega)))) 1656
    rw [← ofNat_add] at okE vE gE
    obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 r4.pc (by decide) i1656 rfl (by decide)
      (by rw [r4.other _ (by decide), r3.other _ (by decide)]; exact core2.x19) okE
    have v13 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r5.val, vE]; rfl
    have core5 := core4.ext s5 c5 gE
      (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
    obtain ⟨u6, s6, c6, f6⟩ := step_cmp (ret := ret e) c5 r5.pc (by decide) i1660
    have core6 := core5.ext s6 c6 (good_pev1 A 1660) (fun j _ => f6.regs j) (fun p _ => by rw [f6.mem])
    have nw : pos m a + (nd m a).sszSize < 2 ^ 64 := by omega
    have elt : endAddr m a < 2 ^ 64 := by omega
    have hi : ConditionHolds .HI u6.pstate = decide (endAddr m a < pos m a + (nd m a).sszSize) := by
      rw [f6.pstate, hi_iff', r5.other 12#5 (by decide), v12, v13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt nw, Nat.mod_eq_of_lt elt]
    by_cases htr : endAddr m a < pos m a + (nd m a).sszSize
    · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 3396) c6 f6.pc (by decide) i1664
        (by decide) (by rw [hi]; simp [htr])
      have core7 := core6.ext s7 c7 (good_pev1 A 1664) (fun j _ => j7.regs j) (fun p _ => by rw [j7.mem])
      refine done_err A core7 j7.pc (c := 5) (by simp [refusals]) ?_
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hw]; unfold decLeaf; rw [if_neg (by rw [hsc]; exact fun h => h rfl), if_pos (by simpa [st0] using htr)]; rfl
    · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) c6 f6.pc (by decide) i1664
        (by rw [hi]; simp [htr])
      have core7 := core6.ext s7 c7 (good_pev1 A 1664) (fun j _ => j7.regs j) (fun p _ => by rw [j7.mem])
      have m7 : u7.mem = u.mem := by rw [j7.mem, f6.mem, r5.mem, r4.mem, r3.mem, m2]
      have k7 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
        fun j h11 h12 h13 => by
          rw [j7.regs, f6.regs, r5.other _ h13, r4.other _ h12, r3.other _ h11, j2'.regs, k1]
      exact j2 u7 _ core7 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        j7.pc hpl hz hk9 hk7 hsc (by omega)
        ⟨by rw [k7 _ (by decide) (by decide) (by decide)]; exact pr.x22,
          by rw [k7 _ (by decide) (by decide) (by decide)]; exact pr.x23,
          by rw [k7 _ (by decide) (by decide) (by decide)]; exact pr.x24,
          by rw [k7 _ (by decide) (by decide) (by decide)]; exact pr.x25⟩
        (by rw [k7 _ (by decide) (by decide) (by decide)]; exact r10)
        (by rw [j7.regs, f6.regs, r5.other _ (by decide), r4.other _ (by decide)]; exact v11)
        (by rw [j7.regs, f6.regs, r5.other _ (by decide)]; exact v12)
        (cur.mem_eq m7)
  · obtain ⟨u2, s2, c2, j2'⟩ := step_bcond_taken (ret := ret e) (d := 3388) c1 f1.pc (by decide) i1644
      (by decide) (by rw [f1.pstate, ne_iff', pr.x25, r10]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                      intro h; exact hsc ((ofNat_eq_iff sclt (by omega)).mp h))
    have core2 := core1.ext s2 c2 (good_pev1 A 1644) (fun j _ => j2'.regs j) (fun p _ => by rw [j2'.mem])
    refine done_err A core2 j2'.pc (c := 2) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [hw]; unfold decLeaf; rw [if_pos hsc]; rfl

end

end Ssz.ARM64.ssz_decode_value
