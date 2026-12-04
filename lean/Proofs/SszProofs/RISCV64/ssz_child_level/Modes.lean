import SszProofs.RISCV64.ssz_child_level.Pre

/-! The fixed and fields modes of `ssz_child_level` (offsets 0x248 to 0x30a): the slot of
the child at the call's `sp` and the child's node in a1. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_child_level.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Public values by mode -/

theorem pub_fixed {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hm : P.mode = modeFixed) :
    P.node = P.la ∧ P.sp0 = P.lb + P.idx * P.lc ∧ P.sb = P.sp0 ∧ P.sform = formPlace := by
  have hp := g.pub
  subst hp
  have hm' : (lvOf m a).mode = modeFixed := hm
  have nF : ¬IsF m a := fun h => h.1 hm'
  have nV : (lvOf m a).mode ≠ modeVariable := by rw [hm']; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · show nodeOf m a = _; unfold nodeOf; rw [if_neg nF]; rfl
  · show sp0Of m a = _; unfold sp0Of; rw [if_pos hm']; rfl
  · show sbOf m a = sp0Of m a; unfold sbOf sp0Of; rw [if_pos hm', if_pos hm']
  · show sformOf m a = _; unfold sformOf; rw [if_neg nV]

theorem pub_ef {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (h1 : P.mode ≠ modeFixed) (h2 : P.mode ≠ modeVariable) :
    u64At m (P.la + 16) = P.elem ∧ u64At m (a.ctx + 8) = P.flds := by
  have hp := g.pub
  subst hp
  have h1' : (lvOf m a).mode ≠ modeFixed := h1
  have h2' : (lvOf m a).mode ≠ modeVariable := h2
  have hF : IsF m a := ⟨h1', h2'⟩
  refine ⟨?_, ?_⟩
  · show _ = elemOf m a; unfold elemOf; rw [if_pos hF]; rfl
  · show _ = fldsOf m a; unfold fldsOf; rw [if_pos hF]; rfl

theorem pub_fields {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (h1 : P.mode ≠ modeFixed) (h2 : P.mode ≠ modeVariable) (ng : ¬(P.mode = modePositions ∧ P.hit = P.len)) :
    P.node = P.nodes + 72 * P.fnode ∧ P.sp0 = P.lb + P.mo ∧ P.sb = P.lb ∧ P.sform = formPlace ∧
      u64At m (P.la + 16) = P.elem ∧ u64At m (a.ctx + 8) = P.flds ∧ u64At m a.ctx = P.nodes ∧
      u64At m (P.flds + 32 * (P.elem + P.ridx) + 8) = P.mo ∧ u64At m (P.flds + 32 * (P.elem + P.ridx)) = P.fnode := by
  have hp := g.pub
  subst hp
  have h1' : (lvOf m a).mode ≠ modeFixed := h1
  have h2' : (lvOf m a).mode ≠ modeVariable := h2
  have hF : IsF m a := ⟨h1', h2'⟩
  have hR : HasRec m a := ⟨hF, ng⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show nodeOf m a = _; unfold nodeOf; rw [if_pos hF]; rfl
  · show sp0Of m a = _; unfold sp0Of; rw [if_neg h1', if_neg h2']; rfl
  · show sbOf m a = _; unfold sbOf; rw [if_neg h1', if_neg h2']; rfl
  · show sformOf m a = _; unfold sformOf; rw [if_neg h2']
  · show _ = elemOf m a; unfold elemOf; rw [if_pos hF]; rfl
  · show _ = fldsOf m a; unfold fldsOf; rw [if_pos hF]; rfl
  · show _ = nodesOf m a; unfold nodesOf; rw [if_pos hR]; rfl
  · show _ = moOf m a; unfold moOf frOf; rw [if_pos hR]; rfl
  · show _ = fnodeOf m a; unfold fnodeOf frOf; rw [if_pos hR]; rfl

/-- Fields mode: the record is `elem + idx`. -/
theorem ridx_fields {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (h4 : P.mode ≠ modePositions) : P.ridx = P.idx := by
  have hp := g.pub
  subst hp
  have h4' : (lvOf m a).mode ≠ modePositions := h4
  show ridxOf m a = idxOf m a
  unfold ridxOf; rw [if_neg h4']

/-- Positions mode: the scan. -/
theorem pub_pos {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hm : P.mode = modePositions) :
    u64At m (P.la + 8) = P.len ∧ P.ridx = P.hit ∧ P.hit = posScan m (P.flds + 32 * P.elem) P.len P.idx 0 ∧
      P.ps = posAddrs m (P.flds + 32 * P.elem) P.len P.idx 0 := by
  have hp := g.pub
  subst hp
  have hm' : (lvOf m a).mode = modePositions := hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show u64At m ((lvOf m a).a + 8) = lenOf m a
    unfold lenOf; rw [if_pos hm']
  · show ridxOf m a = hitOf m a
    unfold ridxOf; rw [if_pos hm']
  · show hitOf m a = posScan m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idxOf m a) 0
    unfold hitOf; rw [if_pos hm']
  · show psOf m a = posAddrs m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idxOf m a) 0
    unfold psOf; rw [if_pos hm']

/-! ## Stores into the slot -/

/-- The call's slot: words 0, 8 and 16 at the lowered `sp`. -/
def slotW (P : Pub) : List (Addr × Addr) :=
  [(P.sp + -(ofN 128) + 0x0, ofN P.sp0), (P.sp + -(ofN 128) + 0x8, ofN P.sb),
    (P.sp + -(ofN 128) + 0x10, ofN P.sform)]

theorem inFrame_slot (P : Pub) : InFrame P.sp (slotW P) := by
  intro w hw
  simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨128, by omega, by omega, by bv_omega⟩
  · exact ⟨120, by omega, by omega, by bv_omega⟩
  · exact ⟨112, by omega, by omega, by bv_omega⟩

/-- The side conditions of a store into word `k` of the slot. -/
theorem stSlot {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {k : Nat}
    (hk : k ≤ 16) (hk8 : k % 8 = 0) {imm : Addr} (hi : imm = ofN k) :
    (P.sp + -(ofN 128) + imm).toNat % 8 = 0 ∧ e.cpu.mem.canWrite (P.sp + -(ofN 128) + imm) 8 = true ∧
      Q e m a (.write (P.sp + -(ofN 128) + imm) .double) := by
  have F := facts g.ent g.adm
  have V := pubv g
  rw [V.1, hi]
  have big := F.sp
  have spA := F.spA
  have hst : ∀ i < 8, Machine.stack bound e (e.cpu.reg 2 + -(ofN 128) + ofN k + ofN i) := by
    intro i hi'
    unfold Machine.stack bound
    generalize e.cpu.reg 2 = sp at big
    bv_omega
  refine ⟨?_, ?_, ?_⟩
  · generalize e.cpu.reg 2 = sp at big spA
    bv_omega
  · apply Ssz.RISCV64.Mem.canWrite_from
    intro i hi'
    exact (g.adm.stackPerm _ (hst i hi')).2
  · apply Footprint.ok_write
    intro i hi' hs
    exact absurd (hst i hi') hs

theorem mulv (x y : Nat) : ofN ((ofN x).toNat * (ofN y).toNat) = ofN (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

/-- At the node load: the child's node in a1. -/
def viewN (a : Args) (P : Pub) : Regs := regsOf ([(11, ofN P.node)] ++ coreS a P ++ fixN a)

/-- The stores before the call: ENTER's, the walk fields (variable mode), the slot. -/
def walkW (a : Args) (P : Pub) : List (Addr × Addr) :=
  if P.mode = modeVariable then [(ofN a.level + 0x40, ofN P.idx), (ofN a.level + 0x48, ofN P.sp0)] else []

def Wmid (a : Args) (P : Pub) : Env → Bytes → List (Addr × Addr) :=
  fun e _ => enterWrites e.cpu ++ walkW a P ++ slotW P

/-! ## Branch conditions -/

theorem tk_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ne (ofN x) (ofN y) = decide (x ≠ y) := by
  simp only [Branch.taken, bne, beq_iff_eq]
  by_cases h : x = y
  · subst h; simp
  · have : ofN x ≠ ofN y := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      rwa [toNat_of hx, toNat_of hy] at this
    simp [h, this]

theorem tk_geu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = decide (y ≤ x) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]
  by_cases h : y ≤ x <;> simp [h] <;> omega

theorem tk_ne_t {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    Branch.taken .ne (ofN x) (ofN y) = true := by rw [tk_ne hx hy]; simpa using h

theorem tk_ne_f {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x = y) :
    Branch.taken .ne (ofN x) (ofN y) = false := by rw [tk_ne hx hy]; simpa using h

theorem tk_geu_t {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : y ≤ x) :
    Branch.taken .geu (ofN x) (ofN y) = true := by rw [tk_geu hx hy]; simpa using h

theorem tk_geu_f {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x < y) :
    Branch.taken .geu (ofN x) (ofN y) = false := by rw [tk_geu hx hy]; simp; omega

theorem mode_lt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) : P.mode < 2 ^ 64 := by
  rw [← (pubv g).2.2.1]; exact u64_lt _ _

theorem shl5 (x : Nat) : ofN x <<< (5 : Nat) = ofN (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  congr 1; ring

/-! ## Fixed mode -/

theorem fixed (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modeFixed) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x30a (Wmid a P) (fun _ _ => viewN a P) 10 := by
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have X := pub_fixed g hm
    have IF := inFrame_enterP g
    have hW : ((W0 e m ++ [(P.sp + -(ofN 128) + 0x0, ofN P.lb + ofN ((ofN P.idx).toNat * (ofN P.lc).toNat))]) ++
        [(P.sp + -(ofN 128) + 0x8, ofN P.lb + ofN ((ofN P.idx).toNat * (ofN P.lc).toNat))]) ++
        [(P.sp + -(ofN 128) + 0x10, 0)] = Wmid a P e m := by
      simp only [W0, Wmid, walkW, slotW, hm, modeFixed, modeVariable, List.append_assoc, mulv, ofN_add,
        X.2.1, X.2.2.1, X.2.2.2, formPlace]
      simp
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_level g.ent (k := 24) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 24) (by decide) (by decide)) IF) (ofN_add _ _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (rd_level g.ent (k := 32) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 32) (by decide) (by decide)) IF) (ofN_add _ _)
    have IF2 := ((IF.append (inFrame_one P.sp (v := ofN P.lb + ofN ((ofN P.idx).toNat * (ofN P.lc).toNat))
      (k := 0) (imm := 0x0) (by decide) rfl)).append (inFrame_one P.sp
      (v := ofN P.lb + ofN ((ofN P.idx).toNat * (ofN P.lc).toNat)) (k := 8) (imm := 0x8) (by decide) rfl)).append
      (inFrame_one P.sp (v := 0) (k := 16) (imm := 0x10) (by decide) rfl)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g (rd_level g.ent (k := 16) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 16) (by decide) (by decide)) IF2) (ofN_add _ _)
    obtain ⟨s1a, s1w, s1q⟩ := stSlot g (k := 0) (by decide) (by decide) (imm := 0x0) rfl
    obtain ⟨s2a, s2w, s2q⟩ := stSlot g (k := 8) (by decide) (by decide) (imm := 0x8) rfl
    obtain ⟨s3a, s3w, s3q⟩ := stSlot g (k := 16) (by decide) (by decide) (imm := 0x10) rfl
    refine RQ.congrW (RQ.weaken ((((((((((
      q1 (brF at_28 (by img) (by decide) rfl rfl (tk_ne_f (y := 1) (mode_lt g) (by decide) hm))).trans
      (q2 (load at_2c (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.2.1]))) q1')).trans
      (q2 (load at_30 (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [V.2.2.2.2.2.1]))) q2')).trans
      (q1 (mulR at_34 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q1 (addR at_38 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (store at_3a (by img) (by decide) rfl rfl s1a s1w) s1q)).trans
      (q2 (store at_3c (by img) (by decide) rfl rfl s2a s2w) s2q)).trans
      (q2 (storeZ at_3e (by img) (by decide) rfl s3a s3w) s3q)).trans
      (q2 (load at_40 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [V.2.2.2.1]))) q3')).trans
      (q1 (jumpR at_44 (by img) (by decide) (by decide)))) ?_) hW
    unfold viewN coreS fixN; rw [X.1]; wk) (le_refl _)

theorem shlv (x y z : Nat) : (ofN x + ofN y) <<< (5 : BitVec 6).toNat + ofN z = ofN (z + 32 * (x + y)) := by
  rw [ofN_add, show (5 : BitVec 6).toNat = 5 from rfl, shl5, ofN_add, Nat.add_comm]

/-! ## Fields mode -/

/-- At the field record: `t1` is the record. -/
def viewT (a : Args) (P : Pub) : Regs :=
  regsOf ([(6, ofN (P.flds + 32 * (P.elem + P.ridx)))] ++ coreL a P)

/-- Fields mode, to the field record: the mode tests (`fields` is the mode left over) and the
record address `flds + 32 (elem + index)`. -/
theorem fieldsHead (base : Addr) (a : Args) (P : Pub) (h1 : P.mode ≠ modeFixed) (h2 : P.mode ≠ modeVariable)
    (h4 : P.mode ≠ modePositions) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x2e8 W0 (fun _ _ => viewT a P) 11 := by
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have X := pub_fields g h1 h2 (fun h => h4 h.1)
    have R := ridx_fields g h4
    have S := g.safe
    have ml := mode_lt g
    have IF := inFrame_enterP g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_level g.ent (k := 16) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 16) (by decide) (by decide)) IF) (ofN_add _ _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (S.elem h1 h2) (away_frameP g (S.elem h1 h2) IF) (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g (S.ctx8 h1 h2) (away_frameP g (S.ctx8 h1 h2) IF) (ofN_add _ _)
    refine RQ.weaken (((((((((((
      q1 (brT at_28 (by img) (by decide) rfl rfl (tk_ne_t (y := 1) ml (by decide) h1) (by decide))).trans
      (q1 (liR at_46 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT at_48 (by img) (by decide) rfl rfl (tk_ne_t (y := 2) ml (by decide) h2) (by decide)))).trans
      (q1 (liR at_82 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT at_84 (by img) (by decide) rfl rfl (tk_ne_t (y := 4) ml (by decide) h4) (by decide)))).trans
      (q2 (load at_b6 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q2 (load at_ba (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [X.2.2.2.2.1]))) q2')).trans
      (q1 (addR at_be (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (load at_c0 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [X.2.2.2.2.2.1]))) q3')).trans
      (q1 (slliR at_c4 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (addR at_c6 (by img) (by decide) rfl (by decide) rfl rfl))) ?_
    unfold viewT coreL coreS fixL; rw [R, ← shlv]; wk) (le_refl _)

/-- The field record to the callee's node: the level's `b`, the slot words, the record's node. -/
theorem fieldsTail (base : Addr) (a : Args) (P : Pub) (h1 : P.mode ≠ modeFixed) (h2 : P.mode ≠ modeVariable)
    (ng : ¬(P.mode = modePositions ∧ P.hit = P.len)) :
    RunG base a P 0x2e8 W0 (fun _ _ => viewT a P) 0x30a (Wmid a P) (fun _ _ => viewN a P) 11 := by
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have X := pub_fields g h1 h2 ng
    have S := g.safe
    have IF := inFrame_enterP g
    have hW : ((W0 e m ++ [(P.sp + -(ofN 128) + 0x0, ofN P.mo + ofN P.lb)]) ++
        [(P.sp + -(ofN 128) + 0x8, ofN P.lb)]) ++ [(P.sp + -(ofN 128) + 0x10, 0)] = Wmid a P e m := by
      simp only [W0, Wmid, walkW, slotW, h2, List.append_assoc, X.2.1, X.2.2.1, X.2.2.2.1, formPlace,
        if_false, List.nil_append, List.cons_append, ofN_add, Nat.add_comm P.mo P.lb]
      simp
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g (rd_level g.ent (k := 24) (by decide) (by decide))
      (away_frameP g (rd_level g.ent (k := 24) (by decide) (by decide)) IF) (ofN_add _ _)
    obtain ⟨l5, c5, v5, q5'⟩ := ldOk g (S.fld8 h1 h2 ng) (away_frameP g (S.fld8 h1 h2 ng) IF) (ofN_add _ _)
    have IF2 := ((IF.append (inFrame_one P.sp (v := ofN P.mo + ofN P.lb) (k := 0) (imm := 0x0) (by decide) rfl)).append
      (inFrame_one P.sp (v := ofN P.lb) (k := 8) (imm := 0x8) (by decide) rfl)).append
      (inFrame_one P.sp (v := 0) (k := 16) (imm := 0x10) (by decide) rfl)
    obtain ⟨l6, c6, v6, q6'⟩ := ldOk g (S.fld0 h1 h2 ng) (away_frameP g (S.fld0 h1 h2 ng) IF2) (add0 _)
    obtain ⟨l7, c7, v7, q7'⟩ := ldOk g (S.ctx0 h1 h2 ng) (away_frameP g (S.ctx0 h1 h2 ng) IF2) (add0 _)
    obtain ⟨s1a, s1w, s1q⟩ := stSlot g (k := 0) (by decide) (by decide) (imm := 0x0) rfl
    obtain ⟨s2a, s2w, s2q⟩ := stSlot g (k := 8) (by decide) (by decide) (imm := 0x8) rfl
    obtain ⟨s3a, s3w, s3q⟩ := stSlot g (k := 16) (by decide) (by decide) (imm := 0x10) rfl
    refine RQ.congrW (RQ.weaken (((((((((((q2 (load at_c8 (by img) (by decide) rfl (by decide) rfl l4 c4 (v4.trans (by rw [V.2.2.2.2.1]))) q4').trans
      (q2 (load at_cc (by img) (by decide) rfl (by decide) rfl l5 c5 (v5.trans (by rw [X.2.2.2.2.2.2.2.1]))) q5')).trans
      (q1 (addR at_d0 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (store at_d2 (by img) (by decide) rfl rfl s1a s1w) s1q)).trans
      (q2 (store at_d4 (by img) (by decide) rfl rfl s2a s2w) s2q)).trans
      (q2 (storeZ at_d6 (by img) (by decide) rfl s3a s3w) s3q)).trans
      (q2 (load at_d8 (by img) (by decide) rfl (by decide) rfl l6 c6 (v6.trans (by rw [X.2.2.2.2.2.2.2.2]))) q6')).trans
      (q2 (load at_dc (by img) (by decide) rfl (by decide) rfl l7 c7 (v7.trans (by rw [X.2.2.2.2.2.2.1]))) q7')).trans
      (q1 (liR at_e0 (by img) (by decide) rfl (by decide)))).trans
      (q1 (mulR at_e4 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q1 (addR at_e8 (by img) (by decide) rfl (by decide) rfl rfl))) ?_) hW
    have hn : ofN ((ofN P.fnode).toNat * (0x48 : Addr).toNat) + ofN P.nodes = ofN P.node := by
      rw [show (0x48 : Addr) = ofN 72 from rfl, mulv, ofN_add, X.1, Nat.add_comm, Nat.mul_comm]
    unfold viewN coreS fixN
    rw [← hn]; wk) (le_refl _)

/-- Fields mode: to the callee's node. -/
theorem fields (base : Addr) (a : Args) (P : Pub) (h1 : P.mode ≠ modeFixed) (h2 : P.mode ≠ modeVariable)
    (h4 : P.mode ≠ modePositions) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x30a (Wmid a P) (fun _ _ => viewN a P) 22 :=
  (fieldsHead base a P h1 h2 h4).trans (fieldsTail base a P h1 h2 (fun h => h4 h.1))

end Ssz.RISCV64.ssz_child_level
