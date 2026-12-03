import SszProofs.RISCV64.ssz_child_level.Modes

/-! The variable mode of `ssz_child_level` (offsets 0x1218 to 0x12a6): the walk start,
the scan loop over size headers (label 3) against `walkList` and `walkEnd`, the stores of
the walk fields and of the slot. -/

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

theorem pub_var {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hm : P.mode = modeVariable) :
    P.node = P.la ∧ P.i0 = (if P.idx < P.wi then 0 else P.wi) ∧ P.v0 = (if P.idx < P.wi then P.lb else P.wv) ∧
      P.vs = walkList m (P.idx - P.i0) P.v0 ∧ P.sp0 = walkEnd m (P.idx - P.i0) P.v0 ∧ P.sb = P.sp0 ∧
      P.sform = formNested := by
  have hp := g.pub
  subst hp
  have hm' : (lvOf m a).mode = modeVariable := hm
  have nF : ¬IsF m a := fun h => h.2 hm'
  have n1 : (lvOf m a).mode ≠ modeFixed := by rw [hm']; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show nodeOf m a = _; unfold nodeOf; rw [if_neg nF]; rfl
  · show i0Of m a = _; unfold i0Of; rw [if_pos hm']; rfl
  · show v0Of m a = _; unfold v0Of; rw [if_pos hm']; rfl
  · show vsOf m a = _; unfold vsOf; rw [if_pos hm']; rfl
  · show sp0Of m a = _; unfold sp0Of endOf; rw [if_neg n1, if_pos hm']; rfl
  · show sbOf m a = sp0Of m a; unfold sbOf sp0Of; rw [if_neg n1, if_pos hm', if_neg n1, if_pos hm']
  · show sformOf m a = _; unfold sformOf; rw [if_pos hm']

theorem RQ.cast {base : Addr} {e : Env} {m : Bytes} {a : Args} {N N' : Nat} {W W' : List (Addr × Addr)}
    {R R' : Regs} {A A' : List Access} {n n' : Nat} (h : RQ base e m a N W R N' W' R' A n) (hA : A = A')
    (hn : n = n') : RQ base e m a N W R N' W' R' A' n' := by
  subst hA hn; exact h

/-- In the scan loop: t1 = `i`, t2 = `v`. -/
def viewL (a : Args) (P : Pub) (i v : Nat) : Regs := regsOf ([(6, ofN i), (7, ofN v)] ++ coreL a P)

/-- The accesses of the scan loop over the header addresses `vs`. -/
def loopAcc (base : Addr) : List Nat → List Access
  | [] => [.fetch (base + ofN 0x124e) 4]
  | v :: vs => [.fetch (base + ofN 0x124e) 4, .fetch (base + ofN 0x1252) 4, .read (ofN v + 0x0) .double,
      .fetch (base + ofN 0x1256) 2, .fetch (base + ofN 0x1258) 2, .fetch (base + ofN 0x125a) 2] ++ loopAcc base vs

theorem idx_lt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) : P.idx < 2 ^ 64 := by
  rw [← (pubv g).2.1]; exact u64_lt _ _

/-- The scan loop: from `(i, v)` with `i + k = index`, `k` headers, to `(index, walkEnd)`. -/
theorem loop {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    ∀ k i v, i + k = P.idx → (∀ x ∈ walkList m k v, ReadOk m a x) →
      RQ base e m a 0x124e (W0 e m) (viewL a P i v) 0x125c (W0 e m) (viewL a P P.idx (walkEnd m k v))
        (loopAcc base (walkList m k v)) (5 * k + 1) := by
  have il := idx_lt g
  have IF := inFrame_enterP g
  intro k
  induction k with
  | zero =>
    intro i v hi _
    have : i = P.idx := by omega
    subst this
    exact q1 (brT at_5e (by img) (by decide) rfl rfl (tk_geu_t il il (le_refl _)) (by decide))
  | succ k ih =>
    intro i v hi hr
    have hv : ReadOk m a v := hr v (by simp [walkList])
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g hv (away_frameP g hv IF) (add0 _)
    have rest := ih (i + 1) (v + u64At m v) (by omega) (fun x hx => hr x (by simp [walkList, hx]))
    refine RQ.cast ((RQ.weaken (((((
      q1 (brF at_5e (by img) (by decide) rfl rfl (tk_geu_f (by omega) il (by omega)))).trans
      (q2 (load at_62 (by img) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
      (q1 (addR at_66 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q1 (addiR at_68 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (jumpR at_6a (by img) (by decide) (by decide)))) ?_).trans rest) ?_ (by omega)
    · rw [show ofN i + 0x1 = ofN (i + 1) from ofN_add i 1, ofN_add]
      unfold viewL coreL coreS fixL; wk
    · simp [walkList, loopAcc]

theorem tk_geu' {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = true ↔ y ≤ x := by
  rw [tk_geu hx hy]; simp

/-- From the mode test to the loop head: the walk start `(i0, v0)`. -/
theorem varHead (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modeVariable) :
    RunG base a P 0x1218 W0 (fun _ _ => viewM a P) 0x124e W0 (fun _ _ => viewL a P P.i0 P.v0) 9 := by
  by_cases hc : P.idx < P.wi
  · exact RunG.ofQ (fun e m g => by
      have V := pubv g
      have X := pub_var g hm
      have ml := mode_lt g
      have il := idx_lt g
      have IF := inFrame_enterP g
      have wl : P.wi < 2 ^ 64 := by rw [← V.2.2.2.2.2.2.1]; exact u64_lt _ _
      obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_level g.ent (k := 64) (by decide) (by decide))
        (away_frameP g (rd_level g.ent (k := 64) (by decide) (by decide)) IF) (ofN_add _ _)
      obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (rd_level g.ent (k := 72) (by decide) (by decide))
        (away_frameP g (rd_level g.ent (k := 72) (by decide) (by decide)) IF) (ofN_add _ _)
      obtain ⟨l3, c3, v3, q3'⟩ := ldOk g (rd_level g.ent (k := 24) (by decide) (by decide))
        (away_frameP g (rd_level g.ent (k := 24) (by decide) (by decide)) IF) (ofN_add _ _)
      refine RQ.weaken ((((((((
        q1 (brT at_28 (by img) (by decide) rfl rfl (tk_ne_t (y := 1) ml (by decide) (by rw [hm]; decide)) (by decide))).trans
        (q1 (liR at_46 (by img) (by decide) rfl (by decide)))).trans
        (q1 (brF at_48 (by img) (by decide) rfl rfl (tk_ne_f (y := 2) ml (by decide) hm)))).trans
        (q2 (load at_4c (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.2.2.2.1]))) q1')).trans
        (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [V.2.2.2.2.2.2.2]))) q2')).trans
        (q1 (brF at_54 (by img) (by decide) rfl rfl (tk_geu_f il wl hc)))).trans
        (q1 (liR at_58 (by img) (by decide) rfl (by decide)))).trans
        (q2 (load at_5a (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [V.2.2.2.2.1]))) q3')) ?_
      rw [X.2.1, X.2.2.1, if_pos hc, if_pos hc]
      unfold viewL coreL coreS fixL; wk) (by decide : 8 ≤ 9)
  · exact RunG.ofQ (fun e m g => by
      have V := pubv g
      have X := pub_var g hm
      have ml := mode_lt g
      have il := idx_lt g
      have IF := inFrame_enterP g
      have wl : P.wi < 2 ^ 64 := by rw [← V.2.2.2.2.2.2.1]; exact u64_lt _ _
      obtain ⟨l1, c1, v1, q1'⟩ := ldOk g (rd_level g.ent (k := 64) (by decide) (by decide))
        (away_frameP g (rd_level g.ent (k := 64) (by decide) (by decide)) IF) (ofN_add _ _)
      obtain ⟨l2, c2, v2, q2'⟩ := ldOk g (rd_level g.ent (k := 72) (by decide) (by decide))
        (away_frameP g (rd_level g.ent (k := 72) (by decide) (by decide)) IF) (ofN_add _ _)
      refine RQ.weaken ((((((
        q1 (brT at_28 (by img) (by decide) rfl rfl (tk_ne_t (y := 1) ml (by decide) (by rw [hm]; decide)) (by decide))).trans
        (q1 (liR at_46 (by img) (by decide) rfl (by decide)))).trans
        (q1 (brF at_48 (by img) (by decide) rfl rfl (tk_ne_f (y := 2) ml (by decide) hm)))).trans
        (q2 (load at_4c (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.2.2.2.1]))) q1')).trans
        (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [V.2.2.2.2.2.2.2]))) q2')).trans
        (q1 (brT at_54 (by img) (by decide) rfl rfl (tk_geu_t il wl (by omega)) (by decide)))) ?_
      rw [X.2.1, X.2.2.1, if_neg hc, if_neg hc]
      unfold viewL coreL coreS fixL; wk) (by decide : 6 ≤ 9)

/-- The scan loop at the public level. -/
theorem varLoop (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modeVariable) :
    RunG base a P 0x124e W0 (fun _ _ => viewL a P P.i0 P.v0) 0x125c W0 (fun _ _ => viewL a P P.idx P.sp0)
      (5 * P.idx + 1) := by
  refine ⟨loopAcc base P.vs, 5 * (P.idx - P.i0) + 1, by omega, fun e m g => ?_⟩
  have X := pub_var g hm
  have hr : ∀ x ∈ walkList m (P.idx - P.i0) P.v0, ReadOk m a x := by
    rw [← X.2.2.2.1]; exact g.safe.walk hm
  have hi0 : P.i0 ≤ P.idx := by rw [X.2.1]; split <;> omega
  have L := loop g (P.idx - P.i0) P.i0 P.v0 (by omega) hr
  rw [← X.2.2.2.1, ← X.2.2.2.2.1] at L
  exact L

/-- After the loop: the walk fields, the slot, and a1 := level.a. -/
theorem varTail (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modeVariable) :
    RunG base a P 0x125c W0 (fun _ _ => viewL a P P.idx P.sp0) 0x12a6 (Wmid a P) (fun _ _ => viewN a P) 8 := by
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have X := pub_var g hm
    have F := facts g.ent g.adm
    have IF := inFrame_enterP g
    have lF := F.lF
    have lA := F.lA
    have stW : ∀ k, k = 64 ∨ k = 72 → (ofN a.level + ofN k).toNat % 8 = 0 ∧
        e.cpu.mem.canWrite (ofN a.level + ofN k) 8 = true ∧ Q e m a (.write (ofN a.level + ofN k) .double) := by
      intro k hk
      have hw : ∀ i < 8, writable m a (ofN a.level + ofN k + ofN i) := by
        intro i hi; right
        unfold Ssz.Contract.L0.walkBytes Within; rw [ofN_add, ofN_add, toNat_of (by omega)]; omega
      refine ⟨by rw [ofN_add, toNat_of (by omega)]; omega, ?_, ?_⟩
      · apply Ssz.RISCV64.Mem.canWrite_from
        intro i hi; exact (g.adm.writePerm _ (hw i hi)).2
      · apply Footprint.ok_write
        intro i hi _ _; exact hw i hi
    obtain ⟨w1a, w1w, w1q⟩ := stW 64 (Or.inl rfl)
    obtain ⟨w2a, w2w, w2q⟩ := stW 72 (Or.inr rfl)
    obtain ⟨s1a, s1w, s1q⟩ := stSlot g (k := 0) (by decide) (by decide) (imm := 0x0) rfl
    obtain ⟨s2a, s2w, s2q⟩ := stSlot g (k := 8) (by decide) (by decide) (imm := 0x8) rfl
    obtain ⟨s3a, s3w, s3q⟩ := stSlot g (k := 16) (by decide) (by decide) (imm := 0x10) rfl
    have r16 := rd_level g.ent (k := 16) (by decide) (by decide)
    have aw : ∀ k (v : Addr), k = 64 ∨ k = 72 → Away [(ofN a.level + ofN k, v)] (ofN (a.level + 16)) := by
      intro k v hk
      apply Away.single
      intro i hi
      rw [ofN_add, ofN_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]; omega
    have AW : Away (((((W0 e m ++ [(ofN a.level + 0x40, ofN P.idx)]) ++ [(ofN a.level + 0x48, ofN P.sp0)]) ++
        [(P.sp + -(ofN 128) + 0x0, ofN P.sp0)]) ++ [(P.sp + -(ofN 128) + 0x8, ofN P.sp0)]) ++
        [(P.sp + -(ofN 128) + 0x10, 1)]) (ofN (a.level + 16)) :=
      ((((away_frameP g r16 IF).append (aw 64 _ (Or.inl rfl))).append (aw 72 _ (Or.inr rfl))).append
        (away_frameP g r16 (inFrame_one P.sp (k := 0) (by decide) rfl))).append
        (away_frameP g r16 (inFrame_one P.sp (k := 8) (by decide) rfl)) |>.append
        (away_frameP g r16 (inFrame_one P.sp (k := 16) (by decide) rfl))
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g r16 AW (ofN_add _ _)
    have hW : ((((W0 e m ++ [(ofN a.level + 0x40, ofN P.idx)]) ++ [(ofN a.level + 0x48, ofN P.sp0)]) ++
        [(P.sp + -(ofN 128) + 0x0, ofN P.sp0)]) ++ [(P.sp + -(ofN 128) + 0x8, ofN P.sp0)]) ++
        [(P.sp + -(ofN 128) + 0x10, 1)] = Wmid a P e m := by
      simp only [W0, Wmid, walkW, slotW, hm, if_true, List.append_assoc, X.2.2.2.2.2.1, X.2.2.2.2.2.2, formNested,
        List.cons_append, List.nil_append]
      rfl
    refine RQ.congrW (RQ.weaken ((((((((
      q2 (store at_6c (by img) (by decide) rfl rfl w1a w1w) w1q).trans
      (q2 (store at_70 (by img) (by decide) rfl rfl w2a w2w) w2q)).trans
      (q2 (store at_74 (by img) (by decide) rfl rfl s1a s1w) s1q)).trans
      (q2 (store at_76 (by img) (by decide) rfl rfl s2a s2w) s2q)).trans
      (q1 (liR at_78 (by img) (by decide) rfl (by decide)))).trans
      (q2 (store at_7a (by img) (by decide) rfl rfl s3a s3w) s3q)).trans
      (q2 (load at_7c (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q1 (jumpR at_80 (by img) (by decide) (by decide)))) ?_) hW
    unfold viewN coreS fixN; rw [X.1]; wk) (le_refl _)

theorem variableMode (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modeVariable) :
    RunG base a P 0x1218 W0 (fun _ _ => viewM a P) 0x12a6 (Wmid a P) (fun _ _ => viewN a P)
      (9 + (5 * P.idx + 1) + 8) :=
  ((varHead base a P hm).trans (varLoop base a P hm)).trans (varTail base a P hm)

end Ssz.RISCV64.ssz_child_level
