import SszProofs.RISCV64.ssz_build_proof.Level
import SszProofs.RISCV64.ssz_build_proof.NextC3

/-! `ssz_build_proof`: the tree part of a level with fuel `f + 1` (`treeTailG`), from label 36 with any `base` and
tree depth `TD`, against `proofTree`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Reference (valueLevel childLevel childLevelWalk treeLoop proofLevels proofTree)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- The gap test is that of the written level. -/
theorem gap_ref {M : Bytes} (st : LevelState m M a lv w i s) (q : Nat) :
    Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) q =
      Ssz.Reference.childGap (descriptorAt m a.type) (levelAt M lv) q := by
  exact (childGap_walkOf _ m st.level.2 q).symm

set_option maxHeartbeats 8000000 in
/-- The tree part of a level of fuel `f + 1`, from label 36 with the tree of depth `TD` from leaf `base`. -/
theorem treeTailG (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) {base TD : Nat}
    (h : At36 b e m a P lv w i s used acc base TD (dD m a - used) 0 0 [] u)
    (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Reach b e m a P acc (proofTree (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) (dD m a - used) base TD)
      (64 * (40 + sub12) + 50 + cst.cl + (f + 1) * LC) u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have hv := ent.1.1
  have dl := dD_lt m a
  have uL := h.cr.usedLe
  have TDle := h.TDle
  obtain ⟨t2, A2, n2, cs2, st', q', nodes', g2, q2, hn2, hc2, h38⟩ :=
    treeRun ent adm hb hbig _ 0 0 [] u rfl h
  have hn2' : n2 ≤ 64 * (40 + sub12) + 7 :=
    Nat.le_trans hn2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 7)
  have hT := h38.hT
  have sT := h38.sT
  have sD := h38.sD
  have stop := h38.stop
  have C := h38.cr
  unfold proofTree
  dsimp only
  rw [h38.fin]
  refine Reach.mono ?_ (Reach.pre (B := 43 + cst.cl + (f + 1) * LC) g2 q2 (fun c hc => hc2 c hc) ?_)
  · omega
  by_cases hle : dD m a - used ≤ TD
  · -- the pass ends at label 70
    rw [if_pos hle]
    have hst : st' = dD m a - used := by omega
    obtain ⟨t3, g3, st3⟩ := (r38end (b := b) (m := m) (a := a) (e := e) (u := t2) (lv := lv) (w := w)
      (used := used + st') (by omega) (by omega) hle).1 C.placed t2 h38.st
    refine ⟨t3, _, 1, [], Seg.lift C.auth g3, (r38end (b := b) (m := m) (a := a) (e := e) (u := t2) (lv := lv) (w := w)
      (used := used + st') (by omega) (by omega) hle).2, by omega, fun c hc => absurd hc List.not_mem_nil, st3.pc,
      ⟨lv, w, i, s, ?_⟩, ?_⟩
    · have cr := C.frame ent adm (by omega) hs st3 (used' := used + st') (by unfold view38 viewK; wkr)
        (fun y hy => absurd hy List.not_mem_nil) C.usedLe C.len
      rw [show used + st' = dD m a by omega] at cr
      exact cr
    · intro hP; rw [h38.alen hP]; omega
  · rw [if_neg hle]
    have hst : st' = TD := by omega
    have hql : q' < 2 ^ 64 := Nat.lt_of_lt_of_le h38.qlt (Nat.pow_le_pow_right (by omega) (by omega))
    have dlt : TD < 2 ^ 64 := by omega
    have hb64 := h38.b64
    dsimp only
    by_cases hp : (refL m a i s).mode = modePacked
    · rw [if_pos hp]
      obtain ⟨A3, R3⟩ := r38packed ent adm C (T := dD m a - used) (by omega) dlt (by omega) (by rw [hp]; rfl)
      obtain ⟨t3, g3, st3⟩ := R3.1 C.placed t2 h38.st
      exact ⟨t3, A3, 5, [], Seg.lift C.auth g3, R3.2, by omega, fun c hc => absurd hc List.not_mem_nil,
        by decide, exit_of C st3 rfl rfl rfl⟩
    rw [if_neg hp]
    have hp0 : (refL m a i s).mode ≠ 0 := hp
    by_cases hg : (refL m a i s).count ≤ base + q'
    · rw [if_pos hg]
      obtain ⟨A3, R, R3, r2, r10⟩ := r38gap ent adm (by omega) C (T := dD m a - used) (by omega) dlt (by omega) hp0
        h38.qW h38.bW hql hb64 (by omega)
      obtain ⟨t3, g3, st3⟩ := R3.1 C.placed t2 h38.st
      exact ⟨t3, A3, 13, [], Seg.lift C.auth g3, R3.2, by omega, fun c hc => absurd hc List.not_mem_nil,
        by decide, exit_of C st3 rfl r2 r10⟩
    rw [if_neg hg]
    obtain ⟨A3, R, R3, hR, r10, r11, r12, r13⟩ := r38child ent adm (by omega) C (T := dD m a - used) (by omega) dlt
      (by omega) hp0 h38.qW h38.bW hql hb64 (by omega)
    obtain ⟨v, g3, st3⟩ := R3.1 C.placed t2 h38.st
    have cr3 := C.frame ent adm (by omega) hs st3 (used' := used + st') hR (fun y hy => by
      simp only [List.nil_append, List.mem_singleton] at hy; subst hy
      exact ⟨48, by omega, by omega, by omega, rfl⟩) C.usedLe C.len
    have AC : AtC b e m a P lv w i s (used + st') (acc ++ nodes') (q' + base) v :=
      ⟨cr3, st3.pc, st3.known 10 _ r10, st3.known 11 _ r11, st3.known 12 _ r12, st3.known 13 _ r13,
        by rw [st3.mem]; exact snoc_hit _ _ _ _, by have := (refL_lt C.st).2.2.2.2; omega, hp0, by omega⟩
    have hmode : (levelAt (fun p => v.mem.read8 p) lv).mode ≠ modePacked := by
      show u64At _ lv ≠ 0; rw [(lvF cr3.st).1]; exact hp0
    have hq : q' + base < (levelAt (fun p => v.mem.read8 p) lv).count := by
      show q' + base < u64At _ (lv + 8); rw [(lvF cr3.st).2.1]; omega
    have gr := gap_ref cr3.st (q' + base)
    by_cases hgc : Ssz.Reference.childGap (descriptorAt m a.type) (refL m a i s) (base + q') = true
    · rw [if_pos hgc]
      have hgc' : Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) (q' + base) = true := by
        rw [← gr, Nat.add_comm]; exact hgc
      obtain ⟨t4, A4, n4, cs4, g4, q4, hn4, hc4, ex⟩ := child_gap ent adm hb hbig AC hgc'
      exact ⟨t4, A3 ++ A4, 16 + n4, [] ++ cs4, (Seg.lift C.auth g3).trans g4,
        fun x hx => (List.mem_append.mp hx).elim (R3.2 x) (q4 x), by omega,
        fun c hc => by rw [List.nil_append] at hc; exact hc4 c hc, by decide, ex⟩
    rw [if_neg hgc]
    have hgn : Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) (q' + base) = false := by
      rw [← gr, Nat.add_comm]; simpa using hgc
    obtain ⟨t4, A4, n4, cs4, g4, q4, hn4, hc4, pc4, cr4⟩ := child_step ent adm hb hbig AC hgn
    have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.type i s _ (q' + base) hv cr3.st.level hmode hq
      hgn
    have hpos := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos hv cr4.st.level
    have R5 := IH _ _ _ _ (used + st') (acc ++ nodes') t4 cr4 pc4 (fun hP => h38.alen hP) (by omega) hpos
    rw [Nat.add_comm base q', childRef ent cr3.st hmode hq hgn, show dD m a - used - TD = dD m a - (used + st') by omega]
    exact Reach.map (Reach.mono (by omega) (Reach.pre ((Seg.lift C.auth g3).trans g4)
      (fun x hx => (List.mem_append.mp hx).elim (R3.2 x) (q4 x))
      (fun c hc => by rw [List.nil_append] at hc; exact hc4 c hc) R5))

end

end Ssz.RISCV64.ssz_build_proof
