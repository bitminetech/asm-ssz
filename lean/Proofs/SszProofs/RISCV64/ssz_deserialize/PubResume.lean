import SszProofs.RISCV64.ssz_deserialize.PubRawReject
import SszProofs.RISCV64.ssz_deserialize.Measure

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.VL
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.ssz_child_level (Away)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def doneTest (base : Addr) : List Access :=
  [.fetch (base + ofN 0x1b9e) 2, .fetch (base + ofN 0x1ba0) 2]

def resumeAccess (base : Addr) (a : Args) (P : Pub) (needTest pass : Bool) : List Access :=
  let lead := if P.nSsz = 0 then variableMeasureTrace base a P else fixedMeasureTrace base a P
  if needTest then lead ++ (measureTrailingTrace base (spc P) (ofN (a.scratch + 96)) ++
    if pass then doneTest base else [.fetch (base + ofN 0x1ba0) 2])
  else lead ++ doneTest base

def resumeSteps (P : Pub) (needTest pass : Bool) : Nat :=
  (if P.nSsz = 0 then if P.nKind = 4 then 6 else 8 else 3) +
    (if needTest then if pass then 6 else 5 else 2)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {J : Nat} {xn : List (Addr × Addr)} {ca : Env} {out : CPU} {tr : List Event}

private theorem doneTest_ok {R : Regs} (hf : ∀ ad k, Q e m a (.fetch ad k))
    (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) {size : Nat} (h23 : R 23 = some (ofN size)) :
    RF base out (Q e m a) 0x1b9e [] R 0x1ba2 [] (viewG a P (ofN size)) (doneTest base) 2 := by
  have post := t88Exact (base := base) (u := out) hf (W := []) (R := R) (hR 0 _ rfl)
  refine post.weaken ?_
  unfold viewG
  apply Ssz.RISCV64.ssz_child_level.regsOf_weaken
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
    ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  all_goals first | exact (Function.update_of_ne (by decide) _ R).trans (hR _ _ rfl) |
    exact (Function.update_of_ne (by decide) _ R).trans h23

private theorem trailingResume
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hx : XN P xn)
    (O : Out base e m a P xn J out tr ca) {st : DState}
    (pos : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos)
    {R : Regs} (hR : ∀ x w, viewA a P 0 x = some w → R x = some w)
    {size : Nat} (h23 : R 23 = some (ofN size)) :
    let A := measureTrailingTrace base (spc P) (ofN (a.scratch + 96))
    (st.pos = startOf m a + countOf m a →
      RF base out (Q e m a) 0x1b92 [] R 0x1ba2 [] (viewG a P (ofN size)) (A ++ doneTest base) 6) ∧
    (st.pos ≠ startOf m a + countOf m a →
      RF base out (Q e m a) 0x1b92 [] R 0x1c7c [] (viewF P 6)
        (A ++ [.fetch (base + ofN 0x1ba0) 2]) 5) := by
  dsimp only
  have C := callFacts g hp
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have hc := hcs_of g
  obtain ⟨alP, crP, rvP, qP⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) pos
  obtain ⟨alE, crE, rvE, qE⟩ := Out.ctxEnd g C hx O hc
  have endEq : stP a P + cntP P = startOf m a + countOf m a := by rw [st_eq g C, cnt_eq g C]
  exact ⟨fun h => post87okExact hf alP crP rvP qP alE crE rvE qE pos.1 hc hR h23 (endEq ▸ h),
    fun h => post87errExact hf alP crP rvP qP alE crE rvE qE pos.1 hc hR (endEq ▸ h)⟩

private def varEndR (a : Args) (P : Pub) (n : Nat) (k : Addr) : Regs :=
  Function.update (Function.update (Function.update (Function.update (viewA a P 0)
    23 (some (ofN n))) 23 (some (ofN n))) 28 (some (ofN P.nKind))) 30 (some k)

private theorem viewA_ne {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w) {y : Reg}
    (hy : y = 23 ∨ y = 28 ∨ y = 30) : x ≠ y := by
  intro h
  subst h
  rcases hy with rfl | rfl | rfl <;> (rw [show viewA a P 0 _ = none from rfl] at hx; cases hx)

private theorem varEnd_known {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w)
    (n : Nat) (k : Addr) : varEndR a P n k x = some w := by
  unfold varEndR
  rw [Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
    Function.update_of_ne (viewA_ne hx (y := 28) (Or.inr (Or.inl rfl))),
    Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl)),
    Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl))]
  exact hx

private theorem varEnd6_known {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w)
    (n : Nat) : Function.update (varEndR a P n 4) 30 (some 6) x = some w := by
  rw [Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl)))]
  exact varEnd_known hx _ _

private theorem fixedEnd_known {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w) :
    Function.update (viewA a P 0) 23 (some (ofN P.nMem)) x = some w := by
  rw [Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl))]
  exact hx

/-- Exact local access and step counts from the first decoder return to the size check. -/
def ResumePath (base : Addr) (out : CPU) (e : Env) (m : Bytes) (a : Args) (P : Pub)
    (J : Nat) (size : Nat) (needTest pass : Bool) : Prop :=
  if needTest && !pass then
    RF base out (Q e m a) (J + 4) [] (viewA a P 0) 0x1c7c [] (viewF P 6)
      (resumeAccess base a P needTest pass) (resumeSteps P needTest pass)
  else
    RF base out (Q e m a) (J + 4) [] (viewA a P 0) 0x1ba2 [] (viewG a P (ofN size))
      (resumeAccess base a P needTest pass) (resumeSteps P needTest pass)

theorem fixedResume (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hz : P.nSsz ≠ 0)
    (O : Out base e m a P (fixN P) 0x1b5e out tr ca) {st : DState} (hw : rawMeasure m a = .ok st) :
    ResumePath base out e m a P 0x1b5e P.nMem true (decide (st.pos = startOf m a + countOf m a)) := by
  have C := callFacts g hp
  have hx := xn_fix P
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨_, Hpos, _⟩ := rawAccept O hw
  have hA : Away (WN base e a P (fixN P)) (ofN (nd m a + 32)) := by
    have h := Wx_eq base e m a P (fixW P) (fixN P) (fixW_eq P)
    unfold Wx Wt at h
    rw [← h]
    exact node_away g hp (inFrame_fixW P) (k := 32) (by decide) (by decide)
  obtain ⟨alM, crM, rvM, qM⟩ := Out.desc g C hx O (rd_node g.ent (k := 32) (by decide) (by decide)) hA
    (ad := ofN (ndP a P) + 0x20) (by rw [← nd_eq g]; addrEqS)
  have rv : out.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem := by rw [rvM, ← (pubv2 g).2.1]; rfl
  have init := fix0Exact (base := base) (u := out) hf (a := a) (P := P) alM crM rv qM
  obtain ⟨pass, fail⟩ := trailingResume g hp hx O Hpos (fun _ _ h => fixedEnd_known h) (size := P.nMem) rfl
  by_cases h : st.pos = startOf m a + countOf m a
  · simpa [ResumePath, resumeAccess, resumeSteps, hz, h] using init.trans (pass h)
  · simpa [ResumePath, resumeAccess, resumeSteps, hz, h] using init.trans (fail h)

theorem variableResume (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hz : P.nSsz = 0)
    (O : Out base e m a P (varN P) 0x1b76 out tr ca) {st : DState} (hw : rawMeasure m a = .ok st) :
    ResumePath base out e m a P 0x1b76 st.next (decide (P.nKind ≠ 4 ∧ P.nKind ≠ 6))
      (decide (st.pos = startOf m a + countOf m a)) := by
  have C := callFacts g hp
  have hx := xn_var P
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨_, Hpos, Hnext⟩ := rawAccept O hw
  obtain ⟨alN, crN, rvN, qN⟩ := Out.cur g C hx O (k := 40) (Or.inr rfl) Hnext
  have hA : Away (WN base e a P (varN P)) (ofN (nd m a + 0)) := by
    have h := Wx_eq base e m a P (varW P) (varN P) (varW_eq P)
    unfold Wx Wt at h
    rw [← h]
    exact node_away g hp (inFrame_varW P) (k := 0) (by decide) (by decide)
  obtain ⟨alK, crK, rvK, qK⟩ := Out.desc g C hx O (rd_node g.ent (k := 0) (by decide) (by decide)) hA
    (ad := ofN (ndP a P) + 0x0) (by rw [← nd_eq g]; addrEqS)
  have rv : out.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind := by rw [rvK, ← (pubv2 g).1]; rfl
  obtain ⟨B4, B6, Bo⟩ := var0Exact (base := base) (u := out) hf (a := a) (P := P) (nx := st.next)
    alN crN rvN qN alK crK rv qK (pub_lt g).1
  by_cases h4 : P.nKind = 4
  · have next := doneTest_ok (out := out) (base := base) hf (R := varEndR a P st.next 4)
      (fun _ _ h => varEnd_known h _ _) (size := st.next) rfl
    simpa [ResumePath, resumeAccess, resumeSteps, hz, h4] using (B4 h4).trans next
  by_cases h6 : P.nKind = 6
  · have next := doneTest_ok (out := out) (base := base) hf
      (R := Function.update (varEndR a P st.next 4) 30 (some 6))
      (fun _ _ h => varEnd6_known h _) (size := st.next) rfl
    simpa [ResumePath, resumeAccess, resumeSteps, hz, h4, h6] using (B6 h6).trans next
  · obtain ⟨pass, fail⟩ := trailingResume g hp hx O Hpos (fun _ _ h => varEnd6_known h _) (size := st.next) rfl
    by_cases h : st.pos = startOf m a + countOf m a
    · simpa [ResumePath, resumeAccess, resumeSteps, hz, h4, h6, h] using (Bo h4 h6).trans (pass h)
    · simpa [ResumePath, resumeAccess, resumeSteps, hz, h4, h6, h] using (Bo h4 h6).trans (fail h)

end

end Ssz.RISCV64.ssz_deserialize
