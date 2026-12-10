import SszProofs.RISCV64.ssz_deserialize.MeasurePath

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_child_level (Away)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (Verdict)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn J}
variable {ca : Env} {out : CPU} {tr : List Event}

theorem rawAccept (O : Out base e m a P xn J out tr ca) {st : DState} (hw : rawMeasure m a = .ok st) :
    out.reg 10 = 0 ∧ HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (rawMeasure m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  exact ⟨(reg_ofN _).trans (congrArg (BitVec.ofNat 64) H.1), H.2.1, H.2.2.1⟩

theorem rawReject (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hx : XN P xn)
    {A n cs} (S : Seg base e.cpu.mem e.cpu 0 out 0 A n cs) (hn : n ≤ 90 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ cs, c = "ssz_decode_value")
    (O : Out base e m a P xn J out tr ca) {c : Nat} (hw : rawMeasure m a = .error c)
    (hm : measureWalk m a = .error c) {imm : Addr}
    (listed : localAt (J + 4) = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 4 + 2 ≤ imageSpan) (hj : (J + 4) % 2 = 0) (ht : ofN (J + 4) + imm = ofN 0x1f60) :
    MeasureOutcome base e m a P xn J := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (rawMeasure m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  have h0 := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ hw
  have h64 : c < 2 ^ 64 := H ▸ (out.reg 10).isLt
  have h10 : out.reg 10 = ofN c := (reg_ofN _).trans (congrArg (BitVec.ofNat 64) H)
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨B, r⟩ := postErr (u := out) hf (a := a) (P := P) listed hJ hj ht h0 h64
  unfold MeasureOutcome
  rw [hm]
  exact measureReject g hp hx S hn qa qcs O h10 h64 ⟨B, 2, by decide, r.weaken (by unfold viewF viewA; wk)⟩

theorem fixedMeasure (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    MeasureOutcome base e m a P (fixN P) 0x1f1e := by
  obtain ⟨ca, out, tr, A, n, cs, hn, qa, qcs, S, O⟩ := measureCall_fixed g hp h0 hg
  have C := callFacts g hp
  have hx := xn_fix P
  have hm := measure_fixed g h0 hg
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  cases hw : rawMeasure m a with
  | error c =>
    exact rawReject g hp hx S hn qa qcs O hw (by rw [hm, hw]; rfl) at_e2 (by imgS) (by decide) (by decide)
  | ok st =>
    obtain ⟨h10, Hpos, _⟩ := rawAccept O hw
    have nm := node_away g hp (inFrame_fixW P) (k := 32) (by decide) (by decide)
    have hA : Away (WN base e a P (fixN P)) (ofN (nd m a + 32)) := by
      have := Wx_eq base e m a P (fixW P) (fixN P) (fixW_eq P)
      unfold Wx Wt at this
      rw [← this]
      exact nm
    obtain ⟨alM, crM, rvM, qM⟩ := Out.desc g C hx O (rd_node g.ent (k := 32) (by decide) (by decide)) hA
      (ad := ofN (ndP a P) + 0x20) (by rw [← nd_eq g]; addrEqS)
    have rv : out.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem := by
      rw [rvM, ← (pubv2 g).2.1]
      rfl
    obtain ⟨B, pre⟩ := fix0 (u := out) hf (a := a) (P := P) alM crM rv qM
    have hR : ∀ x w, viewA a P 0 x = some w → (Function.update (viewA a P 0) 23 (some (ofN P.nMem))) x = some w := by
      intro x w hx
      rw [Function.update_of_ne]
      · exact hx
      · intro h
        subst h
        rw [show viewA a P 0 23 = none from rfl] at hx
        cases hx
    exact measureTrailing g hp hx S hn qa qcs O h10 Hpos (pub_lt g).2.2.2 (by rw [hm, hw]; rfl)
      (by decide) pre hR (by simp)

private theorem viewA_ne {a : Args} {P : Pub} {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w) {y : Reg}
    (hy : y = 23 ∨ y = 28 ∨ y = 30) : x ≠ y := by
  intro h
  subst h
  rcases hy with rfl | rfl | rfl <;> (rw [show viewA a P 0 _ = none from rfl] at hx; cases hx)

private theorem varView {a : Args} {P : Pub} {x : Reg} {w : Addr} (hx : viewA a P 0 x = some w)
    (v : Nat) (k : Addr) :
    (Function.update (Function.update (Function.update (Function.update (viewA a P 0)
      23 (some (ofN v))) 23 (some (ofN v))) 28 (some (ofN P.nKind))) 30 (some k)) x = some w := by
  rw [Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
    Function.update_of_ne (viewA_ne hx (y := 28) (Or.inr (Or.inl rfl))),
    Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl)),
    Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl))]
  exact hx

private theorem finishBits (g : Good base e m a P)
    {A n cs} (S : Seg base e.cpu.mem e.cpu 0 out 0 A n cs) (hn : n ≤ 90 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ cs, c = "ssz_decode_value")
    (O : Out base e m a P xn J out tr ca) {st : DState} (hstat : out.reg 10 = 0)
    (h64 : st.next < 2 ^ 64) (hw : measureWalk m a = .ok (st, st.next))
    {B : List Access} {nn : Nat} {R : Regs} (hb : nn ≤ 8)
    (pre : RF base out (Q e m a) (J + 4) [] (viewA a P 0) 0x1f5e [] R B nn)
    (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) (h23 : R 23 = some (ofN st.next)) :
    MeasureOutcome base e m a P xn J := by
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨B', post⟩ := t88 (base := base) (u := out) hf (W := []) (R := R) (hR 0 _ rfl)
  have p : RF base out (Q e m a) 0x1f5e [] R 0x1f62 [] (viewG a P (ofN st.next)) B' 2 := by
    refine post.weaken ?_
    unfold viewG
    apply Ssz.RISCV64.ssz_child_level.regsOf_weaken
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
      ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
    · calc
        _ = R 0 := Function.update_of_ne (show (0 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 0 _ rfl
    · calc
        _ = R 2 := Function.update_of_ne (show (2 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 2 _ rfl
    · calc
        _ = R 9 := Function.update_of_ne (show (9 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 9 _ rfl
    · calc
        _ = R 18 := Function.update_of_ne (show (18 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 18 _ rfl
    · calc
        _ = R 20 := Function.update_of_ne (show (20 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 20 _ rfl
    · calc
        _ = R 22 := Function.update_of_ne (show (22 : Reg) ≠ 10 by decide) _ R
        _ = _ := hR 22 _ rfl
    · calc
        _ = R 23 := Function.update_of_ne (show (23 : Reg) ≠ 10 by decide) _ R
        _ = _ := h23
  unfold MeasureOutcome
  rw [hw]
  exact measureAccept g S hn qa qcs O hstat h64 (pre.trans p) (by omega)

theorem variableMeasure (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) :
    MeasureOutcome base e m a P (varN P) 0x1f36 := by
  obtain ⟨ca, out, tr, A, n, cs, hn, qa, qcs, S, O⟩ := measureCall_variable g hp h0
  have C := callFacts g hp
  have hx := xn_var P
  have hm := measure_variable g h0
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  cases hw : rawMeasure m a with
  | error c =>
    exact rawReject g hp hx S hn qa qcs O hw (by rw [hm, hw]; rfl) at_fa (by imgS) (by decide) (by decide)
  | ok st =>
    obtain ⟨stat, Hpos, Hnext⟩ := rawAccept O hw
    obtain ⟨alN, crN, rvN, qN⟩ := Out.cur g C hx O (k := 40) (Or.inr rfl) Hnext
    have nm := node_away g hp (inFrame_varW P) (k := 0) (by decide) (by decide)
    have hA : Away (WN base e a P (varN P)) (ofN (nd m a + 0)) := by
      have := Wx_eq base e m a P (varW P) (varN P) (varW_eq P)
      unfold Wx Wt at this
      rw [← this]
      exact nm
    obtain ⟨alK, crK, rvK, qK⟩ := Out.desc g C hx O (rd_node g.ent (k := 0) (by decide) (by decide)) hA
      (ad := ofN (ndP a P) + 0x0) (by rw [← nd_eq g]; addrEqS)
    have rv : out.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind := by rw [rvK, ← (pubv2 g).1]; rfl
    obtain ⟨B4, B6, Bo⟩ := var0 (u := out) hf (a := a) (P := P) (nx := st.next)
      alN crN rvN qN alK crK rv qK (pub_lt g).1
    by_cases h4 : P.nKind = 4
    · obtain ⟨B, p⟩ := B4 h4
      exact finishBits g S hn qa qcs O stat Hnext.1 (by simp [hm, hw, h4, Except.bind]) (by decide) p
        (fun _ _ h => varView h _ _) (by simp)
    by_cases h6 : P.nKind = 6
    · obtain ⟨B, p⟩ := B6 h6
      exact finishBits g S hn qa qcs O stat Hnext.1 (by simp [hm, hw, h6, Except.bind]) (by decide) p
        (fun _ _ h => by rw [Function.update_of_ne (viewA_ne h (y := 30) (Or.inr (Or.inr rfl)))]; exact varView h _ _) (by simp)
    · obtain ⟨B, p⟩ := Bo h4 h6
      exact measureTrailing g hp hx S hn qa qcs O stat Hpos Hnext.1 (by simp [hm, hw, h4, h6, Except.bind])
        (by decide) p
        (fun _ _ h => by rw [Function.update_of_ne (viewA_ne h (y := 30) (Or.inr (Or.inr rfl)))]; exact varView h _ _) (by simp)

end

end Ssz.RISCV64.ssz_deserialize
