import SszProofs.RISCV64.ssz_deserialize_size.FixCall2

/-! The runs that call the callee for a variable-size root. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt regsOf regsOf_weaken Away)
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState Verdict deSlot_fixed deSlot_var)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem viewA_ne {a : Args} {P : Pub} {c : Nat} {x : Reg} {w : Addr} (hx : viewA a P c x = some w) {y : Reg}
    (hy : y = 23 ∨ y = 28 ∨ y = 30) : x ≠ y := by
  intro h; subst h
  rcases hy with rfl | rfl | rfl <;> (rw [show viewA a P c _ = none from rfl] at hx; cases hx)

theorem viewF_of {R : Regs} {P : Pub} {c : Nat} (h10 : R 10 = some (ofN c)) (h2 : R 2 = some (spc P)) :
    ∀ x v, viewF P c x = some v → R x = some v := by
  intro x v hx
  exact regsOf_weaken (R := R) (l := [(10, ofN c), (2, spc P)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨by decide, h10⟩, ⟨by decide, h2⟩⟩) x v hx

theorem chain4 (a : Args) (P : Pub) (nx kd : Nat) (k30 : Addr) :
    (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 20 = some (ofN a.size) ∧
    (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 23 = some (ofN nx) ∧
    (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 0 = some 0 ∧
    (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 2 = some (spc P) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Function.update, viewA, regsOf, spc] <;> rfl

/-- The registers on the variable-size path after the kind test, at a value `k30` of `t5`. -/
theorem chain5 (a : Args) (P : Pub) (nx kd : Nat) (k30 k30' : Addr) :
    (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 30 (some k30')) 20 = some (ofN a.size) ∧
    (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 30 (some k30')) 23 = some (ofN nx) ∧
    (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 30 (some k30')) 0 = some 0 ∧
    (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 30 (some k30')) 2 = some (spc P) ∧
    (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
      (some (ofN nx))) 23 (some (ofN nx))) 28 (some (ofN kd))) 30 (some k30)) 30 (some k30')) 10 = some (ofN 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Function.update, viewA, regsOf, spc] <;> rfl

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

/-- The run for a variable-size root. -/
theorem varCall (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) :
    ∃ c sz, RunOut base e m a (120 + ssz_decode_value.stepsFor 22) c sz ∧ Agrees m a c sz := by
  have hD := decAll
  have C := callFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have V2 := pubv2 g
  have PL := pub_lt g
  have sl := slN_eq g C
  have big := spBig C
  have hx := xn_var P
  have hs0 : ¬(nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
    rw [nrZ g]; exact fun h => h h0
  have hs0' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rw [nrZ g]; exact h0
  obtain ⟨hsl, hst⟩ := deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs0'
  have hform : u64At (mcOf base e a P (varN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    rw [hsl]
    show _ = formTop
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formV C
  have hnx : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (varN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := fun h => absurd h hs0
  obtain ⟨e', out, trace, A, n, hn, QA, Qtr, seg, O⟩ := callTo hD g hp (varW_eq P) hx hform hnx
    (J := 0x1de6) (rel := 0xfffffffffffff75a) at_f6 (by imgS) (by decide) (by decide) (varRun base a P hp h0)
  have CF := O.CF
  have Rv := CF.result _ _ O.G.result
  rw [hsl, hst] at Rv
  have c64 : (out.reg 10).toNat < 2 ^ 64 := (out.reg 10).isLt
  have h10 : out.reg 10 = ofN (out.reg 10).toNat := reg_ofN _
  have Rv' : Verdict (varWalk m a) (out.reg 10).toNat _ (slN P + 32) _ _ := Rv
  clear Rv
  generalize hc : (out.reg 10).toNat = c at Rv' c64 h10
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  rcases hW : varWalk m a with c' | st
  · -- the callee refuses
    rw [hW] at Rv'
    unfold Verdict at Rv'
    have hne : c' ≠ 0 := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ (by unfold varWalk at hW; exact hW)
    have hc' : c ≠ 0 := by rw [Rv']; exact hne
    have post : ∃ AA nn, nn ≤ 2 ∧ RF base out (Q e m a) (0x1de6 + 4) [] (viewA a P c) 0x1e1c [] (viewF P c) AA nn := by
      obtain ⟨AA, h⟩ := postErr (u := out) (Qf := Q e m a) hf (a := a) (P := P) at_fa (by imgS) (by decide) (by decide)
        (c := c) hc' c64
      exact ⟨AA, 2, le_refl _, h.weaken (by unfold viewF viewA; wk)⟩
    obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := c) (k := 2) (W' := [])
      (fun w hw => by simp at hw) post
    refine ⟨c, none, (mkRunOut (L1 := 71) hn QA Qtr seg O hnF D QF E (by rw [h10']; exact toNat_of c64)
      (fun n h => by cases h) (fun p hw hs => ?_)).mono (by omega), ?_⟩
    · rw [show t.mem = out.mem from tm]; exact Out.unch g C hx O p hw hs
    · have := dsw_varErr g hp h0 hW
      unfold Agrees; rw [this]; exact ⟨Rv', rfl⟩
  · -- the callee accepts
    rw [hW] at Rv'
    unfold Verdict at Rv'
    obtain ⟨hc0, ⟨hpos64, hposv⟩, ⟨hnx64, hnxv⟩, -⟩ := Rv'
    have c0 : c = 0 := hc0
    subst c0
    have Hp : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos := ⟨hpos64, hposv⟩
    have Hn : HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next := ⟨hnx64, hnxv⟩
    obtain ⟨alN, crN, rvN, qN⟩ := Out.cur g C hx O (k := 40) (Or.inr rfl) Hn
    have nm := node_away g hp (inFrame_varW P) (k := 0) (by decide) (by decide)
    have hA : Away (WN base e a P (varN P)) (ofN (nd m a + 0)) := by
      have := Wx_eq base e m a P (varW P) (varN P) (varW_eq P)
      unfold Wx Wt at this; rw [← this]; exact nm
    obtain ⟨alK, crK, rvK, qK⟩ := Out.desc g C hx O (rd_node g.ent (k := 0) (by decide) (by decide)) hA
      (ad := ofN (ndP a P) + 0x0) (by rw [← nd_eq g]; addrEqS)
    have rvK' : out.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind := by rw [rvK, ← V2.1]; rfl
    obtain ⟨k4, k6, ko⟩ := var0 (u := out) (Qf := Q e m a) hf (a := a) (P := P) (nx := st.next) alN crN rvN qN alK crK rvK' qK PL.1
    obtain ⟨alS, cwS, qS, hW'⟩ := szFacts g C O
    have dswV := dsw_varOk g hp h0 hW
    -- the runs that end with the size store of `st.next`
    have fin4 : ∀ {RR : Regs} {A1 : List Access} {n1 : Nat},
        RF base out (Q e m a) (0x1de6 + 4) [] (viewA a P 0) 0x1e0e [] RR A1 n1 →
        RR 20 = some (ofN a.size) → RR 23 = some (ofN st.next) → RR 0 = some 0 → RR 2 = some (spc P) → n1 ≤ 8 →
        RunOut base e m a (120 + ssz_decode_value.stepsFor 22) 0 (some st.next) := by
      intro RR A1 n1 R1 h20 h23 h0' h2 hn1
      obtain ⟨A2, h2'⟩ := t88 (u := out) (Qf := Q e m a) hf (W := []) (R := RR) (sz := ofN a.size) (v := ofN st.next)
        h20 h23 h0' alS cwS qS
      have post : ∃ AA nn, nn ≤ 13 ∧ RF base out (Q e m a) (0x1de6 + 4) [] (viewA a P 0) 0x1e1c
          [(ofN a.size + 0x0, ofN st.next)] (viewF P 0) AA nn :=
        ⟨A1 ++ A2, n1 + 5, by omega, (R1.trans h2').weaken (viewF_of (by simp) (by
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact h2))⟩
      obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := 0) (k := 13)
        (W' := [(ofN a.size + 0x0, ofN st.next)]) (hW' _) post
      obtain ⟨hsz, hun⟩ := szMem g C O hnx64 tm hx
      exact (mkRunOut (L1 := 71) hn QA Qtr seg O hnF D QF E (by rw [h10']; rfl)
        (fun n h => by cases h; exact hsz) hun).mono (by omega)
    by_cases h4 : P.nKind = 4
    · obtain ⟨A1, R1⟩ := k4 h4
      obtain ⟨g20, g23, g0, g2⟩ := chain4 a P st.next P.nKind 4
      refine ⟨0, some st.next, fin4 R1 g20 g23 g0 g2 (by omega), ?_⟩
      unfold Agrees; rw [dswV, if_pos (Or.inl h4 : P.nKind = kindByteList ∨ P.nKind = kindBitList)]; exact ⟨rfl, rfl⟩
    by_cases h6 : P.nKind = 6
    · obtain ⟨A1, R1⟩ := k6 h6
      obtain ⟨g20, g23, g0, g2, -⟩ := chain5 a P st.next P.nKind 4 6
      refine ⟨0, some st.next, fin4 R1 g20 g23 g0 g2 (by omega), ?_⟩
      unfold Agrees; rw [dswV, if_pos (Or.inr h6 : P.nKind = kindByteList ∨ P.nKind = kindBitList)]; exact ⟨rfl, rfl⟩
    · obtain ⟨A0, R1⟩ := ko h4 h6
      obtain ⟨g20, g23, g0, g2, -⟩ := chain5 a P st.next P.nKind 4 6
      have hR : ∀ x w, viewA a P 0 x = some w →
          (Function.update (Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23
            (some (ofN st.next))) 23 (some (ofN st.next))) 28 (some (ofN P.nKind))) 30 (some 4)) 30 (some 6)) x = some w := by
        intro x w hx
        rw [Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
          Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
          Function.update_of_ne (viewA_ne hx (y := 28) (Or.inr (Or.inl rfl))),
          Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl)),
          Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl))]
        exact hx
      obtain ⟨alP, crP, rvP, qP⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) Hp
      obtain ⟨alE, crE, rvE, qE⟩ := Out.ctxEnd g C hx O (hcs_of g)
      have eqE : stP a P + cntP P = startOf m a + countOf m a := by rw [st_eq g C, cnt_eq g C]
      have dswk : ssz_deserialize_size.dsw m a = if st.pos ≠ startOf m a + countOf m a then
          (Except.error Status.TRAILING_BYTES : Except Nat Nat) else Except.ok (st.next - 0) := by
        rw [dsw_varOk g hp h0 hW, if_neg (by rintro (h | h) <;> [exact h4 h; exact h6 h])]
      by_cases hpe : st.pos = startOf m a + countOf m a
      · obtain ⟨A1, n1, hn1, h1⟩ := post87ok (u := out) (Qf := Q e m a) hf (a := a) (P := P) alP crP rvP qP alE crE rvE qE
          hpos64 (hcs_of g) hR (v := ofN st.next) g23 (by rw [hpe, eqE]) alS cwS qS
        have post : ∃ AA nn, nn ≤ 17 ∧ RF base out (Q e m a) (0x1de6 + 4) [] (viewA a P 0) 0x1e1c
            [(ofN a.size + 0x0, ofN st.next)] (viewF P 0) AA nn :=
          ⟨A0 ++ A1, 8 + n1, by omega, R1.trans h1⟩
        obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := 0) (k := 17)
          (W' := [(ofN a.size + 0x0, ofN st.next)]) (hW' _) post
        obtain ⟨hsz, hun⟩ := szMem g C O hnx64 tm hx
        refine ⟨0, some st.next, (mkRunOut (L1 := 71) hn QA Qtr seg O hnF D QF E (by rw [h10']; rfl)
          (fun n h => by cases h; exact hsz) hun).mono (by omega), ?_⟩
        unfold Agrees; rw [dswk, if_neg (by rw [not_not]; exact hpe)]; exact ⟨rfl, rfl⟩
      · obtain ⟨A1, n1, hn1, h1⟩ := post87err (u := out) (Qf := Q e m a) hf (a := a) (P := P) alP crP rvP qP alE crE rvE qE
          hpos64 (hcs_of g) hR (by rw [eqE]; exact hpe)
        have post : ∃ AA nn, nn ≤ 13 ∧ RF base out (Q e m a) (0x1de6 + 4) [] (viewA a P 0) 0x1e1c [] (viewF P 6) AA nn :=
          ⟨A0 ++ A1, 8 + n1, by omega, R1.trans h1⟩
        obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := 6) (k := 13) (W' := [])
          (fun w hw => by simp at hw) post
        refine ⟨6, none, (mkRunOut (L1 := 71) hn QA Qtr seg O hnF D QF E (by rw [h10']; rfl)
          (fun n h => by cases h) (fun p hw hs => ?_)).mono (by omega), ?_⟩
        · rw [show t.mem = out.mem from tm]; exact Out.unch g C hx O p hw hs
        · unfold Agrees; rw [dswk, if_pos (by rw [ne_eq]; exact hpe)]; exact ⟨rfl, rfl⟩

end

end Ssz.RISCV64.ssz_deserialize_size
