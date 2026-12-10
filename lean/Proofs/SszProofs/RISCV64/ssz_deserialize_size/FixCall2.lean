import SszProofs.RISCV64.ssz_deserialize_size.Store

/-! The runs that call the callee for a fixed-size root: the callee refuses, the encoding has
trailing bytes, or the root is accepted. -/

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

theorem RunOut.mono {base : Addr} {e : Env} {m : Bytes} {a : Args} {L L' c : Nat} {sz : Option Nat}
    (h : RunOut base e m a L c sz) (hl : L ≤ L') : RunOut base e m a L' c sz := by
  obtain ⟨t, evs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨t, evs, h1, h2, by omega, h4, h5, h6, h7, h8⟩

theorem inFrame_fixW (P : Pub) : InFrame P.sp (fixW P) := by
  intro w hw
  simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨144, by omega, by omega, by bv_omega⟩
  · exact ⟨120, by omega, by omega, by bv_omega⟩

theorem inFrame_varW (P : Pub) : InFrame P.sp (varW P) := by
  intro w hw
  simp only [varW, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  exact ⟨144, by omega, by omega, by bv_omega⟩

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

theorem hcs_of (g : Good base e m a P) : stP a P + cntP P < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, end56, -⟩ := g.ent
  have V := pubv2 g
  unfold stP cntP
  rw [← V.2.2.1, ← V.2.2.2]
  unfold byteListOffset byteListCount at end56
  have := u64_lt m (a.serialized + 8)
  have := u64_lt m (a.serialized + 16)
  show a.serialized + bOff m a + bCnt m a < _
  unfold bOff bCnt; omega

/-- The descriptor word at the node, after the stores of a path with frame stores `L`. -/
theorem node_away (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {L : List (Addr × Addr)} (hL : InFrame P.sp L)
    {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) :
    Away (enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P ++ L) (ofN (nd m a + k)) := by
  have V := pubv g
  have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
  have tF := desc_facts g.ent
  have hr := tF.2.2.2.2.1
  have hnc := tF.2.2.2.2.2.1
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  exact away_nd g op (rd_node g.ent hk hk8) (by unfold nd; omega) (by unfold nd; omega) hL

/-- The run for a fixed-size root that calls the callee. -/
theorem fixCall (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    ∃ c sz, RunOut base e m a (120 + ssz_decode_value.stepsFor 22) c sz ∧ Agrees m a c sz := by
  have hD := decAll
  have C := callFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have V2 := pubv2 g
  have PL := pub_lt g
  have sl := slN_eq g C
  have big := spBig C
  have hx := xn_fix P
  have hs0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rw [nrZ g]; exact h0
  obtain ⟨hsl, hst⟩ := deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs0
  have hform : u64At (mcOf base e a P (fixN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    rw [hsl]
    show _ = formPlace
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formF C
  have hnx : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (fixN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := fun _ => by
    rw [show slN P + 40 = (P.sp - ofN 120).toNat by rw [sl]; bv_omega, w_nextF C, nrM g, Nat.mod_eq_of_lt PL.2.2.2]
  obtain ⟨e', out, trace, A, n, hn, QA, Qtr, seg, O⟩ := callTo hD g hp (fixW_eq P) hx hform hnx
    (J := 0x1dce) (rel := 0xfffffffffffff772) at_de (by imgS) (by decide) (by decide) (fixRun base a P hp h0 hg)
  have CF := O.CF
  have Rv := CF.result _ _ O.G.result
  rw [hsl, hst] at Rv
  have c64 : (out.reg 10).toNat < 2 ^ 64 := (out.reg 10).isLt
  have h10 : out.reg 10 = ofN (out.reg 10).toNat := reg_ofN _
  have Rv' : Verdict (fixWalk m a) (out.reg 10).toNat _ (slN P + 32) _ _ := Rv
  clear Rv
  generalize hc : (out.reg 10).toNat = c at Rv' c64 h10
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  rcases hW : fixWalk m a with c' | st
  · -- the callee refuses
    rw [hW] at Rv'
    unfold Verdict at Rv'
    have hne : c' ≠ 0 := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ (by unfold fixWalk at hW; exact hW)
    have hc' : c ≠ 0 := by rw [Rv']; exact hne
    have post : ∃ AA nn, nn ≤ 2 ∧ RF base out (Q e m a) (0x1dce + 4) [] (viewA a P c) 0x1e1c [] (viewF P c) AA nn := by
      obtain ⟨AA, h⟩ := postErr (u := out) (Qf := Q e m a) hf (a := a) (P := P) at_e2 (by imgS) (by decide) (by decide)
        (c := c) hc' c64
      exact ⟨AA, 2, le_refl _, h.weaken (by unfold viewF viewA; wk)⟩
    obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := c) (k := 2) (W' := [])
      (fun w hw => by simp at hw) post
    refine ⟨c, none, (mkRunOut (L1 := 78) hn QA Qtr seg O hnF D QF E (by rw [h10']; exact toNat_of c64)
      (fun n h => by cases h) (fun p hw hs => ?_)).mono (by omega), ?_⟩
    · rw [show t.mem = out.mem from tm]; exact Out.unch g C hx O p hw hs
    · have := dsw_fixErr g hp h0 hg hW
      unfold Agrees; rw [this]; exact ⟨Rv', rfl⟩
  · -- the callee accepts
    rw [hW] at Rv'
    unfold Verdict at Rv'
    obtain ⟨hc0, ⟨hpos64, hposv⟩, -, -⟩ := Rv'
    have c0 : c = 0 := hc0
    subst c0
    have Hp : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos := ⟨hpos64, hposv⟩
    obtain ⟨alP, crP, rvP, qP⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) Hp
    obtain ⟨alE, crE, rvE, qE⟩ := Out.ctxEnd g C hx O (hcs_of g)
    have nm := node_away g hp (inFrame_fixW P) (k := 32) (by decide) (by decide)
    have hA : Away (WN base e a P (fixN P)) (ofN (nd m a + 32)) := by
      have := Wx_eq base e m a P (fixW P) (fixN P) (fixW_eq P)
      unfold Wx Wt at this; rw [← this]; exact nm
    obtain ⟨alM, crM, rvM, qM⟩ := Out.desc g C hx O (rd_node g.ent (k := 32) (by decide) (by decide)) hA
      (ad := ofN (ndP a P) + 0x20) (by rw [← nd_eq g]; addrEqS)
    have rvM' : out.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem := by rw [rvM, ← V2.2.1]; rfl
    obtain ⟨A0, F0⟩ := fix0 (u := out) (Qf := Q e m a) hf (a := a) (P := P) alM crM rvM' qM
    have hR : ∀ x w, viewA a P 0 x = some w →
        (Function.update (viewA a P 0) 23 (some (ofN P.nMem))) x = some w := by
      intro x w hx
      rw [Function.update_of_ne]; exact hx
      intro h; subst h
      rw [show viewA a P 0 23 = none from rfl] at hx; cases hx
    have eqE : stP a P + cntP P = startOf m a + countOf m a := by rw [st_eq g C, cnt_eq g C]
    by_cases hpe : st.pos = startOf m a + countOf m a
    · -- no trailing bytes: the size store
      obtain ⟨alS, cwS, qS, hW'⟩ := szFacts g C O
      obtain ⟨A1, n1, hn1, h1⟩ := post87ok (u := out) (Qf := Q e m a) hf (a := a) (P := P) alP crP rvP qP alE crE rvE qE
        hpos64 (hcs_of g) (R := Function.update (viewA a P 0) 23 (some (ofN P.nMem))) hR (v := ofN P.nMem)
        (by simp) (by rw [hpe, eqE]) alS cwS qS
      have post : ∃ AA nn, nn ≤ 12 ∧ RF base out (Q e m a) (0x1dce + 4) [] (viewA a P 0) 0x1e1c
          [(ofN a.size + 0x0, ofN P.nMem)] (viewF P 0) AA nn :=
        ⟨A0 ++ A1, 3 + n1, by omega, F0.trans h1⟩
      obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := 0) (k := 12)
        (W' := [(ofN a.size + 0x0, ofN P.nMem)]) (hW' _) post
      obtain ⟨hsz, hun⟩ := szMem g C O PL.2.2.2 tm hx
      refine ⟨0, some P.nMem, (mkRunOut (L1 := 78) hn QA Qtr seg O hnF D QF E (by rw [h10']; rfl)
        (fun n h => by cases h; exact hsz) hun).mono (by omega), ?_⟩
      have := dsw_fixOk g hp h0 hg hW
      unfold Agrees; rw [this, if_neg (by rw [not_not]; exact hpe)]; exact ⟨rfl, rfl⟩
    · -- trailing bytes: refusal 6
      obtain ⟨A1, n1, hn1, h1⟩ := post87err (u := out) (Qf := Q e m a) hf (a := a) (P := P) alP crP rvP qP alE crE rvE qE
        hpos64 (hcs_of g) (R := Function.update (viewA a P 0) 23 (some (ofN P.nMem))) hR (by rw [eqE]; exact hpe)
      have post : ∃ AA nn, nn ≤ 8 ∧ RF base out (Q e m a) (0x1dce + 4) [] (viewA a P 0) 0x1e1c [] (viewF P 6) AA nn :=
        ⟨A0 ++ A1, 3 + n1, by omega, F0.trans h1⟩
      obtain ⟨t, AF, nF, hnF, D, QF, E, h10', tm⟩ := finishOut g hp hx O h10 (c' := 6) (k := 8) (W' := [])
        (fun w hw => by simp at hw) post
      refine ⟨6, none, (mkRunOut (L1 := 78) hn QA Qtr seg O hnF D QF E (by rw [h10']; rfl)
        (fun n h => by cases h) (fun p hw hs => ?_)).mono (by omega), ?_⟩
      · rw [show t.mem = out.mem from tm]; exact Out.unch g C hx O p hw hs
      · have := dsw_fixOk g hp h0 hg hW
        unfold Agrees; rw [this, if_pos (by rw [ne_eq]; exact hpe)]; exact ⟨rfl, rfl⟩

end

end Ssz.RISCV64.ssz_deserialize_size
