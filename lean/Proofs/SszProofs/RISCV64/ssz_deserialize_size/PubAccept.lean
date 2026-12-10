import SszProofs.RISCV64.ssz_deserialize_size.PubResult
import SszProofs.RISCV64.ssz_deserialize_size.VarCall

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_child_level (Away)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {base : Addr} {a : Args} {P : Pub}

/-- The common trailing-byte test and, upon acceptance, the size store. -/
theorem trailingPublic (hp : P.nScr ≤ P.scr)
    {xn : List (Addr × Addr)} (hx : XN P xn) {J : Nat} {st : DState} {A : List Access} {n : Nat} {R : Regs} {v : Addr}
    (pre : ∀ e m out tr ca, Good base e m a P → Out base e m a P xn J out tr ca →
      topWalk m a = .ok st → RT base out (J + 4) [] (viewA a P 0) 0x1e02 [] R A n)
    (view : ∀ x w, viewA a P 0 x = some w → R x = some w) (sz : R 23 = some v) :
    PostPublic base a P xn J (.ok st) := by
  by_cases hEnd : st.pos = stP a P + cntP P
  · obtain ⟨B, H⟩ := post87okU base a P
    refine ⟨(A ++ B) ++ leaveAcc base 0x1e1c P.sp, (n + 9) + 13, fun e m out tr ca g O hw => ?_⟩
    have C := callFacts g hp
    obtain ⟨h10, Hpos, -⟩ := outAccept O hw
    have hcs := hcs_of g
    obtain ⟨alP, crP, rvP, _⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) Hpos
    obtain ⟨alE, crE, rvE, _⟩ := Out.ctxEnd g C hx O hcs
    obtain ⟨alS, cwS, _, _⟩ := szFacts g C O
    exact finishOutU g hp O h10
      ((pre e m out tr ca g O hw).trans
        (H out R st.pos (stP a P + cntP P) v view sz alP crP rvP alE crE rvE Hpos.1 hcs hEnd alS cwS)) rfl
  · obtain ⟨B, H⟩ := post87errU base a P
    refine ⟨(A ++ B) ++ leaveAcc base 0x1e1c P.sp, (n + 5) + 13, fun e m out tr ca g O hw => ?_⟩
    have C := callFacts g hp
    obtain ⟨h10, Hpos, -⟩ := outAccept O hw
    have hcs := hcs_of g
    obtain ⟨alP, crP, rvP, _⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) Hpos
    obtain ⟨alE, crE, rvE, _⟩ := Out.ctxEnd g C hx O hcs
    exact finishOutU g hp O h10
      ((pre e m out tr ca g O hw).trans
        (H out R st.pos (stP a P + cntP P) view alP crP rvP alE crE rvE Hpos.1 hcs hEnd)) rfl

theorem fixedAcceptPublic (hp : P.nScr ≤ P.scr) (st : DState) :
    PostPublic base a P (fixN P) 0x1dce (.ok st) := by
  obtain ⟨A, H⟩ := fix0U base a P
  refine trailingPublic hp (xn_fix P) (A := A) (n := 3) (R := Function.update (viewA a P 0) 23 (some (ofN P.nMem)))
    (v := ofN P.nMem) ?_ ?_ (by simp)
  · intro e m out tr ca g O hw
    have C := callFacts g hp
    have nm := node_away g hp (inFrame_fixW P) (k := 32) (by decide) (by decide)
    have hn : Away (WN base e a P (fixN P)) (ofN (nd m a + 32)) := by
      have := Wx_eq base e m a P (fixW P) (fixN P) (fixW_eq P)
      unfold Wx Wt at this
      rw [← this]
      exact nm
    obtain ⟨alM, crM, rvM, _⟩ := Out.desc g C (xn_fix P) O (rd_node g.ent (k := 32) (by decide) (by decide)) hn
      (ad := ofN (ndP a P) + 0x20) (by rw [← nd_eq g]; addrEqS)
    have rv : out.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem := by rw [rvM, ← (pubv2 g).2.1]; rfl
    exact H out alM crM rv
  · intro x w hx
    rw [Function.update_of_ne]
    · exact hx
    · intro h
      subst h
      rw [show viewA a P 0 23 = none from rfl] at hx
      cases hx

private theorem varBranchInput (hp : P.nScr ≤ P.scr)
    {e : Env} {m : Bytes} {out : CPU} {tr : List Event} {ca : Env} {st : DState}
    (g : Good base e m a P) (O : Out base e m a P (varN P) 0x1de6 out tr ca)
    (hw : topWalk m a = .ok st) :
    (spc P + 0x28).toNat % 8 = 0 ∧ out.mem.canRead (spc P + 0x28) 8 = true ∧
    out.mem.read64 (spc P + 0x28) = ofN st.next ∧
    (ofN (ndP a P) + 0x0).toNat % 8 = 0 ∧ out.mem.canRead (ofN (ndP a P) + 0x0) 8 = true ∧
    out.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind ∧ P.nKind < 2 ^ 64 := by
  have C := callFacts g hp
  have Hn := (outAccept O hw).2.2
  obtain ⟨alN, crN, rvN, _⟩ := Out.cur g C (xn_var P) O (k := 40) (Or.inr rfl) Hn
  have nm := node_away g hp (inFrame_varW P) (k := 0) (by decide) (by decide)
  have hn : Away (WN base e a P (varN P)) (ofN (nd m a + 0)) := by
    have := Wx_eq base e m a P (varW P) (varN P) (varW_eq P)
    unfold Wx Wt at this
    rw [← this]
    exact nm
  obtain ⟨alK, crK, rvK, _⟩ := Out.desc g C (xn_var P) O (rd_node g.ent (k := 0) (by decide) (by decide)) hn
    (ad := ofN (ndP a P) + 0x0) (by rw [← nd_eq g]; addrEqS)
  have rv : out.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind := by rw [rvK, ← (pubv2 g).1]; rfl
  exact ⟨alN, crN, rvN, alK, crK, rv, (pub_lt g).1⟩

theorem variableAcceptPublic (hp : P.nScr ≤ P.scr) (st : DState) :
    PostPublic base a P (varN P) 0x1de6 (.ok st) := by
  obtain ⟨A4, A6, Ao, H⟩ := var0U base a P
  obtain ⟨B, WB⟩ := t88U base (ofN a.size)
  have finishBits : ∀ {A : List Access} {n : Nat} {R : Regs},
      (∀ e m out tr ca, Good base e m a P → Out base e m a P (varN P) 0x1de6 out tr ca →
        topWalk m a = .ok st → RT base out 0x1dea [] (viewA a P 0) 0x1e0e [] R A n) →
      R 20 = some (ofN a.size) → R 23 = some (ofN st.next) → R 0 = some 0 → R 2 = some (spc P) →
      PostPublic base a P (varN P) 0x1de6 (.ok st) := by
    intro A n R pre h20 h23 h0 h2
    refine ⟨(A ++ B) ++ leaveAcc base 0x1e1c P.sp, (n + 5) + 13, fun e m out tr ca g O hw => ?_⟩
    obtain ⟨alS, cwS, _, _⟩ := szFacts g (callFacts g hp) O
    have tb := WB out [] R (ofN st.next) h20 h23 h0 alS cwS
    have hsp : (Function.update (Function.update R 10 (some 0)) 10 (some 0)) 2 = some (spc P) := by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact h2
    exact finishOutU g hp O (outAccept O hw).1 ((pre e m out tr ca g O hw).trans tb) hsp
  by_cases h4 : P.nKind = 4
  · obtain ⟨h20, h23, h0, h2⟩ := chain4 a P st.next P.nKind 4
    refine finishBits (A := A4) (n := 6) ?_ h20 h23 h0 h2
    intro e m out tr ca g O hw
    obtain ⟨alN, crN, rvN, alK, crK, rvK, hk⟩ := varBranchInput hp g O hw
    exact (H out st.next alN crN rvN alK crK rvK hk).1 h4
  by_cases h6 : P.nKind = 6
  · obtain ⟨h20, h23, h0, h2, _⟩ := chain5 a P st.next P.nKind 4 6
    refine finishBits (A := A6) (n := 8) ?_ h20 h23 h0 h2
    intro e m out tr ca g O hw
    obtain ⟨alN, crN, rvN, alK, crK, rvK, hk⟩ := varBranchInput hp g O hw
    exact (H out st.next alN crN rvN alK crK rvK hk).2.1 h6
  · obtain ⟨_, h23, _, _, _⟩ := chain5 a P st.next P.nKind 4 6
    refine trailingPublic hp (xn_var P) (A := Ao) (n := 8) ?_ ?_ h23
    · intro e m out tr ca g O hw
      obtain ⟨alN, crN, rvN, alK, crK, rvK, hk⟩ := varBranchInput hp g O hw
      exact (H out st.next alN crN rvN alK crK rvK hk).2.2 h4 h6
    · intro x w hx
      rw [Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
        Function.update_of_ne (viewA_ne hx (y := 30) (Or.inr (Or.inr rfl))),
        Function.update_of_ne (viewA_ne hx (y := 28) (Or.inr (Or.inl rfl))),
        Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl)),
        Function.update_of_ne (viewA_ne hx (y := 23) (Or.inl rfl))]
      exact hx

end

end Ssz.RISCV64.ssz_deserialize_size
