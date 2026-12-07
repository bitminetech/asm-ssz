import SszProofs.RISCV64.ssz_deserialize_size.Top

/-! The dispatch of `DE_TOP` on the root node (linked offsets 0x19dc to the two `jal`s and
to the refusal of a fixed-size root whose encoding has the wrong length). -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem tkE {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .eq (ofN x) (ofN y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e; apply h; have := congrArg BitVec.toNat e; rwa [toNat_of hx, toNat_of hy] at this

theorem tkN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ne (ofN x) (ofN y) = !decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
    intro e; apply h; have := congrArg BitVec.toNat e; rwa [toNat_of hx, toNat_of hy] at this

theorem pub_lt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    P.nKind < 2 ^ 64 ∧ P.nSsz < 2 ^ 64 ∧ P.bCnt < 2 ^ 64 ∧ P.nMem < 2 ^ 64 := by
  have V := pubv g
  have V2 := pubv2 g
  rw [← V2.1, ← V.2.2.2.2.2.2, ← V2.2.2.2, ← V2.2.1]
  exact ⟨u64_lt _ _, u64_lt _ _, u64_lt _ _, u64_lt _ _⟩

/-- At the `jal`. -/
def callL (a : Args) (P : Pub) : List (Nat × Addr) :=
  [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.serialized), (20, ofN a.size),
   (21, ofN a.scratch), (22, 0), (10, ofN (a.scratch + 96)), (11, ofN (ndP a P)), (12, spc P), (13, spc P + 0x20)]

def viewJ (a : Args) (P : Pub) : Regs := regsOf (callL a P)

/-- The form and cursor stores of a fixed-size root and of a variable-size root. -/
def fixW (P : Pub) : List (Addr × Addr) := [(P.sp + -(ofN 160) + 0x10, 0), (P.sp + -(ofN 160) + 0x28, ofN P.nMem)]
def varW (P : Pub) : List (Addr × Addr) := [(P.sp + -(ofN 160) + 0x10, 0x2)]

def Wx (base : Addr) (a : Args) (P : Pub) (x : List (Addr × Addr)) : Env → Bytes → List (Addr × Addr) :=
  fun e m => Wt base a P e m ++ x

/-- The variable-size root: to its `jal`. -/
theorem varSetup (base : Addr) (a : Args) (P : Pub) (h0 : P.nSsz = 0) :
    RunG base a P 0x19dc (Wt base a P) (fun _ _ => viewK a P) 0x1a26 (Wx base a P (varW P)) (fun _ _ => viewJ a P) 8 := by
  exact RunG.ofQ (fun e m g => by
    have L := pub_lt g
    obtain ⟨t2a, t2c, t2q⟩ := st_loc g (k := 16) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x10) rfl
    have A := ((((((q1 (base := base) (e := e) (m := m) (a := a) (brT (W := Wt base a P e m) (R := viewK a P) at_ac
        (by imgS) (by decide) rfl rfl (by rw [h0]; decide) (T := 0x1a1a) (by decide))).trans
      (q1 (liR at_ea (by imgS) (by decide) rfl (by decide)))).trans
      (q2 (store at_ec (by imgS) (by decide) rfl rfl t2a t2c) t2q)).trans
      (q1 (mvR at_ee (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_f0 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_f2 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (addiR at_f4 (by imgS) (by decide) rfl (by decide) rfl))
    have Aw := A.weaken (R2 := viewJ a P) (by unfold viewJ callL viewK spc coreL; wk)
    exact Aw) (by decide)



/-- A fixed-size root goes to the call (label 83) when it is a container or a vector, or
when the encoding has exactly its size. -/
def FixGo (P : Pub) : Prop := P.nKind = 9 ∨ P.nKind = 7 ∨ P.bCnt = P.nSsz

theorem fixDispatch (base : Addr) (a : Args) (P : Pub) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    RunG base a P 0x19dc (Wt base a P) (fun _ _ => viewK a P) 0x19fc (Wt base a P) (fun _ _ => viewK a P) 6 := by
  by_cases h9 : P.nKind = 9
  · exact RunG.ofQ (fun e m g => by
      have L := pub_lt g
      have A := ((q1 (base := base) (e := e) (m := m) (a := a) (brF (W := Wt base a P e m) (R := viewK a P) at_ac
          (by imgS) (by decide) rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkE L.2.1 (by decide)]; simp [h0]))).trans
        (q1 (liR at_b0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brT at_b2 (by imgS) (by decide) rfl rfl
          (by rw [show (0x9 : Addr) = ofN 9 from rfl, tkE L.1 (by decide)]; simp [h9]) (T := 0x19fc) (by decide)))
      exact A.weaken (by unfold viewK coreL; wk)) (by decide)
  by_cases h7 : P.nKind = 7
  · exact RunG.ofQ (fun e m g => by
      have L := pub_lt g
      have A := ((((q1 (base := base) (e := e) (m := m) (a := a) (brF (W := Wt base a P e m) (R := viewK a P) at_ac
          (by imgS) (by decide) rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkE L.2.1 (by decide)]; simp [h0]))).trans
        (q1 (liR at_b0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_b2 (by imgS) (by decide) rfl rfl
          (by rw [show (0x9 : Addr) = ofN 9 from rfl, tkE L.1 (by decide)]; simp [h9])))).trans
        (q1 (liR at_b6 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brT at_b8 (by imgS) (by decide) rfl rfl
          (by rw [show (0x7 : Addr) = ofN 7 from rfl, tkE L.1 (by decide)]; simp [h7]) (T := 0x19fc) (by decide)))
      exact A.weaken (by unfold viewK coreL; wk)) (by decide)
  have hc : P.bCnt = P.nSsz := by unfold FixGo at hg; omega
  exact RunG.ofQ (fun e m g => by
    have L := pub_lt g
    have A := (((((q1 (base := base) (e := e) (m := m) (a := a) (brF (W := Wt base a P e m) (R := viewK a P) at_ac
        (by imgS) (by decide) rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkE L.2.1 (by decide)]; simp [h0]))).trans
      (q1 (liR at_b0 (by imgS) (by decide) rfl (by decide)))).trans
      (q1 (brF at_b2 (by imgS) (by decide) rfl rfl
        (by rw [show (0x9 : Addr) = ofN 9 from rfl, tkE L.1 (by decide)]; simp [h9])))).trans
      (q1 (liR at_b6 (by imgS) (by decide) rfl (by decide)))).trans
      (q1 (brF at_b8 (by imgS) (by decide) rfl rfl
        (by rw [show (0x7 : Addr) = ofN 7 from rfl, tkE L.1 (by decide)]; simp [h7])))).trans
      (q1 (brT at_bc (by imgS) (by decide) rfl rfl
        (by unfold cntP; rw [tkE L.2.2.1 L.2.1]; simp [hc]) (T := 0x19fc) (by decide)))
    exact A.weaken (by unfold viewK coreL; wk)) (by decide)

/-- A descriptor word is away from every store before the call. -/
theorem away_nd {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (op : OnPath m a)
    {x : Nat} (hx : ReadOk m a x) (h1 : a.type ≤ x) (h2 : x + 8 ≤ a.type + u64At m a.type)
    {L : List (Addr × Addr)} (hL : InFrame P.sp L) :
    Away (enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P ++ L) (ofN x) := by
  have V := pubv g
  have IF := InFrame.append (InFrame.append (inFrame_enter e.cpu) (by rw [← V.1]; exact inFrame_topW a P))
    (by rw [← V.1]; exact hL)
  have h := Away.append (away_frame g.adm hx IF) (away_scr g.ent op h1 h2 (inScr_ctx base a P))
  intro w hw
  simp only [List.mem_append] at hw
  apply h w
  rcases hw with (((h1 | h1) | h1) | h1) | h1
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))
  · exact List.mem_append_right _ (List.mem_append_left _ h1)
  · exact List.mem_append_right _ (List.mem_append_right _ h1)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
  · exact List.mem_append_left _ (List.mem_append_right _ h1)

/-- A fixed-size root: from label 83 to its `jal`. -/
theorem fixSetup (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) :
    RunG base a P 0x19fc (Wt base a P) (fun _ _ => viewK a P) 0x1a0e (Wx base a P (fixW P)) (fun _ _ => viewJ a P) 9 := by
  exact RunG.ofQ (fun e m g => by
    have V := pubv g
    have V2 := pubv2 g
    have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
    have tF := desc_facts g.ent
    have hr := tF.2.2.2.2.1
    have hnc := tF.2.2.2.2.2.1
    have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
    have rm := rd_node g.ent (k := 32) (by decide) (by decide)
    obtain ⟨t2a, t2c, t2q⟩ := st_loc g (k := 16) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x10) rfl
    obtain ⟨t5a, t5c, t5q⟩ := st_loc g (k := 40) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x28) rfl
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g.adm rm (W := Wt base a P e m ++ [(P.sp + -(ofN 160) + 0x10, 0)])
      (away_nd g op rm (by unfold nd; omega) (by unfold nd; omega) (L := [(P.sp + -(ofN 160) + 0x10, 0)])
        (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
          exact ⟨144, by omega, by omega, by bv_omega⟩))
      (ad := ofN (ndP a P) + 0x20) (by rw [← nd_eq g]; addrEqS)
    have A := (((((((q2 (base := base) (e := e) (m := m) (a := a) (storeZ (W := Wt base a P e m) (R := viewK a P)
        at_cc (by imgS) (by decide) rfl t2a t2c) t2q).trans
      (q2 (load at_ce (by imgS) (by decide) rfl (by decide) rfl l1 c1
        (v1.trans (congrArg (BitVec.ofNat 64) V2.2.1))) q1')).trans
      (q1 (addRv at_d2 (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN P.nMem) (BitVec.add_zero _)))).trans
      (q2 (store at_d4 (by imgS) (by decide) rfl rfl t5a t5c) t5q)).trans
      (q1 (mvR at_d6 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_d8 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_da (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (addiR at_dc (by imgS) (by decide) rfl (by decide) rfl))
    exact (A.weaken (R2 := viewJ a P) (by unfold viewJ callL viewK spc coreL; wk)).congrW
      (by simp only [Wx, Wt, fixW, List.append_assoc, List.cons_append, List.nil_append])) (by decide)

/-- The refusal code of a fixed-size root whose encoding has the wrong length. -/
def refCode (P : Pub) : Nat := if P.nKind = 3 then 0x1c else 5

/-- At label 89 with status `c`. -/
def viewE (a : Args) (P : Pub) (c : Nat) : Regs :=
  regsOf [(10, ofN c), (0, 0), (2, P.sp + -(ofN 160)), (20, ofN a.size)]

theorem fixRefuse (base : Addr) (a : Args) (P : Pub) (h0 : P.nSsz ≠ 0) (hg : ¬FixGo P) :
    RunG base a P 0x19dc (Wt base a P) (fun _ _ => viewK a P) 0x1a50 (Wt base a P)
      (fun _ _ => viewE a P (refCode P)) 11 := by
  have h9 : P.nKind ≠ 9 := fun h => hg (Or.inl h)
  have h7 : P.nKind ≠ 7 := fun h => hg (Or.inr (Or.inl h))
  have hc : P.bCnt ≠ P.nSsz := fun h => hg (Or.inr (Or.inr h))
  by_cases h3 : P.nKind = 3
  · exact RunG.ofQ (fun e m g => by
      have L := pub_lt g
      have A := ((((((((q1 (base := base) (e := e) (m := m) (a := a) (brF (W := Wt base a P e m) (R := viewK a P) at_ac
          (by imgS) (by decide) rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkE L.2.1 (by decide)]; simp [h0]))).trans
        (q1 (liR at_b0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_b2 (by imgS) (by decide) rfl rfl
          (by rw [show (0x9 : Addr) = ofN 9 from rfl, tkE L.1 (by decide)]; simp [h9])))).trans
        (q1 (liR at_b6 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_b8 (by imgS) (by decide) rfl rfl
          (by rw [show (0x7 : Addr) = ofN 7 from rfl, tkE L.1 (by decide)]; simp [h7])))).trans
        (q1 (brF at_bc (by imgS) (by decide) rfl rfl (by unfold cntP; rw [tkE L.2.2.1 L.2.1]; simp [hc])))).trans
        (q1 (liR at_c0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (liR at_c2 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_c4 (by imgS) (by decide) rfl rfl
          (by rw [show (0x3 : Addr) = ofN 3 from rfl, tkN L.1 (by decide)]; simp [h3])))
      have B := (A.trans (q1 (liR at_c8 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (jumpR at_ca (by imgS) (by decide) (T := 0x1a50) (by decide)))
      exact B.weaken (by unfold viewE refCode; rw [if_pos h3]; unfold viewK coreL; wk)) (by decide)
  · exact RunG.ofQ (fun e m g => by
      have L := pub_lt g
      have A := ((((((((q1 (base := base) (e := e) (m := m) (a := a) (brF (W := Wt base a P e m) (R := viewK a P) at_ac
          (by imgS) (by decide) rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkE L.2.1 (by decide)]; simp [h0]))).trans
        (q1 (liR at_b0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_b2 (by imgS) (by decide) rfl rfl
          (by rw [show (0x9 : Addr) = ofN 9 from rfl, tkE L.1 (by decide)]; simp [h9])))).trans
        (q1 (liR at_b6 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brF at_b8 (by imgS) (by decide) rfl rfl
          (by rw [show (0x7 : Addr) = ofN 7 from rfl, tkE L.1 (by decide)]; simp [h7])))).trans
        (q1 (brF at_bc (by imgS) (by decide) rfl rfl (by unfold cntP; rw [tkE L.2.2.1 L.2.1]; simp [hc])))).trans
        (q1 (liR at_c0 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (liR at_c2 (by imgS) (by decide) rfl (by decide)))).trans
        (q1 (brT at_c4 (by imgS) (by decide) rfl rfl
          (by rw [show (0x3 : Addr) = ofN 3 from rfl, tkN L.1 (by decide)]; simp [h3]) (T := 0x1a50) (by decide)))
      exact A.weaken (by unfold viewE refCode; rw [if_neg h3]; unfold viewK coreL; wk)) (by decide)

end Ssz.RISCV64.ssz_deserialize_size
