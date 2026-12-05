import SszProofs.RISCV64.ssz_build_proof.Tree6

/-! `ssz_build_proof`: the end of the tree loop and label 38 (0x9c4 to 0xa5e, the refusals, or the
`jal ssz_child_level` at 0xa42): `r36exit` (the loop test fails), `r38end` (`T ≤ depth`),
`r38packed`, `r38gap`, `r38child`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Reference (idxBit treeLoop valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- The loop ends: `treeLoop` gives `q` and the nodes. -/
theorem tl_end (h : At36 b e m a P lv w i s used0 acc T step q nodes u)
    (hn : ¬(step < T ∧ step < (refL m a i s).depth)) :
    treeLoop (sibR m a i s) (index m a) T (refL m a i s).depth 0 0 [] = (q, nodes) := by
  rw [← h.tl, treeLoop, if_neg hn]

/-- The view after the loop tests: registers 5 and 6 reloaded, register 7 extra. -/
theorem w38 (V : Regs) (n7 : V 7 = none) (t d s : Addr) : ∀ x v,
    Function.update (Function.update V 5 (some t)) 6 (some d) x = some v →
    Function.update (Function.update (Function.update (Function.update (Function.update V 7 (some s)) 5 (some t)) 6
      (some d)) 5 (some t)) 6 (some d) x = some v := by
  intro x v hx
  by_cases h6 : x = 6
  · subst h6; simpa using hx
  by_cases h5 : x = 5
  · subst h5; simpa using hx
  by_cases h7 : x = 7
  · subst h7
    rw [Function.update_of_ne h6, Function.update_of_ne h5] at hx
    have := n7.symm.trans hx
    simp at this
  · simp only [Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h7] at hx ⊢
    exact hx

set_option maxRecDepth 100000 in
/-- Label 36 when the loop test fails, then label 38 to its first test. -/
theorem r36exit (adm : Adm b e m a) (hb : 192 ≤ b) (h : At36 b e m a P lv w i s used0 acc T step q nodes u)
    (hn : ¬(step < T ∧ step < (refL m a i s).depth)) :
    ∃ A n, RQ Tr e.base u (Q b e m a) 0x9c4 [] (viewK m a e lv w (used0 + step)) 0xa20 []
      (Function.update (Function.update (viewK m a e lv w (used0 + step)) 5 (some (ofN T))) 6
        (some (ofN (refL m a i s).depth))) A n ∧ n ≤ 7 := by
  have := dD_lt m a
  have hT := h.hT
  have d64 := depth64 m a i s
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.cr.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb h.cr.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨l3, c3, q3'⟩ := ldF adm hb h.cr.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x48) = ofN step := h.sW
  have v2 : (writes u.mem []).read64 (sp1 e + 0x50) = ofN T := h.tW
  have v3 : (writes u.mem []).read64 (sp1 e + 0x58) = ofN (refL m a i s).depth := h.dW
  have L : RQ Tr e.base u (Q b e m a) 0x9c4 [] (viewK m a e lv w (used0 + step)) _ _ _ _ _ :=
    ((q2 hfq (load (base := e.base) (c0 := u) (R := viewK m a e lv w (used0 + step)) at_154 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1').trans
    (q2 hfq (load at_156 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q2 hfq (load at_158 (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3')
  have hst := h.sT
  have hsd := h.sD
  obtain ⟨l4, c4, q4'⟩ := ldF adm hb h.cr.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨l5, c5, q5'⟩ := ldF adm hb h.cr.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  by_cases h1 : T ≤ step
  · have R := ((L.trans (q1 hfq (brT (T := 0xa1c) at_15a (by imgB) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true h1) (by decide)))).trans
      (q2 hfq (load at_1ac (by imgB) (by decide) rfl (by decide) rfl l4 c4 v2) q4')).trans
      (q2 hfq (load at_1ae (by imgB) (by decide) rfl (by decide) rfl l5 c5 v3) q5')
    exact ⟨_, _, RQ.weaken R (w38 _ (by unfold viewK regsOf; rfl) _ _ _), by omega⟩
  · have h2 : (refL m a i s).depth ≤ step := by omega
    have R := (((L.trans (q1 hfq (brF at_15a (by imgB) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false h1)))).trans
      (q1 hfq (brT (T := 0xa1c) at_15e (by imgB) (by decide) rfl rfl
        (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true h2) (by decide)))).trans
      (q2 hfq (load at_1ac (by imgB) (by decide) rfl (by decide) rfl l4 c4 v2) q4')).trans
      (q2 hfq (load at_1ae (by imgB) (by decide) rfl (by decide) rfl l5 c5 v3) q5')
    exact ⟨_, _, RQ.weaken R (w38 _ (by unfold viewK regsOf; rfl) _ _ _), by omega⟩

/-- The view at the first test of label 38. -/
def view38 (m : Bytes) (a : Args) (e : Env) (lv w used T dp : Nat) : Regs :=
  Function.update (Function.update (viewK m a e lv w used) 5 (some (ofN T))) 6 (some (ofN dp))

set_option maxRecDepth 100000 in
/-- `T ≤ depth`: label 70. -/
theorem r38end {used : Nat} {dp : Nat} (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hle : T ≤ dp) :
    RQ Tr e.base u (Q b e m a) 0xa20 [] (view38 m a e lv w used T dp) 0xa5e [] (view38 m a e lv w used T dp)
      [.fetch (e.base + ofN 0xa20) 4] 1 :=
  q1 hfq (brT (T := 0xa5e) at_1b0 (by imgB) (by decide) rfl rfl (by rw [tk_geu hd hT]; exact decide_eq_true hle) (by decide))

set_option maxRecDepth 100000 in
/-- `T > depth`, a packed level: `PATH_INTO_PACKED`. -/
theorem r38packed {used : Nat} (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u)
    {dp : Nat} (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode = 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xa20 [] (view38 m a e lv w used T dp) 0xa9c [] (Function.update
      (Function.update (view38 m a e lv w used T dp) 7 (some (ofN (refL m a i s).mode))) 10 (some 0x1a)) A 5 := by
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l1, c1, v1, q1'⟩ := ldS ent adm h.auth (x := lv) (Or.inl ⟨by omega, by omega⟩) lv8
    (ad := ofN lv + 0x0) (add0 _)
  rw [(lvF h.st).1] at v1
  exact ⟨_, (((q1 hfq (brF (R := view38 m a e lv w used T dp) at_1b0 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu hd hT]; exact decide_eq_false (by omega)))).trans
    (q2 hfq (load at_1b4 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brT (T := 0xa96) at_1b8 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (refL_lt h.st).2.2.2.1]; exact decide_eq_true (by rw [hp]; rfl))
      (by decide)))).trans exPackedG⟩

end

end Ssz.RISCV64.ssz_build_proof
