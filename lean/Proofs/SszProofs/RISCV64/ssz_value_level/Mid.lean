import SszProofs.RISCV64.ssz_value_level.Ends

/-! The middle blocks of `ssz_value_level`: the depth and the prologue stores, the
form test, label 10, label 20 (a `PartRef`) and the element node (`NODE`). -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference (levelDepth bitLength)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_value_level.Listed
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

/-- Weaken to a view list; entries may need `levelDepth` or address sums. -/
macro "wk2" : tactic => `(tactic| (apply Ssz.RISCV64.ssz_value_level.regsOf_weaken; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.cons_append, List.nil_append]; and_intros <;> first | decide | rfl | (constructor; decide)))

/-- The view after the depth loop. -/
def viewD (a : Args) (P : Pub) (m : Bytes) : Regs :=
  regsOf ([(30, ofN (levelDepth P.chunks)), (28, ofN P.kind), (7, ofN P.form), (6, ofN (slotB m a.slot)),
    (5, ofN P.p)] ++ fixL a)

theorem dec_ofN {x : Nat} (hx : x < 2 ^ 64) (h0 : x ≠ 0) : ofN x + 0xffffffffffffffff = ofN (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_of hx, toNat_of (by omega)]
  show (x + 18446744073709551615) % 2 ^ 64 = _
  omega

theorem pro2 (base : Addr) (a : Args) (P : Pub) :
    RunB base a P 0x10b6 (fun _ => []) (viewA a P) 0x10c8 (fun _ => []) (viewD a P) 259 := by
  by_cases hb : P.chunks < 2 ^ 64
  swap
  · exact ⟨[], 0, by omega, fun e m g => absurd (pub_lt g).2.2.2.2.1 hb⟩
  by_cases hc : P.chunks = 0
  · refine RunB.ofQ (fun e m g => by
      have L := pub_lt g
      refine RQ.weaken (q1 (brT (T := 0x10c8) at_16 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.2.1, hc]; simp) (by decide))) ?_
      have hd : levelDepth P.chunks = 0 := by rw [hc]; decide
      unfold viewD viewA fixL; rw [hd]; wk) ?_
    omega
  · refine RunB.ofQ (n := 1 + 1 + (4 * bitLength (P.chunks - 1) + 1)) (fun e m g => by
      have L := pub_lt g
      refine RQ.weaken (((q1 (brF at_16 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.2.1]; simpa using hc))).trans
        (q1 (addiR at_1a (by img) (by decide) rfl (by decide) rfl))).trans
        (loop (P.chunks - 1) 0 _ (by omega)
          rfl (by rw [Function.update_self, dec_ofN L.2.2.2.2.1 hc]) rfl)) ?_
      apply regsOf_weaken
      simp only [viewD, fixL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        List.cons_append, List.nil_append]
      and_intros <;> first | decide | rfl | (simp [levelDepth])) ?_
    have := bitLength_le (P.chunks - 1) (by omega)
    omega

/-! ## The prologue stores -/

/-- The six stores of the prologue: `depth`, then zero `mixin`, `length`, `c`, `walk_i`, `walk_v`. -/
def Wpro (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(lv a 0x28, ofN (levelDepth P.chunks)), (lv a 0x30, 0), (lv a 0x38, 0), (lv a 0x20, 0), (lv a 0x40, 0),
    (lv a 0x48, 0)]

theorem inlv_pro (a : Args) (P : Pub) : InLevel a.level (Wpro a P) := by unfold Wpro; inlv

theorem pro3 (base : Addr) (a : Args) (P : Pub) :
    RunB base a P 0x10c8 (fun _ => []) (viewD a P) 0x10e0 (fun _ => Wpro a P) (viewD a P) 6 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 40) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 48) (by decide) (by decide) rfl
    obtain ⟨l3, c3, q3'⟩ := stOk g (k := 56) (by decide) (by decide) rfl
    obtain ⟨l4, c4, q4'⟩ := stOk g (k := 32) (by decide) (by decide) rfl
    obtain ⟨l5, c5, q5'⟩ := stOk g (k := 64) (by decide) (by decide) rfl
    obtain ⟨l6, c6, q6'⟩ := stOk g (k := 72) (by decide) (by decide) rfl
    exact (((((q2 (store at_28 (by img) (by decide) rfl rfl l1 c1) q1').trans
      (q2 (storeZ at_2c (by img) (by decide) rfl l2 c2) q2')).trans
      (q2 (storeZ at_30 (by img) (by decide) rfl l3 c3) q3')).trans
      (q2 (storeZ at_34 (by img) (by decide) rfl l4 c4) q4')).trans
      (q2 (storeZ at_38 (by img) (by decide) rfl l5 c5) q5')).trans
      (q2 (storeZ at_3c (by img) (by decide) rfl l6 c6) q6')) (le_refl _)) (by funext m; rfl)

/-! ## The form test and label 10 -/

/-- The view of label 20: `t0` the `PartRef`, `t1` the base of its offset, `t3` the kind. -/
def view20 (a : Args) (P : Pub) (t0v : Addr) (t1 : Bytes → Addr) (m : Bytes) : Regs :=
  regsOf ((5, t0v) :: (6, t1 m) :: (28, ofN P.kind) :: fixL a)

/-- `form` ≠ `SSZ_FORM_PLACE`, a container: to label 40. -/
theorem nest9 (base : Addr) (a : Args) (P : Pub) (hf : P.form ≠ 0) (hk : P.kind = 9) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x11b6 (fun _ => Wpro a P)
      (fun _ => regsOf ((5, ofN P.p) :: fixL a)) 3 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    refine RQ.weaken (((q1 (brF at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1]; simpa using hf))).trans
      (q1 (liR at_44 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x11b6) at_46 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp) (by decide)))) ?_
    unfold viewD fixL; wk) (le_refl _)

/-- `form` ≠ `SSZ_FORM_PLACE`, not a container: label 20 with the `PartRef` at `p + 8`. -/
theorem nestP (base : Addr) (a : Args) (P : Pub) (hf : P.form ≠ 0) (hk : P.kind ≠ 9) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x111a (fun _ => Wpro a P)
      (view20 a P (ofN P.p + 0x8) (fun _ => ofN P.p)) 6 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    refine RQ.weaken (((((q1 (brF at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1]; simpa using hf))).trans
      (q1 (liR at_44 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_46 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1]; simpa using hk)))).trans
      (q1 (mvR at_4a (by img) (by decide) rfl (by decide) rfl))).trans
      ((q1 (addiR at_4c (by img) (by decide) rfl (by decide) rfl)).trans
      (q1 (jumpR (T := 0x111a) at_4e (by img) (by decide) (by decide))))) ?_
    unfold view20 viewD fixL; wk) (le_refl _)

/-- Label 10: the `ssz_size` load and its test. -/
theorem place0 (base : Addr) (a : Args) (P : Pub) (hf : P.form = 0) (hs : P.ssz = 0) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x111a (fun _ => Wpro a P)
      (view20 a P (ofN P.p) (fun m => ofN (slotB m a.slot))) 3 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    have V := pubv g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g g.safe.node24 (inlv_pro a P) (ofN_add _ _)
    refine RQ.weaken (((q1 (brT (T := 0x10f0) at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1, hf]; simp) (by decide))).trans
      (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q1 (brT (T := 0x111a) at_54 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.1, hs]; simp) (by decide)))) ?_
    unfold view20 viewD fixL; wk) (le_refl _)

/-- Label 10, a fixed-size container: to label 40. -/
theorem place9 (base : Addr) (a : Args) (P : Pub) (hf : P.form = 0) (hs : P.ssz ≠ 0) (hk : P.kind = 9) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x11b6 (fun _ => Wpro a P)
      (fun _ => regsOf ((5, ofN P.p) :: fixL a)) 5 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    have V := pubv g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g g.safe.node24 (inlv_pro a P) (ofN_add _ _)
    refine RQ.weaken (((((q1 (brT (T := 0x10f0) at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1, hf]; simp) (by decide))).trans
      (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q1 (brF at_54 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.1]; simpa using hs)))).trans
      (q1 (liR at_58 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x11b6) at_5a (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp) (by decide)))) ?_
    unfold viewD fixL; wk) (le_refl _)

/-- Label 10, a fixed-size type that is neither a container nor a vector: to label 50. -/
theorem placeB (base : Addr) (a : Args) (P : Pub) (hf : P.form = 0) (hs : P.ssz ≠ 0) (hk : P.kind ≠ 9)
    (hv : P.kind ≠ 7) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x11cc (fun _ => Wpro a P)
      (fun _ => regsOf ((29, ofN P.ssz) :: (5, ofN P.p) :: fixL a)) 7 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    have V := pubv g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g g.safe.node24 (inlv_pro a P) (ofN_add _ _)
    refine RQ.weaken (((((((q1 (brT (T := 0x10f0) at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1, hf]; simp) (by decide))).trans
      (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q1 (brF at_54 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.1]; simpa using hs)))).trans
      (q1 (liR at_58 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_5a (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1]; simpa using hk)))).trans
      (q1 (liR at_5e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x11cc) at_60 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1]; simpa using hv) (by decide)))) ?_
    unfold viewD fixL; wk) (le_refl _)

theorem ea_eq {nodes elem : Nat} (he : elem < 2 ^ 64) :
    ofN ((ofN elem).toNat * (0x48 : Addr).toNat) + ofN nodes = ofN (eAddr nodes elem) := by
  rw [toNat_of he, ofN_add]; unfold eAddr
  show ofN (elem * 72 + nodes) = ofN (nodes + 72 * elem)
  rw [Nat.add_comm, Nat.mul_comm]

/-- Label 10, a fixed-size vector: the element node, to label 30. -/
theorem placeV (base : Addr) (a : Args) (P : Pub) (hf : P.form = 0) (hs : P.ssz ≠ 0) (hv : P.kind = 7) :
    RunB base a P 0x10e0 (fun _ => Wpro a P) (viewD a P) 0x1172 (fun _ => Wpro a P)
      (view30 a P (fun m => u64At m (a.node + 8)) (fun _ => ofN P.p)) 14 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    have V := pubv g
    have hW := inlv_pro a P
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g g.safe.node24 hW (ofN_add _ _)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g g.safe.node16 hW (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g g.safe.ctx0 hW (add0 _)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g g.safe.node8 hW (ofN_add _ _)
    have run : RQ base e m a 0x10e0 (Wpro a P) (viewD a P m) _ _ _ _ _ := (((((((((q1 (brT (T := 0x10f0) at_40 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.1, hf]; simp) (by decide))).trans
      (q2 (load at_50 (by img) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (by rw [V.2.2.2.1]))) q1')).trans
      (q1 (brF at_54 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.2.1]; simpa using hs)))).trans
      (q1 (liR at_58 (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_5a (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hv]; simp)))).trans
      (q1 (liR at_5e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_60 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hv]; simp)))).trans
      (q2 (load at_64 (by img) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (by rw [V.2.2.2.2.2.1]))) q2')).trans
      ((q2 (load at_68 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [V.2.2.2.2.2.2]))) q3').trans
      ((q1 (liR at_6c (by img) (by decide) rfl (by decide))).trans
      ((q1 (mulR at_70 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (q1 (addR at_74 (by img) (by decide) rfl (by decide) rfl rfl))))))
    refine RQ.weaken (run.trans ((q2 (load at_76 (by img) (by decide) rfl (by decide) rfl l4 c4 v4) q4').trans
      (q1 (jumpR (T := 0x1172) at_78 (by img) (by decide) (by decide))))) ?_
    unfold view30 viewD fixL
    apply regsOf_weaken
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros <;> first | decide | rfl |
      (simp (config := { decide := true }) only [Function.update_apply, ite_true, ite_false]
       rw [ea_eq L.2.2.2.2.2.1])) (le_refl _)

end Ssz.RISCV64.ssz_value_level
