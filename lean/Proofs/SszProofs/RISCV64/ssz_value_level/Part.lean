import SszProofs.RISCV64.ssz_value_level.Fin

/-! Label 20 of `ssz_value_level` (a `PartRef`: labels 21, 22 and 23) and the element
node (`NODE`) before label 30. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_value_level.Listed
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

/-- The view after the `PartRef` loads: `t0` the part, `a4` its count, `t3` the kind. -/
def view21 (a : Args) (P : Pub) (r : Nat) (t1 : Bytes → Addr) (m : Bytes) : Regs :=
  regsOf ((5, ofN (u64At m r) + t1 m) :: (14, ofN (u64At m (r + 8))) :: (28, ofN P.kind) :: fixL a)

section
variable {base : Addr} {a : Args} {P : Pub}

theorem pre20 (r : Nat) (t0v : Addr) (ht : t0v = ofN r) (t1 : Bytes → Addr)
    (hr : ∀ e m, Good base e m a P → ReadSafe m a r ∧ ReadSafe m a (r + 8)) :
    RunB base a P 0x111a (fun _ => Wpro a P) (view20 a P t0v t1) 0x1126 (fun _ => Wpro a P)
      (view21 a P r t1) 4 := by
  exact RunB.ofQ (fun e m g => by
    have hW := inlv_pro a P
    obtain ⟨R0, R8⟩ := hr e m g
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g R0 hW (ad := t0v + 0x0) (by rw [add0, ht])
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g R8 hW (ad := t0v + 0x8) (by rw [ht]; exact ofN_add r 8)
    refine RQ.weaken ((((q2 (load at_7a (by img) (by decide) rfl (by decide) rfl l1 c1 v1) q1').trans
      (q1 (addR at_7e (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (load at_80 (by img) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
      (q1 (mvR at_84 (by img) (by decide) rfl (by decide) rfl))) ?_
    unfold view21 view20 fixL; wk) (le_refl _)

theorem part9 (r : Nat) (t1 : Bytes → Addr) (hk : P.kind = 9) :
    RunB base a P 0x1126 (fun _ => Wpro a P) (view21 a P r t1) 0x11b6 (fun _ => Wpro a P)
      (fun m => regsOf ((5, ofN (u64At m r) + t1 m) :: fixL a)) 2 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    refine RQ.weaken ((q1 (liR at_86 (by img) (by decide) rfl (by decide))).trans
      (q1 (brT (T := 0x11b6) at_88 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp) (by decide)))) ?_
    unfold view21 fixL; wk) (le_refl _)

/-- The two stores of a list: `length` := count, `mixin` := 1. -/
def Wlen (a : Args) (P : Pub) (r : Nat) (m : Bytes) : List (Addr × Addr) :=
  Wpro a P ++ [(lv a 0x38, ofN (u64At m (r + 8))), (lv a 0x30, 0x1)]

theorem inlv_len (a : Args) (P : Pub) (r : Nat) (m : Bytes) : InLevel a.level (Wlen a P r m) :=
  inLevel_app (inlv_pro a P) (by inlv)

theorem part4 (r : Nat) (t1 : Bytes → Addr) (hk : P.kind = 4) :
    RunB base a P 0x1126 (fun _ => Wpro a P) (view21 a P r t1) 0x11cc (Wlen a P r)
      (fun m => regsOf ((29, ofN (u64At m (r + 8))) :: (5, ofN (u64At m r) + t1 m) :: fixL a)) 9 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have L := pub_lt g
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 56) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 48) (by decide) (by decide) rfl
    refine RQ.weaken ((((((((q1 (liR at_86 (by img) (by decide) rfl (by decide))).trans
      (q1 (brF at_88 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp)))).trans
      (q1 (liR at_8c (by img) (by decide) rfl (by decide)))).trans
      (q1 (liR at_8e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_90 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp)))).trans
      (q2 (store at_94 (by img) (by decide) rfl rfl l1 c1) q1')).trans
      (q2 (store at_96 (by img) (by decide) rfl rfl l2 c2) q2')).trans
      ((q1 (mvR at_9a (by img) (by decide) rfl (by decide) rfl)).trans
      (q1 (jumpR (T := 0x11cc) at_9c (by img) (by decide) (by decide))))) ?_
    unfold view21 fixL; wk) (le_refl _)) (by funext m; simp [Wlen])

theorem part6 (r : Nat) (t1 : Bytes → Addr) (hk : P.kind = 6) :
    RunB base a P 0x1126 (fun _ => Wpro a P) (view21 a P r t1) 0x11cc (Wlen a P r)
      (fun m => regsOf ((29, (ofN (u64At m (r + 8)) + 0x7) >>> (3 : BitVec 6).toNat) ::
        (5, ofN (u64At m r) + t1 m) :: fixL a)) 12 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have L := pub_lt g
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 56) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 48) (by decide) (by decide) rfl
    refine RQ.weaken ((((((((q1 (liR at_86 (by img) (by decide) rfl (by decide))).trans
      (q1 (brF at_88 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp)))).trans
      (q1 (liR at_8c (by img) (by decide) rfl (by decide)))).trans
      (q1 (liR at_8e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x113e) at_90 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp) (by decide)))).trans
      (q1 (liR at_9e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_a0 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp)))).trans
      ((q2 (store at_a4 (by img) (by decide) rfl rfl l1 c1) q1').trans
      ((q2 (store at_a6 (by img) (by decide) rfl rfl l2 c2) q2').trans
      ((q1 (addiR at_aa (by img) (by decide) rfl (by decide) rfl)).trans
      ((q1 (srliR at_ae (by img) (by decide) rfl (by decide) rfl)).trans
      (q1 (jumpR (T := 0x11cc) at_b2 (by img) (by decide) (by decide)))))))) ?_
    unfold view21 fixL; wk) (le_refl _)) (by funext m; simp [Wlen])

/-- The view at label 23: `a4` the count, `t0` the start. -/
def view23 (a : Args) (cnt : Bytes → Nat) (st : Bytes → Addr) (m : Bytes) : Regs :=
  regsOf ((14, ofN (cnt m)) :: (5, st m) :: fixL a)

theorem part8 (r : Nat) (t1 : Bytes → Addr) (hk : P.kind = 8) :
    RunB base a P 0x1126 (fun _ => Wpro a P) (view21 a P r t1) 0x1160 (Wlen a P r)
      (view23 a (fun m => u64At m (r + 8)) (fun m => ofN (u64At m r) + t1 m)) 11 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have L := pub_lt g
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 56) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 48) (by decide) (by decide) rfl
    refine RQ.weaken ((((((((q1 (liR at_86 (by img) (by decide) rfl (by decide))).trans
      (q1 (brF at_88 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1, hk]; simp)))).trans
      (q1 (liR at_8c (by img) (by decide) rfl (by decide)))).trans
      (q1 (liR at_8e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x113e) at_90 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp) (by decide)))).trans
      (q1 (liR at_9e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x1154) at_a0 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp) (by decide)))).trans
      ((q1 (liR at_b4 (by img) (by decide) rfl (by decide))).trans
      ((q1 (brF at_b6 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1, hk]; simp))).trans
      ((q2 (store at_ba (by img) (by decide) rfl rfl l1 c1) q1').trans
      (q2 (store at_bc (by img) (by decide) rfl rfl l2 c2) q2'))))) ?_
    unfold view21 view23 fixL; wk) (le_refl _)) (by funext m; simp [Wlen])

theorem partO (r : Nat) (t1 : Bytes → Addr) (h9 : P.kind ≠ 9) (h4 : P.kind ≠ 4) (h6 : P.kind ≠ 6)
    (h8 : P.kind ≠ 8) :
    RunB base a P 0x1126 (fun _ => Wpro a P) (view21 a P r t1) 0x1160 (fun _ => Wpro a P)
      (view23 a (fun m => u64At m (r + 8)) (fun m => ofN (u64At m r) + t1 m)) 9 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    refine RQ.weaken ((((((((q1 (liR at_86 (by img) (by decide) rfl (by decide))).trans
      (q1 (brF at_88 (by img) (by decide) rfl rfl
        (by rw [tk_eq' L.2.2.1]; simpa using h9)))).trans
      (q1 (liR at_8c (by img) (by decide) rfl (by decide)))).trans
      (q1 (liR at_8e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x113e) at_90 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1]; simpa using h4) (by decide)))).trans
      (q1 (liR at_9e (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x1154) at_a0 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1]; simpa using h6) (by decide)))).trans
      ((q1 (liR at_b4 (by img) (by decide) rfl (by decide))).trans
      (q1 (brT (T := 0x1160) at_b6 (by img) (by decide) rfl rfl
        (by rw [tk_ne' L.2.2.1]; simpa using h8) (by decide))))) ?_
    unfold view21 view23 fixL; wk) (le_refl _)

/-- Label 23: the element node. -/
theorem node23 (W : Bytes → List (Addr × Addr)) (hW : ∀ m, InLevel a.level (W m)) (cnt : Bytes → Nat)
    (st : Bytes → Addr) :
    RunB base a P 0x1160 W (view23 a cnt st) 0x1172 W (view30 a P cnt st) 5 := by
  exact RunB.ofQ (fun e m g => by
    have L := pub_lt g
    have V := pubv g
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g g.safe.node16 (hW m) (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g g.safe.ctx0 (hW m) (add0 _)
    refine RQ.weaken ((((q2 (load at_c0 (by img) (by decide) rfl (by decide) rfl l2 c2
        (v2.trans (by rw [V.2.2.2.2.2.1]))) q2').trans
      (q2 (load at_c4 (by img) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (by rw [V.2.2.2.2.2.2]))) q3')).trans
      (q1 (liR at_c8 (by img) (by decide) rfl (by decide)))).trans
      ((q1 (mulR at_cc (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (q1 (addR at_d0 (by img) (by decide) rfl (by decide) rfl rfl)))) ?_
    unfold view30 view23 fixL
    apply regsOf_weaken
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros <;> first | decide | rfl |
      (simp (config := { decide := true }) only [Function.update_apply, ite_true, ite_false]
       rw [ea_eq L.2.2.2.2.2.1])) (le_refl _)

end

end Ssz.RISCV64.ssz_value_level
