import SszProofs.RISCV64.ssz_deserialize_size.PubDef

/-! The code after the call with accesses that do not depend on the run (for the public trace):
the blocks of `Post` and `Fin` stated as `∃ A, ∀ u, ...` (one list of accesses for every call
memory), with the footprint check dropped. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.RISCV64 (localAt Op)
open Ssz.RISCV64.VL
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A run after the call (no footprint check). -/
abbrev RT (base : Addr) (u : CPU) (N : Nat) (W : List (Addr × Addr)) (R : Regs) (N' : Nat)
    (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  RF base u (fun _ => True) N W R N' W' R' A n

theorem hfT : ∀ ad k, (fun _ : Access => True) (.fetch ad k) := fun _ _ => trivial

/-- Label 89 with a refusal. -/
theorem t89errU (base : Addr) : ∃ A, ∀ (u : CPU) (W : List (Addr × Addr)) (R : Regs) (c : Nat),
    R 10 = some (ofN c) → R 0 = some 0 → c ≠ 0 → c < 2 ^ 64 → RT base u 0x1e10 W R 0x1e1c W R A 1 :=
  ⟨_, fun u W R c h10 h0 hc hc64 => f1 hfT (brT at_120 (by imgS) (by decide) h10 h0
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkN hc64 (by decide)]; simp [hc]) (T := 0x1e1c) (by decide))⟩

/-- Label 88 and the size store. -/
theorem t88U (base : Addr) (sz : Addr) : ∃ A, ∀ (u : CPU) (W : List (Addr × Addr)) (R : Regs) (v : Addr),
    R 20 = some sz → R 23 = some v → R 0 = some 0 → (sz + 0x0).toNat % 8 = 0 →
    u.mem.canWrite (sz + 0x0) 8 = true →
    RT base u 0x1e0e W R 0x1e1c (W ++ [(sz + 0x0, v)])
      (Function.update (Function.update R 10 (some 0)) 10 (some 0)) A 5 :=
  ⟨_, fun u W R v h20 h23 h0 al cw => ((((f1 hfT (liR (Tr := Tr2) at_11e (by imgS) (by decide) rfl (by decide))).trans
    (f1 hfT (brF at_120 (by imgS) (by decide) (vx := 0) (by simp)
      (by rw [Function.update_of_ne (by decide)]; exact h0) (by decide)))).trans
    (f2 hfT (store at_122 (by imgS) (by decide) (by rw [Function.update_of_ne (by decide)]; exact h20)
      (by rw [Function.update_of_ne (by decide)]; exact h23) al cw) trivial)).trans
    (f1 hfT (liR at_126 (by imgS) (by decide) rfl (by decide)))).trans
    (f1 hfT (jumpR at_128 (by imgS) (by decide) (T := 0x1e1c) (by decide)))⟩

/-- Label 87. -/
theorem t87U (base : Addr) (sp ctx : Addr) : ∃ A1 A2, ∀ (u : CPU) (R : Regs) (pos en : Nat),
    R 2 = some sp → R 9 = some ctx → R 0 = some 0 →
    (sp + 0x20).toNat % 8 = 0 → u.mem.canRead (sp + 0x20) 8 = true → u.mem.read64 (sp + 0x20) = ofN pos →
    (ctx + 0x18).toNat % 8 = 0 → u.mem.canRead (ctx + 0x18) 8 = true → u.mem.read64 (ctx + 0x18) = ofN en →
    pos < 2 ^ 64 → en < 2 ^ 64 →
    (pos ≠ en → RT base u 0x1e02 [] R 0x1e10 []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) A1 4) ∧
    (pos = en → RT base u 0x1e02 [] R 0x1e0e []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) A2 4) :=
  ⟨_, _, fun u R pos en h2 h9 h0 alP crP rvP alE crE rvE hp he => by
    have B := ((f2 (base := base) hfT (load (Tr := Tr2) (W := []) at_112 (by imgS) (by decide) rfl (by decide) h2 alP crP
        rvP) trivial).trans
      (f2 hfT (load at_114 (by imgS) (by decide) rfl (by decide)
        (by rw [Function.update_of_ne (by decide)]; exact h9) alE crE rvE) trivial)).trans
      (f1 (Qf := fun _ => True) hfT (liR at_118 (by imgS) (by decide) rfl (by decide)))
    exact ⟨fun hne => B.trans (f1 hfT (brT at_11a (by imgS) (by decide) rfl rfl
        (by rw [tkN hp he]; simp [hne]) (T := 0x1e10) (by decide))),
      fun heq => B.trans (f1 hfT (brF at_11a (by imgS) (by decide) rfl rfl (by rw [tkN hp he]; simp [heq])))⟩⟩


/-- A refusal of the callee (either call site): to LEAVE with `a0 = c`. -/
theorem postErrU (base : Addr) {J : Nat} {imm : Addr}
    (listed : localAt J = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 2 ≤ imageSpan) (hJ2 : J % 2 = 0) (ht : ofN J + imm = ofN 0x1e10) (a : Args) (P : Pub) :
    ∃ A, ∀ (u : CPU) (c : Nat), c ≠ 0 → c < 2 ^ 64 →
      RT base u J [] (viewA a P c) 0x1e1c [] (viewA a P c) A 2 := by
  obtain ⟨A2, h2⟩ := t89errU base
  exact ⟨_, fun u c hc hc64 => (f1 hfT (brT listed hJ hJ2 rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkN hc64 (by decide)]; simp [hc]) ht)).trans
    (h2 u [] (viewA a P c) c rfl rfl hc hc64)⟩

/-- From label 87: refusal 6 when `pos ≠ end`. -/
theorem post87errU (base : Addr) (a : Args) (P : Pub) : ∃ A, ∀ (u : CPU) (R : Regs) (pos en : Nat),
    (∀ x w, viewA a P 0 x = some w → R x = some w) →
    (spc P + 0x20).toNat % 8 = 0 → u.mem.canRead (spc P + 0x20) 8 = true → u.mem.read64 (spc P + 0x20) = ofN pos →
    (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0 → u.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true →
    u.mem.read64 (ofN (a.scratch + 96) + 0x18) = ofN en → pos < 2 ^ 64 → en < 2 ^ 64 → pos ≠ en →
    RT base u 0x1e02 [] R 0x1e1c [] (viewF P 6) A 5 := by
  obtain ⟨A1, A2', H⟩ := t87U base (spc P) (ofN (a.scratch + 96))
  obtain ⟨A3, H3⟩ := t89errU base
  exact ⟨A1 ++ A3, fun u R pos en hR alP crP rvP alE crE rvE hp he hne => by
    obtain ⟨T1, -⟩ := H u R pos en (hR 2 _ rfl) (hR 9 _ rfl) (hR 0 _ rfl) alP crP rvP alE crE rvE hp he
    have h1 := T1 hne
    have h2 := H3 u []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6))
      6 rfl (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hR 0 _ rfl) (by decide) (by decide)
    exact (h1.trans h2).weaken (by
      unfold viewF; apply regsOf_weaken
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩⟩
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact hR 2 _ rfl)⟩

/-- From label 87: the size store when `pos = end`. -/
theorem post87okU (base : Addr) (a : Args) (P : Pub) : ∃ A, ∀ (u : CPU) (R : Regs) (pos en : Nat) (v : Addr),
    (∀ x w, viewA a P 0 x = some w → R x = some w) → R 23 = some v →
    (spc P + 0x20).toNat % 8 = 0 → u.mem.canRead (spc P + 0x20) 8 = true → u.mem.read64 (spc P + 0x20) = ofN pos →
    (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0 → u.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true →
    u.mem.read64 (ofN (a.scratch + 96) + 0x18) = ofN en → pos < 2 ^ 64 → en < 2 ^ 64 → pos = en →
    (ofN a.size + 0x0).toNat % 8 = 0 → u.mem.canWrite (ofN a.size + 0x0) 8 = true →
    RT base u 0x1e02 [] R 0x1e1c [(ofN a.size + 0x0, v)] (viewF P 0) A 9 := by
  obtain ⟨A1', A2, H⟩ := t87U base (spc P) (ofN (a.scratch + 96))
  obtain ⟨A3, H3⟩ := t88U base (ofN a.size)
  exact ⟨A2 ++ A3, fun u R pos en v hR h23 alP crP rvP alE crE rvE hp he heq alS cwS => by
    obtain ⟨-, T2⟩ := H u R pos en (hR 2 _ rfl) (hR 9 _ rfl) (hR 0 _ rfl) alP crP rvP alE crE rvE hp he
    have h1 := T2 heq
    have u3 : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 10 → (Function.update (Function.update (Function.update R 5 (some (ofN pos)))
        6 (some (ofN en))) 10 (some 0x6)) x = R x := by
      intro x h5 h6 h10
      rw [Function.update_of_ne h10, Function.update_of_ne h6, Function.update_of_ne h5]
    have h2 := H3 u []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) v
      (by rw [u3 20 (by decide) (by decide) (by decide)]; exact hR 20 _ rfl)
      (by rw [u3 23 (by decide) (by decide) (by decide)]; exact h23)
      (by rw [u3 0 (by decide) (by decide) (by decide)]; exact hR 0 _ rfl) alS cwS
    exact (h1.trans h2).weaken (by
      unfold viewF; apply regsOf_weaken
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp⟩, ⟨by decide, ?_⟩⟩
      exact (u3 _ (by decide) (by decide) (by decide)).trans (hR 2 _ rfl))⟩

/-- The fixed-size root accepted by the callee: `s7 = mem_size`, then label 87. -/
theorem fix0U (base : Addr) (a : Args) (P : Pub) : ∃ A, ∀ (u : CPU),
    (ofN (ndP a P) + 0x20).toNat % 8 = 0 → u.mem.canRead (ofN (ndP a P) + 0x20) 8 = true →
    u.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem →
    RT base u 0x1dd2 [] (viewA a P 0) 0x1e02 [] (Function.update (viewA a P 0) 23 (some (ofN P.nMem))) A 3 :=
  ⟨_, fun u alM crM rvM =>
    ((f1 (base := base) hfT (brF (Tr := Tr2) (W := []) at_e2 (by imgS) (by decide) rfl rfl (by decide))).trans
      (f2 hfT (load at_e4 (by imgS) (by decide) rfl (by decide) rfl alM crM rvM) trivial)).trans
      (f1 hfT (jumpR at_e8 (by imgS) (by decide) (T := 0x1e02) (by decide)))⟩

/-- The variable-size root accepted by the callee: `s7 = cursor.next − 0` and the kind. -/
theorem var0U (base : Addr) (a : Args) (P : Pub) : ∃ A4 A6 Ao : List Access, ∀ (u : CPU) (nx : Nat),
    (spc P + 0x28).toNat % 8 = 0 → u.mem.canRead (spc P + 0x28) 8 = true → u.mem.read64 (spc P + 0x28) = ofN nx →
    (ofN (ndP a P) + 0x0).toNat % 8 = 0 → u.mem.canRead (ofN (ndP a P) + 0x0) 8 = true →
    u.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind → P.nKind < 2 ^ 64 →
    let R := Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23 (some (ofN nx)))
      23 (some (ofN nx))) 28 (some (ofN P.nKind))) 30 (some 0x4)
    (P.nKind = 4 → RT base u 0x1dea [] (viewA a P 0) 0x1e0e [] R A4 6) ∧
    (P.nKind = 6 → RT base u 0x1dea [] (viewA a P 0) 0x1e0e [] (Function.update R 30 (some 0x6)) A6 8) ∧
    (P.nKind ≠ 4 → P.nKind ≠ 6 → RT base u 0x1dea [] (viewA a P 0) 0x1e02 [] (Function.update R 30 (some 0x6)) Ao 8) :=
  ⟨_, _, _, fun u nx alN crN rvN alK crK rvK hk => by
    intro R
    have B0 := f1 (base := base) (u := u) (Qf := fun _ => True) hfT (brF (Tr := Tr2) (W := []) (R := viewA a P 0) at_fa
      (by imgS) (by decide) rfl rfl (by decide))
    have B := (((B0.trans
      (f2 hfT (load at_fc (by imgS) (by decide) rfl (by decide) rfl alN crN rvN) trivial)).trans
      (f1 hfT (subR at_fe (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN nx) (BitVec.sub_zero _)))).trans
      (f2 hfT (load at_102 (by imgS) (by decide) rfl (by decide) rfl alK crK rvK) trivial)).trans
      (f1 hfT (liR at_106 (by imgS) (by decide) rfl (by decide)))
    exact ⟨fun h4 => B.trans (f1 hfT (brT at_108 (by imgS) (by decide) rfl rfl
        (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h4]) (T := 0x1e0e) (by decide))),
      fun h6 => ((B.trans (f1 hfT (brF at_108 (by imgS) (by decide) rfl rfl
        (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h6])))).trans
        (f1 hfT (liR at_10c (by imgS) (by decide) rfl (by decide)))).trans
        (f1 hfT (brT at_10e (by imgS) (by decide) rfl rfl
        (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h6]) (T := 0x1e0e) (by decide))),
      fun h4 h6 => ((B.trans (f1 hfT (brF at_108 (by imgS) (by decide) rfl rfl
        (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h4])))).trans
        (f1 hfT (liR at_10c (by imgS) (by decide) rfl (by decide)))).trans
        (f1 hfT (brF at_10e (by imgS) (by decide) rfl rfl
        (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h6])))⟩⟩

end Ssz.RISCV64.ssz_deserialize_size
