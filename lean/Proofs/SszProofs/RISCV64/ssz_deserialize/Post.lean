import SszProofs.RISCV64.ssz_deserialize.Fin

/-! The code after each call as `RF` blocks from the CPU after the call to LEAVE (0x203c). -/

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64 (localAt Op)
open Ssz.RISCV64.VL
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The registers after the call. -/
def viewA (a : Args) (P : Pub) (c : Nat) : Regs :=
  regsOf [(10, ofN c), (0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (20, ofN a.value), (22, 0)]

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k)) {a : Args} {P : Pub}
include hf

/-- A refusal of the callee (either call site): to LEAVE with `a0 = c`. -/
theorem postErr {J : Nat} {imm : Addr} (listed : localAt J = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 2 ≤ imageSpan) (hJ2 : J % 2 = 0) (ht : ofN J + imm = ofN 0x1f60) {c : Nat} (hc : c ≠ 0) (hc64 : c < 2 ^ 64) :
    ∃ A, RF base u Qf J [] (viewA a P c) 0x203c [] (viewA a P c) A 2 := by
  obtain ⟨A2, h2⟩ := t89err hf (W := []) (R := viewA a P c) rfl rfl hc hc64
  exact ⟨_, (f1 hf (brT listed hJ hJ2 rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkN hc64 (by decide)]; simp [hc]) ht)).trans h2⟩

end

/-- The registers at the size check: `a0 = 0`, `s7 = v`. -/
def viewG (a : Args) (P : Pub) (v : Addr) : Regs :=
  regsOf [(10, 0), (0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (20, ofN a.value), (22, 0), (23, v)]

/-- What LEAVE needs: the status and `sp`. -/
def viewF (P : Pub) (c : Nat) : Regs := regsOf [(10, ofN c), (2, spc P)]

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k)) {a : Args} {P : Pub}
  {pos en : Nat}
  (alP : (spc P + 0x20).toNat % 8 = 0) (crP : u.mem.canRead (spc P + 0x20) 8 = true)
  (rvP : u.mem.read64 (spc P + 0x20) = ofN pos) (qP : Qf (.read (spc P + 0x20) .double))
  (alE : (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0) (crE : u.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true)
  (rvE : u.mem.read64 (ofN (a.scratch + 96) + 0x18) = ofN en) (qE : Qf (.read (ofN (a.scratch + 96) + 0x18) .double))
  (hp : pos < 2 ^ 64) (he : en < 2 ^ 64)
include hf alP crP rvP qP alE crE rvE qE hp he

/-- From label 87 with `s7 = v`: refusal 6 when `pos ≠ end`. -/
theorem post87errExact {R : Regs} (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) (hne : pos ≠ en) :
    RF base u Qf 0x1f52 [] R 0x203c [] (viewF P 6) (measureTrailingTrace base (spc P) (ofN (a.scratch + 96)) ++ [.fetch (base + ofN 0x1f60) 2]) 5 := by
  obtain ⟨T1, -⟩ := t87Exact (R := R) hf (hR 2 _ rfl) (hR 9 _ rfl) (hR 0 _ rfl) alP crP rvP qP alE crE rvE qE hp he
  have h1 := T1 hne
  have h2 := t89errExact (base := base) (u := u) (Qf := Qf) hf (W := [])
    (R := Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6))
    (c := 6) rfl (by rw [Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hR 0 _ rfl) (by decide) (by decide)
  exact (h1.trans h2).weaken (by
    unfold viewF; apply regsOf_weaken
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩⟩
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hR 2 _ rfl)

theorem post87err {R : Regs} (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) (hne : pos ≠ en) :
    ∃ A n, n ≤ 5 ∧ RF base u Qf 0x1f52 [] R 0x203c [] (viewF P 6) A n :=
  ⟨_, _, le_refl _, post87errExact hf alP crP rvP qP alE crE rvE qE hp he hR hne⟩

/-- From label 87 with `s7 = v`: the trailing-bytes test passes (`pos = end`): label 88 and 89, to the
size check. -/
theorem post87okExact {R : Regs} (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) {v : Addr} (h23 : R 23 = some v)
    (heq : pos = en) :
    RF base u Qf 0x1f52 [] R 0x1f62 [] (viewG a P v) (measureTrailingTrace base (spc P) (ofN (a.scratch + 96)) ++ [.fetch (base + ofN 0x1f5e) 2, .fetch (base + ofN 0x1f60) 2]) 6 := by
  obtain ⟨-, T2⟩ := t87Exact (R := R) hf (hR 2 _ rfl) (hR 9 _ rfl) (hR 0 _ rfl) alP crP rvP qP alE crE rvE qE hp he
  have h1 := T2 heq
  have u3 : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 10 → (Function.update (Function.update (Function.update R 5 (some (ofN pos)))
      6 (some (ofN en))) 10 (some 0x6)) x = R x := by
    intro x h5 h6 h10
    rw [Function.update_of_ne h10, Function.update_of_ne h6, Function.update_of_ne h5]
  have h2 := t88Exact (base := base) (u := u) hf (W := []) (R := Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6))
    (by rw [u3 0 (by decide) (by decide) (by decide)]; exact hR 0 _ rfl)
  have u4 : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 10 → (Function.update (Function.update (Function.update
      (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) 10 (some 0)) x = R x := by
    intro x h5 h6 h10
    rw [Function.update_of_ne h10, Function.update_of_ne h10, Function.update_of_ne h6, Function.update_of_ne h5]
  exact (h1.trans h2).weaken (by
    unfold viewG; apply regsOf_weaken
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
      ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
    · exact (u4 (0 : Reg) (by decide) (by decide) (by decide)).trans (hR 0 _ rfl)
    · exact (u4 (2 : Reg) (by decide) (by decide) (by decide)).trans (hR 2 _ rfl)
    · exact (u4 (9 : Reg) (by decide) (by decide) (by decide)).trans (hR 9 _ rfl)
    · exact (u4 (18 : Reg) (by decide) (by decide) (by decide)).trans (hR 18 _ rfl)
    · exact (u4 (20 : Reg) (by decide) (by decide) (by decide)).trans (hR 20 _ rfl)
    · exact (u4 (22 : Reg) (by decide) (by decide) (by decide)).trans (hR 22 _ rfl)
    · exact (u4 (23 : Reg) (by decide) (by decide) (by decide)).trans h23)

theorem post87ok {R : Regs} (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) {v : Addr} (h23 : R 23 = some v)
    (heq : pos = en) :
    ∃ A n, n ≤ 6 ∧ RF base u Qf 0x1f52 [] R 0x1f62 [] (viewG a P v) A n :=
  ⟨_, _, le_refl _, post87okExact hf alP crP rvP qP alE crE rvE qE hp he hR h23 heq⟩

end

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k)) {a : Args} {P : Pub}
include hf

def fixedMeasureTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1f22) 2, .fetch (base + ofN 0x1f24) 4,
    .read (ofN (ndP a P) + 0x20) .double, .fetch (base + ofN 0x1f28) 2]

def variableMeasureTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  let first := [.fetch (base + ofN 0x1f3a) 2, .fetch (base + ofN 0x1f3c) 2, .read (spc P + 0x28) .double,
    .fetch (base + ofN 0x1f3e) 4, .fetch (base + ofN 0x1f42) 4, .read (ofN (ndP a P) + 0x0) .double,
    .fetch (base + ofN 0x1f46) 2, .fetch (base + ofN 0x1f48) 4]
  if P.nKind = 4 then first
  else first ++ [.fetch (base + ofN 0x1f4c) 2, .fetch (base + ofN 0x1f4e) 4]

/-- The fixed-size root accepted by the callee: `s7 = mem_size`, then label 87. -/
theorem fix0Exact (alM : (ofN (ndP a P) + 0x20).toNat % 8 = 0) (crM : u.mem.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (rvM : u.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem) (qM : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    RF base u Qf 0x1f22 [] (viewA a P 0) 0x1f52 [] (Function.update (viewA a P 0) 23 (some (ofN P.nMem))) (fixedMeasureTrace base a P) 3 :=
  ((f1 (base := base) hf (brF (Tr := Tr2) (W := []) at_e2 (by imgS) (by decide) rfl rfl (by decide))).trans
    (f2 hf (load at_e4 (by imgS) (by decide) rfl (by decide) rfl alM crM rvM) qM)).trans
    (f1 hf (jumpR at_e8 (by imgS) (by decide) (T := 0x1f52) (by decide)))

theorem fix0 (alM : (ofN (ndP a P) + 0x20).toNat % 8 = 0) (crM : u.mem.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (rvM : u.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem) (qM : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    ∃ A, RF base u Qf 0x1f22 [] (viewA a P 0) 0x1f52 [] (Function.update (viewA a P 0) 23 (some (ofN P.nMem))) A 3 :=
  ⟨_, fix0Exact (base := base) (u := u) hf alM crM rvM qM⟩

/-- The variable-size root accepted by the callee: `s7 = cursor.next − 0` and the kind. -/
theorem var0Exact {nx : Nat} (alN : (spc P + 0x28).toNat % 8 = 0) (crN : u.mem.canRead (spc P + 0x28) 8 = true)
    (rvN : u.mem.read64 (spc P + 0x28) = ofN nx) (qN : Qf (.read (spc P + 0x28) .double))
    (alK : (ofN (ndP a P) + 0x0).toNat % 8 = 0) (crK : u.mem.canRead (ofN (ndP a P) + 0x0) 8 = true)
    (rvK : u.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind) (qK : Qf (.read (ofN (ndP a P) + 0x0) .double))
    (hk : P.nKind < 2 ^ 64) :
    let R := Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23 (some (ofN nx)))
      23 (some (ofN nx))) 28 (some (ofN P.nKind))) 30 (some 0x4)
    (P.nKind = 4 → RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f5e [] R (variableMeasureTrace base a P) 6) ∧
    (P.nKind = 6 → RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f5e [] (Function.update R 30 (some 0x6)) (variableMeasureTrace base a P) 8) ∧
    (P.nKind ≠ 4 → P.nKind ≠ 6 → RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f52 [] (Function.update R 30 (some 0x6)) (variableMeasureTrace base a P) 8) := by
  intro R
  have B0 := f1 (base := base) (u := u) (Qf := Qf) hf (brF (Tr := Tr2) (W := []) (R := viewA a P 0) at_fa (by imgS) (by decide) rfl rfl (by decide))
  have B := (((B0.trans
    (f2 hf (load at_fc (by imgS) (by decide) rfl (by decide) rfl alN crN rvN) qN)).trans
    (f1 hf (subR at_fe (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN nx) (BitVec.sub_zero _)))).trans
    (f2 hf (load at_102 (by imgS) (by decide) rfl (by decide) rfl alK crK rvK) qK)).trans
    (f1 hf (liR at_106 (by imgS) (by decide) rfl (by decide)))
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    simp only [variableMeasureTrace, ite_eq_left h4]
    exact B.trans (f1 hf (brT at_108 (by imgS) (by decide) rfl rfl
      (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h4]) (T := 0x1f5e) (by decide)))
  · intro h6
    simp only [variableMeasureTrace, ite_eq_right (by omega : P.nKind ≠ 4)]
    exact ((B.trans (f1 hf (brF at_108 (by imgS) (by decide) rfl rfl
      (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h6])))).trans
      (f1 hf (liR at_10c (by imgS) (by decide) rfl (by decide)))).trans
      (f1 hf (brT at_10e (by imgS) (by decide) rfl rfl
      (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h6]) (T := 0x1f5e) (by decide)))
  · intro h4 h6
    simp only [variableMeasureTrace, ite_eq_right h4]
    exact ((B.trans (f1 hf (brF at_108 (by imgS) (by decide) rfl rfl
      (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h4])))).trans
      (f1 hf (liR at_10c (by imgS) (by decide) rfl (by decide)))).trans
      (f1 hf (brF at_10e (by imgS) (by decide) rfl rfl
      (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h6])))

theorem var0 {nx : Nat} (alN : (spc P + 0x28).toNat % 8 = 0) (crN : u.mem.canRead (spc P + 0x28) 8 = true)
    (rvN : u.mem.read64 (spc P + 0x28) = ofN nx) (qN : Qf (.read (spc P + 0x28) .double))
    (alK : (ofN (ndP a P) + 0x0).toNat % 8 = 0) (crK : u.mem.canRead (ofN (ndP a P) + 0x0) 8 = true)
    (rvK : u.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind) (qK : Qf (.read (ofN (ndP a P) + 0x0) .double))
    (hk : P.nKind < 2 ^ 64) :
    let R := Function.update (Function.update (Function.update (Function.update (viewA a P 0) 23 (some (ofN nx)))
      23 (some (ofN nx))) 28 (some (ofN P.nKind))) 30 (some 0x4)
    (P.nKind = 4 → ∃ A, RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f5e [] R A 6) ∧
    (P.nKind = 6 → ∃ A, RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f5e [] (Function.update R 30 (some 0x6)) A 8) ∧
    (P.nKind ≠ 4 → P.nKind ≠ 6 → ∃ A, RF base u Qf 0x1f3a [] (viewA a P 0) 0x1f52 [] (Function.update R 30 (some 0x6)) A 8) := by
  obtain ⟨b4, b6, other⟩ := var0Exact (base := base) (u := u) hf alN crN rvN qN alK crK rvK qK hk
  exact ⟨fun h => ⟨_, b4 h⟩, fun h => ⟨_, b6 h⟩, fun h4 h6 => ⟨_, other h4 h6⟩⟩

end

end Ssz.RISCV64.ssz_deserialize
