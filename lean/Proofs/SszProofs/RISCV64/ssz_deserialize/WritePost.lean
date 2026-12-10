import SszProofs.RISCV64.ssz_deserialize.Post

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The second decoder returns with the actual slot value base in s6. -/
abbrev writeReturnView (a : Args) (P : Pub) : Regs :=
  Function.update (viewA a P 0) 22 (some (ofN a.value))

def writeNoTrailingTrace (base : Addr) : List Access :=
  [.fetch (base + ofN 0x2036) 2, .fetch (base + ofN 0x2038) 2]

def writeTrailingTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x202a) 2, .read (spc P + 0x20) .double,
    .fetch (base + ofN 0x202c) 4, .read (ofN (a.scratch + 96) + 0x18) .double,
    .fetch (base + ofN 0x2030) 2, .fetch (base + ofN 0x2032) 4] ++ writeNoTrailingTrace base

def fixedWriteReturnTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1ffa) 2, .fetch (base + ofN 0x1ffc) 4,
    .read (ofN (ndP a P) + 0x20) .double, .fetch (base + ofN 0x2000) 2]

def variableWriteReturnTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  let first := [.fetch (base + ofN 0x2012) 2, .fetch (base + ofN 0x2014) 2, .read (spc P + 0x28) .double,
    .fetch (base + ofN 0x2016) 4, .fetch (base + ofN 0x201a) 4, .read (ofN (ndP a P) + 0x0) .double,
    .fetch (base + ofN 0x201e) 2, .fetch (base + ofN 0x2020) 4]
  if P.nKind = 4 then first
  else first ++ [.fetch (base + ofN 0x2024) 2, .fetch (base + ofN 0x2026) 4]

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k)) {a : Args} {P : Pub}
include hf

/-- The reached trailing-byte check succeeds and both size paths keep the callee's memory. -/
theorem writeTrailingExact {R : Regs} (h0 : R 0 = some 0) (hsp : R 2 = some (spc P))
    (hctx : R 9 = some (ofN (a.scratch + 96))) (endValue : Addr)
    (ap : (spc P + 0x20).toNat % 8 = 0) (cp : u.mem.canRead (spc P + 0x20) 8 = true)
    (vp : u.mem.read64 (spc P + 0x20) = endValue) (qp : Qf (.read (spc P + 0x20) .double))
    (ae : (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0)
    (ce : u.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true)
    (ve : u.mem.read64 (ofN (a.scratch + 96) + 0x18) = endValue)
    (qe : Qf (.read (ofN (a.scratch + 96) + 0x18) .double)) :
    RF base u Qf 0x202a [] R 0x203c [] (viewF P 0) (writeTrailingTrace base a P) 6 := by
  have r1 := f2 (base := base) (u := u) hf
    (load (Tr := Tr2) (W := []) (R := R) at_1ea (by imgS) (by decide) rfl (by decide) hsp ap cp vp) qp
  let T1 := Function.update R 5 (some endValue)
  have r2 := f2 (base := base) (u := u) hf
    (load (Tr := Tr2) (W := []) (R := T1) at_1ec (by imgS) (by decide) rfl (by decide)
      (show T1 9 = _ from (Function.update_of_ne (by decide : (9 : Reg) ≠ 5) _ R).trans hctx) ae ce ve) qe
  let T2 := Function.update T1 6 (some endValue)
  have r3 := f1 (base := base) (u := u) hf
    (liR (Tr := Tr2) (W := []) (R := T2) at_1f0 (by imgS) (by decide) rfl (by decide))
  let T3 := Function.update T2 10 (some 0x6)
  have r4 := f1 (base := base) (u := u) hf
    (brF (Tr := Tr2) (W := []) (R := T3) at_1f2 (by imgS) (by decide)
      (show T3 5 = some endValue from rfl) (show T3 6 = some endValue from rfl) (by simp [Branch.taken]))
  have r5 := f1 (base := base) (u := u) hf
    (liR (Tr := Tr2) (W := []) (R := T3) at_1f6 (by imgS) (by decide) rfl (by decide))
  let T4 := Function.update T3 10 (some 0)
  have r6 := f1 (base := base) (u := u) hf
    (jumpR (Tr := Tr2) (W := []) (R := T4) at_1f8 (by imgS) (by decide) (T := 0x203c) (by decide))
  refine (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).weaken ?_
  unfold viewF
  apply Ssz.RISCV64.ssz_child_level.regsOf_weaken
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩⟩
  calc
    T4 2 = R 2 := by
      unfold T4 T3 T2 T1
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    _ = _ := hsp

theorem writeTrailing {R : Regs} (h0 : R 0 = some 0) (hsp : R 2 = some (spc P))
    (hctx : R 9 = some (ofN (a.scratch + 96))) (endValue : Addr)
    (ap : (spc P + 0x20).toNat % 8 = 0) (cp : u.mem.canRead (spc P + 0x20) 8 = true)
    (vp : u.mem.read64 (spc P + 0x20) = endValue) (qp : Qf (.read (spc P + 0x20) .double))
    (ae : (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0)
    (ce : u.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true)
    (ve : u.mem.read64 (ofN (a.scratch + 96) + 0x18) = endValue)
    (qe : Qf (.read (ofN (a.scratch + 96) + 0x18) .double)) :
    ∃ A, RF base u Qf 0x202a [] R 0x203c [] (viewF P 0) A 6 :=
  ⟨_, writeTrailingExact (base := base) (u := u) hf h0 hsp hctx endValue ap cp vp qp ae ce ve qe⟩

/-- The fixed write return reaches the trailing-byte test with the exact decoder status. -/
theorem fixedWriteReturnExact (al : (ofN (ndP a P) + 0x20).toNat % 8 = 0)
    (cr : u.mem.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (rd : u.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem)
    (q : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    RF base u Qf 0x1ffa [] (writeReturnView a P) 0x202a []
      (Function.update (writeReturnView a P) 23 (some (ofN P.nMem))) (fixedWriteReturnTrace base a P) 3 := by
  have r0 := f1 (base := base) (u := u) hf
    (brF (Tr := Tr2) (W := []) (R := writeReturnView a P) at_1ba (by imgS) (by decide) rfl rfl (by decide))
  have r1 := f2 (base := base) (u := u) hf
    (load (Tr := Tr2) (W := []) (R := writeReturnView a P) at_1bc (by imgS) (by decide)
      rfl (by decide) rfl al cr rd) q
  have r2 := f1 (base := base) (u := u) hf
    (jumpR (Tr := Tr2) (W := []) (R := Function.update (writeReturnView a P) 23 (some (ofN P.nMem)))
      at_1c0 (by imgS) (by decide) (T := 0x202a) (by decide))
  exact (r0.trans r1).trans r2

theorem fixedWriteReturn (al : (ofN (ndP a P) + 0x20).toNat % 8 = 0)
    (cr : u.mem.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (rd : u.mem.read64 (ofN (ndP a P) + 0x20) = ofN P.nMem)
    (q : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    ∃ A, RF base u Qf 0x1ffa [] (writeReturnView a P) 0x202a []
      (Function.update (writeReturnView a P) 23 (some (ofN P.nMem))) A 3 :=
  ⟨_, fixedWriteReturnExact (base := base) (u := u) hf al cr rd q⟩

/-- The variable write return reads the final cursor and dispatches ByteList/BitList or the
ordinary trailing-byte check, with no further write to the value. -/
theorem variableWriteReturnExact {nx : Addr}
    (an : (spc P + 0x28).toNat % 8 = 0) (cn : u.mem.canRead (spc P + 0x28) 8 = true)
    (vn : u.mem.read64 (spc P + 0x28) = nx) (qn : Qf (.read (spc P + 0x28) .double))
    (ak : (ofN (ndP a P) + 0x0).toNat % 8 = 0)
    (ck : u.mem.canRead (ofN (ndP a P) + 0x0) 8 = true)
    (vk : u.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind)
    (qk : Qf (.read (ofN (ndP a P) + 0x0) .double)) (hk : P.nKind < 2 ^ 64) :
    let R := Function.update (Function.update (Function.update (Function.update (writeReturnView a P)
      23 (some nx)) 23 (some (nx - ofN a.value))) 28 (some (ofN P.nKind))) 30 (some 4)
    (P.nKind = 4 → RF base u Qf 0x2012 [] (writeReturnView a P) 0x2036 [] R (variableWriteReturnTrace base a P) 6) ∧
    (P.nKind = 6 → RF base u Qf 0x2012 [] (writeReturnView a P) 0x2036 []
      (Function.update R 30 (some 6)) (variableWriteReturnTrace base a P) 8) ∧
    (P.nKind ≠ 4 → P.nKind ≠ 6 → RF base u Qf 0x2012 [] (writeReturnView a P) 0x202a []
      (Function.update R 30 (some 6)) (variableWriteReturnTrace base a P) 8) := by
  intro R
  have b0 := f1 (base := base) (u := u) hf
    (brF (Tr := Tr2) (W := []) (R := writeReturnView a P) at_1d2 (by imgS) (by decide) rfl rfl (by decide))
  let R1 := Function.update (writeReturnView a P) 23 (some nx)
  let R2 := Function.update R1 23 (some (nx - ofN a.value))
  let R3 := Function.update R2 28 (some (ofN P.nKind))
  have b1 := f2 (base := base) (u := u) hf
    (load (Tr := Tr2) (W := []) (R := writeReturnView a P) at_1d4
      (by imgS) (by decide) rfl (by decide) rfl an cn vn) qn
  have b2 := f1 (base := base) (u := u) hf
    (subR (Tr := Tr2) (W := []) (R := R1) at_1d6 (by imgS) (by decide) rfl (by decide) rfl rfl
      (val := nx - ofN a.value) rfl)
  have b3 := f2 (base := base) (u := u) hf
    (load (Tr := Tr2) (W := []) (R := R2) at_1da (by imgS) (by decide) rfl (by decide) rfl ak ck vk) qk
  have b4 := f1 (base := base) (u := u) hf
    (liR (Tr := Tr2) (W := []) (R := R3) at_1de (by imgS) (by decide) rfl (by decide))
  have start := (((b0.trans b1).trans b2).trans b3).trans b4
  have b4go (h : P.nKind = 4) := f1 (base := base) (u := u) hf
    (brT (Tr := Tr2) (W := []) (R := R) at_1e0 (by imgS) (by decide) rfl rfl
      (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h]) (T := 0x2036) (by decide))
  have b4skip (h : P.nKind ≠ 4) := f1 (base := base) (u := u) hf
    (brF (Tr := Tr2) (W := []) (R := R) at_1e0 (by imgS) (by decide) rfl rfl
      (by rw [show (0x4 : Addr) = ofN 4 from rfl, tkE hk (by decide)]; simp [h]))
  have set6 := f1 (base := base) (u := u) hf
    (liR (Tr := Tr2) (W := []) (R := R) at_1e4 (by imgS) (by decide) rfl (by decide))
  have b6go (h : P.nKind = 6) := f1 (base := base) (u := u) hf
    (brT (Tr := Tr2) (W := []) (R := Function.update R 30 (some 6)) at_1e6 (by imgS) (by decide) rfl rfl
      (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h]) (T := 0x2036) (by decide))
  have b6skip (h : P.nKind ≠ 6) := f1 (base := base) (u := u) hf
    (brF (Tr := Tr2) (W := []) (R := Function.update R 30 (some 6)) at_1e6 (by imgS) (by decide) rfl rfl
      (by rw [show (0x6 : Addr) = ofN 6 from rfl, tkE hk (by decide)]; simp [h]))
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    simp only [variableWriteReturnTrace, ite_eq_left h4]
    exact start.trans (b4go h4)
  · intro h6
    have h4 : P.nKind ≠ 4 := by omega
    simp only [variableWriteReturnTrace, ite_eq_right h4]
    exact ((start.trans (b4skip h4)).trans set6).trans (b6go h6)
  · intro h4 h6
    simp only [variableWriteReturnTrace, ite_eq_right h4]
    exact ((start.trans (b4skip h4)).trans set6).trans (b6skip h6)

theorem variableWriteReturn {nx : Addr}
    (an : (spc P + 0x28).toNat % 8 = 0) (cn : u.mem.canRead (spc P + 0x28) 8 = true)
    (vn : u.mem.read64 (spc P + 0x28) = nx) (qn : Qf (.read (spc P + 0x28) .double))
    (ak : (ofN (ndP a P) + 0x0).toNat % 8 = 0)
    (ck : u.mem.canRead (ofN (ndP a P) + 0x0) 8 = true)
    (vk : u.mem.read64 (ofN (ndP a P) + 0x0) = ofN P.nKind)
    (qk : Qf (.read (ofN (ndP a P) + 0x0) .double)) (hk : P.nKind < 2 ^ 64) :
    let R := Function.update (Function.update (Function.update (Function.update (writeReturnView a P)
      23 (some nx)) 23 (some (nx - ofN a.value))) 28 (some (ofN P.nKind))) 30 (some 4)
    (P.nKind = 4 → ∃ A, RF base u Qf 0x2012 [] (writeReturnView a P) 0x2036 [] R A 6) ∧
    (P.nKind = 6 → ∃ A, RF base u Qf 0x2012 [] (writeReturnView a P) 0x2036 []
      (Function.update R 30 (some 6)) A 8) ∧
    (P.nKind ≠ 4 → P.nKind ≠ 6 → ∃ A, RF base u Qf 0x2012 [] (writeReturnView a P) 0x202a []
      (Function.update R 30 (some 6)) A 8) := by
  obtain ⟨b4, b6, other⟩ := variableWriteReturnExact (base := base) (u := u) hf an cn vn qn ak ck vk qk hk
  exact ⟨fun h => ⟨_, b4 h⟩, fun h => ⟨_, b6 h⟩, fun h4 h6 => ⟨_, other h4 h6⟩⟩

/-- ByteList and BitList success enters the final status reset directly. -/
theorem writeNoTrailingExact {R : Regs} (hsp : R 2 = some (spc P)) :
    RF base u Qf 0x2036 [] R 0x203c [] (viewF P 0) (writeNoTrailingTrace base) 2 := by
  have r1 := f1 (base := base) (u := u) hf
    (liR (Tr := Tr2) (W := []) (R := R) at_1f6 (by imgS) (by decide) rfl (by decide))
  have r2 := f1 (base := base) (u := u) hf
    (jumpR (Tr := Tr2) (W := []) (R := Function.update R 10 (some 0)) at_1f8
      (by imgS) (by decide) (T := 0x203c) (by decide))
  refine (r1.trans r2).weaken ?_
  unfold viewF
  apply Ssz.RISCV64.ssz_child_level.regsOf_weaken
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩⟩
  exact (Function.update_of_ne (by decide : (2 : Reg) ≠ 10) _ R).trans hsp

theorem writeNoTrailing {R : Regs} (hsp : R 2 = some (spc P)) :
    ∃ A, RF base u Qf 0x2036 [] R 0x203c [] (viewF P 0) A 2 :=
  ⟨_, writeNoTrailingExact (base := base) (u := u) hf hsp⟩

end

end Ssz.RISCV64.ssz_deserialize
