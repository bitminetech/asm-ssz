import SszProofs.RISCV64.ssz_deserialize.Zero

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def valueView (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) : Regs :=
  Function.update (Function.update
    (Function.update (viewG a P (ofN size)) 19 (some (ofN a.serialized)))
    8 (some keep.1)) 27 (some keep.2)

def gateHeadTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1f62) 4, .read (ofN (ndP a P) + 0x18) .double, .fetch (base + ofN 0x1f66) 2]

def gateCapacityTrace (base : Addr) (a : Args) : List Access :=
  [.fetch (base + ofN 0x1f68) 4, .fetch (base + ofN 0x1f6c) 4, .read (ofN a.value + 0x0) .double]

private def gateLimitTrace (base : Addr) : List Access :=
  [.fetch (base + ofN 0x1f78) 4, .fetch (base + ofN 0x1f7c) 2]

def gateFixedTrace (base : Addr) : List Access :=
  [.fetch (base + ofN 0x1f68) 4] ++ gateLimitTrace base

def gateVariableTrace (base : Addr) : List Access :=
  [.fetch (base + ofN 0x1f70) 4, .fetch (base + ofN 0x1f74) 4] ++ gateLimitTrace base

section
variable {base : Addr} {anchor initial : Memory} {Qf : Access → Prop}
variable {keep : Addr × Addr} {a : Args} {P : Pub} {size : Nat}

abbrev GateMem (initial : Memory) := fun m : Memory => m = initial

abbrev GateRegs (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (Function.update (valueView keep a P size) 5 (some (ofN P.nSsz))) 7 (some (ofN a.value))

theorem gateHeadExact (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (ofN (ndP a P) + 0x18).toNat % 8 = 0)
    (hr : anchor.canRead (ofN (ndP a P) + 0x18) 8 = true)
    (hv : initial.read64 (ofN (ndP a P) + 0x18) = ofN P.nSsz)
    (hq : Qf (.read (ofN (ndP a P) + 0x18) .double)) :
    (∀ x ∈ gateHeadTrace base a P, Qf x) ∧ Run base anchor 0x1f62 (valueView keep a P size) (GateMem initial)
      0x1f68 (GateRegs keep a P size) (GateMem initial) (gateHeadTrace base a P) 2 [] := by
  have rd := ld (base := base) (m0 := anchor) (R := valueView keep a P size) (M := GateMem initial)
    at_122 (by imgS) (by decide) (by decide) (vb := ofN (ndP a P)) (val := ofN P.nSsz) rfl ha hr
    (fun m h => by change m = initial at h; rw [h]; exact hv)
  have mv' := mv (base := base) (m0 := anchor) (M := GateMem initial)
    (R := Function.update (valueView keep a P size) 5 (some (ofN P.nSsz))) at_126
    (by imgS) (by decide) (by decide) (vy := ofN a.value) rfl
  refine ⟨?_, rd.trans mv'⟩
  intro x hx
  simp only [gateHeadTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hf _ _
  · exact hq
  · exact hf _ _

theorem gateHead (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (ofN (ndP a P) + 0x18).toNat % 8 = 0)
    (hr : anchor.canRead (ofN (ndP a P) + 0x18) 8 = true)
    (hv : initial.read64 (ofN (ndP a P) + 0x18) = ofN P.nSsz)
    (hq : Qf (.read (ofN (ndP a P) + 0x18) .double)) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1f62 (valueView keep a P size) (GateMem initial)
      0x1f68 (GateRegs keep a P size) (GateMem initial) A 2 [] := by
  obtain ⟨allowed, run⟩ := gateHeadExact (base := base) hf ha hr hv hq
  exact ⟨_, allowed, run⟩

abbrev GateVar (keep : Addr × Addr) (a : Args) (P : Pub) (size room : Nat) :=
  Function.update (GateRegs keep a P size) 5 (some (ofN room))

theorem gateCapacityExact (hf : ∀ ad k, Qf (.fetch ad k)) (hz : P.nSsz = 0) {room : Nat}
    (ha : (ofN a.value + 0x0).toNat % 8 = 0) (hr : anchor.canRead (ofN a.value + 0x0) 8 = true)
    (hv : initial.read64 (ofN a.value + 0x0) = ofN room)
    (hq : Qf (.read (ofN a.value + 0x0) .double)) :
    (∀ x ∈ gateCapacityTrace base a, Qf x) ∧ Run base anchor 0x1f68 (GateRegs keep a P size) (GateMem initial)
      0x1f70 (GateVar keep a P size room) (GateMem initial) (gateCapacityTrace base a) 2 [] := by
  have b := brF (base := base) (m0 := anchor) (R := GateRegs keep a P size) (M := GateMem initial)
    at_128 (by imgS) (by decide) (vx := ofN P.nSsz) (vy := 0) rfl rfl
    (by simp [Branch.taken, hz])
  have rd := ld (base := base) (m0 := anchor) (M := GateMem initial) (R := GateRegs keep a P size)
    at_12c (by imgS) (by decide) (by decide) (vb := ofN a.value) (val := ofN room) rfl ha hr
    (fun m h => by change m = initial at h; rw [h]; exact hv)
  refine ⟨?_, b.trans rd⟩
  intro x hx
  simp only [gateCapacityTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hf _ _
  · exact hf _ _
  · exact hq

theorem gateCapacity (hf : ∀ ad k, Qf (.fetch ad k)) (hz : P.nSsz = 0) {room : Nat}
    (ha : (ofN a.value + 0x0).toNat % 8 = 0) (hr : anchor.canRead (ofN a.value + 0x0) 8 = true)
    (hv : initial.read64 (ofN a.value + 0x0) = ofN room)
    (hq : Qf (.read (ofN a.value + 0x0) .double)) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1f68 (GateRegs keep a P size) (GateMem initial)
      0x1f70 (GateVar keep a P size room) (GateMem initial) A 2 [] := by
  obtain ⟨allowed, run⟩ := gateCapacityExact (base := base) hf hz ha hr hv hq
  exact ⟨_, allowed, run⟩

theorem gateRefuse {room : Nat} (hs : size < 2 ^ 64) (hr : room < 2 ^ 64) (hl : room < size) :
    Run base anchor 0x1f70 (GateVar keep a P size room) (GateMem initial)
      0x203a (GateVar keep a P size room) (GateMem initial) [.fetch (base + ofN 0x1f70) 4] 1 [] := by
  exact brT at_130 (by imgS) (by decide) (vx := ofN room) (vy := ofN size) rfl rfl
    (by simp [Branch.taken, BitVec.ult, toNat_of hs, toNat_of hr, hl]) (by decide)

private theorem gateLimitExact (hf : ∀ ad k, Qf (.fetch ad k))
    {R : Regs} {lo : Nat} (r7 : R 7 = some (ofN lo)) (r20 : R 20 = some (ofN a.value))
    (r23 : R 23 = some (ofN size))
    (hR : ∀ r x, valueView keep a P size r = some x → R r = some x) :
    (∀ x ∈ gateLimitTrace base, Qf x) ∧ Run base anchor 0x1f78 R (GateMem initial)
      0x1f7e (zeroView (valueView keep a P size) lo (a.value + size)) (GateMem initial) (gateLimitTrace base) 2 [] := by
  have add' := add (base := base) (m0 := anchor) (M := GateMem initial) at_138
    (by imgS) (by decide) (by decide) r20 r23 (val := ofN (a.value + size)) (by rw [BitVec.ofNat_add])
  have k := li (base := base) (m0 := anchor) (M := GateMem initial)
    (R := Function.update R 28 (some (ofN (a.value + size)))) at_13c (by imgS) (by decide) (by decide)
  refine ⟨?_, (add'.trans k).mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)⟩
  · intro x hx
    simp only [gateLimitTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hf _ _
  · intro r x hx
    by_cases h7 : r = 7
    · subst r
      simp [zeroView] at hx
      subst x
      simpa [Function.update] using r7
    by_cases h28 : r = 28
    · subst r
      simp [zeroView] at hx
      subst x
      rfl
    by_cases h30 : r = 30
    · subst r
      simpa [zeroView, Function.update] using hx
    rw [Function.update_of_ne h30, Function.update_of_ne h28]
    by_cases h0 : r = 0
    · subst r
      have h : (0 : Addr) = x := by simpa [zeroView] using hx
      subst x
      exact hR 0 0 rfl
    · apply hR
      simpa only [zeroView, Function.update_of_ne h7, Function.update_of_ne h30,
        Function.update_of_ne h28, Function.update_of_ne h0] using hx

theorem gateFixedExact (hf : ∀ ad k, Qf (.fetch ad k)) (hs : P.nSsz < 2 ^ 64) (hz : P.nSsz ≠ 0) :
    (∀ x ∈ gateFixedTrace base, Qf x) ∧ Run base anchor 0x1f68 (GateRegs keep a P size) (GateMem initial)
      0x1f7e (zeroView (valueView keep a P size) a.value (a.value + size)) (GateMem initial) (gateFixedTrace base) 3 [] := by
  have b := brT (base := base) (m0 := anchor) (R := GateRegs keep a P size) (M := GateMem initial)
    at_128 (by imgS) (by decide) (vx := ofN P.nSsz) (vy := 0) rfl rfl
    (by
      have hh : ofN P.nSsz ≠ 0 := fun h => hz (by have := congrArg BitVec.toNat h; simpa [toNat_of hs] using this)
      simp [Branch.taken]
      exact hh)
    (T := 0x1f78) (by decide)
  obtain ⟨hA, k⟩ := gateLimitExact (base := base) (anchor := anchor) (initial := initial) hf
    (r7 := rfl) (r20 := rfl) (r23 := rfl) (R := GateRegs keep a P size) (lo := a.value) (by
      intro r x h
      by_cases e5 : r = 5
      · subst r
        cases h
      by_cases e7 : r = 7
      · subst r
        cases h
      simpa only [GateRegs, Function.update_of_ne e7, Function.update_of_ne e5] using h)
  exact ⟨fun x h => (List.mem_append.mp h).elim
    (fun y => by simp only [List.mem_singleton] at y; rw [y]; exact hf _ _) (hA x), b.trans k⟩

theorem gateFixed (hf : ∀ ad k, Qf (.fetch ad k)) (hs : P.nSsz < 2 ^ 64) (hz : P.nSsz ≠ 0) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1f68 (GateRegs keep a P size) (GateMem initial)
      0x1f7e (zeroView (valueView keep a P size) a.value (a.value + size)) (GateMem initial) A 3 [] := by
  obtain ⟨allowed, run⟩ := gateFixedExact (base := base) hf hs hz
  exact ⟨_, allowed, run⟩

theorem gateVariableExact (hf : ∀ ad k, Qf (.fetch ad k)) {room : Nat}
    (hs : size < 2 ^ 64) (hr : room < 2 ^ 64) (hfit : size ≤ room) :
    (∀ x ∈ gateVariableTrace base, Qf x) ∧ Run base anchor 0x1f70 (GateVar keep a P size room) (GateMem initial)
      0x1f7e (zeroView (valueView keep a P size) (a.value + 8) (a.value + size)) (GateMem initial) (gateVariableTrace base) 4 [] := by
  let R := Function.update (GateVar keep a P size room) 7 (some (ofN (a.value + 8)))
  have b := brF (base := base) (m0 := anchor) (R := GateVar keep a P size room) (M := GateMem initial)
    at_130 (by imgS) (by decide) (vx := ofN room) (vy := ofN size) rfl rfl
    (by simp [Branch.taken, BitVec.ult, toNat_of hs, toNat_of hr, Nat.not_lt.mpr hfit])
  have add' := addi (base := base) (m0 := anchor) (R := GateVar keep a P size room) (M := GateMem initial)
    at_134 (by imgS) (by decide) (by decide) (v := ofN a.value) rfl
    (val := ofN (a.value + 8)) (by rw [BitVec.ofNat_add]; rfl)
  obtain ⟨hA, k⟩ := gateLimitExact (base := base) (anchor := anchor) (initial := initial) hf
    (r7 := rfl) (r20 := rfl) (r23 := rfl) (R := R) (lo := a.value + 8) (by
      intro r x h
      by_cases e5 : r = 5
      · subst r
        cases h
      by_cases e7 : r = 7
      · subst r
        cases h
      simpa only [R, GateVar, GateRegs, Function.update_of_ne e7, Function.update_of_ne e5] using h)
  refine ⟨?_, (b.trans add').trans k⟩
  intro x hx
  simp only [gateVariableTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | hx
  · exact hf _ _
  · exact hf _ _
  · exact hA _ hx

theorem gateVariable (hf : ∀ ad k, Qf (.fetch ad k)) {room : Nat}
    (hs : size < 2 ^ 64) (hr : room < 2 ^ 64) (hfit : size ≤ room) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1f70 (GateVar keep a P size room) (GateMem initial)
      0x1f7e (zeroView (valueView keep a P size) (a.value + 8) (a.value + size)) (GateMem initial) A 4 [] := by
  obtain ⟨allowed, run⟩ := gateVariableExact (base := base) hf hs hr hfit
  exact ⟨_, allowed, run⟩

end

end Ssz.RISCV64.ssz_deserialize
