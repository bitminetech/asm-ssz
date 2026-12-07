import SszProofs.RISCV64.ssz_deserialize.ZeroGate

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.Mem (writes writes_append)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

abbrev storeView (initial : Memory) (W : List (Addr × Addr)) :=
  fun m : Memory => m = writes initial W

theorem storeView_next {initial m : Memory} {W : List (Addr × Addr)} {p v : Addr}
    (h : storeView initial W m) : storeView initial (W ++ [(p, v)]) (m.write64 p v) := by
  change m = _ at h
  change _ = _
  rw [h, writes_append]
  rfl

abbrev ctxW (a : Args) : List (Addr × Addr) := [(ofN (a.scratch + 96) + 0x10, 1)]

abbrev callStartW (a : Args) (P : Pub) : List (Addr × Addr) :=
  ctxW a ++
    [(ofN (a.scratch + 96) + 0x18, ofN (stP a P + cntP P)), (spc P + 0x20, ofN (stP a P)),
      (spc P + 0x0, ofN a.value), (spc P + 0x8, ofN a.value), (spc P + 0x18, ofN (cntP P))]

/-- The register values before the fixed-versus-variable dispatch in the write pass. -/
abbrev writeDispatchView (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) : Regs :=
  Function.update (Function.update
    (Function.update (Function.update (valueView keep a P size) 22 (some (ofN a.value))) 6 (some (ofN (cntP P))))
    28 (some (ofN P.nKind))) 29 (some (ofN P.nSsz))

def writeModeTrace (base : Addr) (a : Args) : List Access :=
  [.fetch (base + ofN 0x1bda) 2, .fetch (base + ofN 0x1bdc) 4,
    .write (ofN (a.scratch + 96) + 0x10) .double, .fetch (base + ofN 0x1be0) 2]

private def writePrefixStartTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1be2) 4, .read (ofN a.serialized + 0x8) .double, .fetch (base + ofN 0x1be6) 2,
    .fetch (base + ofN 0x1be8) 4, .read (ofN a.serialized + 0x10) .double, .fetch (base + ofN 0x1bec) 4,
    .fetch (base + ofN 0x1bf0) 4, .write (ofN (a.scratch + 96) + 0x18) .double,
    .fetch (base + ofN 0x1bf4) 2, .write (spc P + 0x20) .double]

private def writePrefixEndTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1bf6) 2, .write (spc P + 0x0) .double,
    .fetch (base + ofN 0x1bf8) 2, .write (spc P + 0x8) .double,
    .fetch (base + ofN 0x1bfa) 2, .write (spc P + 0x18) .double,
    .fetch (base + ofN 0x1bfc) 4, .read (ofN (ndP a P) + 0x0) .double,
    .fetch (base + ofN 0x1c00) 4, .read (ofN (ndP a P) + 0x18) .double]

def writePrefixTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  writePrefixStartTrace base a P ++ writePrefixEndTrace base a P

section
variable {base : Addr} {anchor initial : Memory} {Qf : Access → Prop}
variable {keep : Addr × Addr} {a : Args} {P : Pub} {size : Nat}

abbrev Rw (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (Function.update (valueView keep a P size) 5 (some 1)) 22 (some (ofN a.value))

private theorem readyWeaken (a : Args) (P : Pub) (size : Nat)
    {r : Reg} {x : Addr} (h : valueView keep a P size r = some x) :
    zeroView (valueView keep a P size) (a.value + size) (a.value + size) r = some x := by
  by_cases h7 : r = 7
  · subst r
    cases h
  by_cases h28 : r = 28
  · subst r
    cases h
  by_cases h30 : r = 30
  · subst r
    cases h
  by_cases h0 : r = 0
  · subst r
    exact h
  simpa only [zeroView, Function.update_of_ne h7, Function.update_of_ne h28,
    Function.update_of_ne h30, Function.update_of_ne h0] using h

/-- Set measure/write mode to write and record the actual value address as the slot base. -/
theorem writeModeExact (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (ofN (a.scratch + 96) + 0x10).toNat % 8 = 0)
    (hw : anchor.canWrite (ofN (a.scratch + 96) + 0x10) 8 = true)
    (hq : Qf (.write (ofN (a.scratch + 96) + 0x10) .double)) :
    (∀ x ∈ writeModeTrace base a, Qf x) ∧
      Run base anchor 0x1bda (zeroView (valueView keep a P size) (a.value + size) (a.value + size)) (storeView initial [])
        0x1be2 (Rw keep a P size) (storeView initial (ctxW a)) (writeModeTrace base a) 3 [] := by
  have p := li (base := base) (m0 := anchor) (M := storeView initial [])
    (R := valueView keep a P size) at_15a (by imgS) (by decide) (by decide)
  have q := sd (base := base) (m0 := anchor) (M := storeView initial [])
    (M' := storeView initial (ctxW a)) (R := Function.update (valueView keep a P size) 5 (some 1))
    at_15c (by imgS) (by decide) (vb := ofN (a.scratch + 96)) (vr := 1) rfl rfl ha hw
    (fun _ h => storeView_next (W := []) h)
  have r := mv (base := base) (m0 := anchor) (M := storeView initial (ctxW a))
    (R := Function.update (valueView keep a P size) 5 (some 1)) at_160
    (by imgS) (by decide) (by decide) (vy := ofN a.value) rfl
  refine ⟨?_, ((p.trans q).trans r).mono (fun _ _ h => readyWeaken a P size h)
    (fun _ h => h) (fun _ _ h => h) (fun _ h => h)⟩
  intro x hx
  simp only [writeModeTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hf _ _
  · exact hf _ _
  · exact hq
  · exact hf _ _

theorem writeMode (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (ofN (a.scratch + 96) + 0x10).toNat % 8 = 0)
    (hw : anchor.canWrite (ofN (a.scratch + 96) + 0x10) 8 = true)
    (hq : Qf (.write (ofN (a.scratch + 96) + 0x10) .double)) :
    ∃ A, (∀ x ∈ A, Qf x) ∧
      Run base anchor 0x1bda (zeroView (valueView keep a P size) (a.value + size) (a.value + size)) (storeView initial [])
        0x1be2 (Rw keep a P size) (storeView initial (ctxW a)) A 3 [] := by
  obtain ⟨allowed, run⟩ := writeModeExact (base := base) hf ha hw hq
  exact ⟨_, allowed, run⟩

/-- Permissions and the fixed word values consumed by the second call's leading instructions. -/
structure WritePrefixData (a : Args) (P : Pub) (anchor initial : Memory) (Qf : Access → Prop) : Prop where
  readOff : (ofN a.serialized + 0x8).toNat % 8 = 0 ∧ anchor.canRead (ofN a.serialized + 0x8) 8 = true ∧
    (writes initial (ctxW a)).read64 (ofN a.serialized + 0x8) = ofN P.bOff ∧ Qf (.read (ofN a.serialized + 0x8) .double)
  readCount : (ofN a.serialized + 0x10).toNat % 8 = 0 ∧ anchor.canRead (ofN a.serialized + 0x10) 8 = true ∧
    (writes initial (ctxW a)).read64 (ofN a.serialized + 0x10) = ofN P.bCnt ∧ Qf (.read (ofN a.serialized + 0x10) .double)
  readKind : (ofN (ndP a P) + 0x0).toNat % 8 = 0 ∧ anchor.canRead (ofN (ndP a P) + 0x0) 8 = true ∧
    (writes initial (callStartW a P)).read64 (ofN (ndP a P) + 0x0) = ofN P.nKind ∧ Qf (.read (ofN (ndP a P) + 0x0) .double)
  readSize : (ofN (ndP a P) + 0x18).toNat % 8 = 0 ∧ anchor.canRead (ofN (ndP a P) + 0x18) 8 = true ∧
    (writes initial (callStartW a P)).read64 (ofN (ndP a P) + 0x18) = ofN P.nSsz ∧ Qf (.read (ofN (ndP a P) + 0x18) .double)
  writeEnd : (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0 ∧ anchor.canWrite (ofN (a.scratch + 96) + 0x18) 8 = true ∧
    Qf (.write (ofN (a.scratch + 96) + 0x18) .double)
  writeFrame : ∀ k ∈ [0x20, 0x0, 0x8, 0x18], (spc P + k).toNat % 8 = 0 ∧
    anchor.canWrite (spc P + k) 8 = true ∧ Qf (.write (spc P + k) .double)

private theorem traceOne {Q : Access → Prop} {x : Access} (h : Q x) : ∀ y ∈ [x], Q y := by
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact h

private theorem traceTwo {Q : Access → Prop} {x z : Access} (h : Q x) (k : Q z) : ∀ y ∈ [x, z], Q y := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact h
  · exact k

private theorem traceAppend {Q : Access → Prop} {A B : List Access}
    (h : ∀ x ∈ A, Q x) (k : ∀ x ∈ B, Q x) : ∀ x ∈ A ++ B, Q x :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private abbrev wEnd (a : Args) (P : Pub) :=
  ctxW a ++ [(ofN (a.scratch + 96) + 0x18, ofN (stP a P + cntP P))]
private abbrev wMid (a : Args) (P : Pub) := wEnd a P ++ [(spc P + 0x20, ofN (stP a P))]

private abbrev vMid (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (Function.update (Function.update
    (Function.update (Rw keep a P size) 5 (some (ofN P.bOff))) 5
    (some (ofN (stP a P)))) 6 (some (ofN (cntP P)))) 7 (some (ofN (stP a P + cntP P)))

private abbrev vOff (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (Rw keep a P size) 5 (some (ofN P.bOff))
private abbrev vStart (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (vOff keep a P size) 5 (some (ofN (stP a P)))
private abbrev vCount (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (vStart keep a P size) 6 (some (ofN (cntP P)))
private abbrev vKind (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (vMid keep a P size) 28 (some (ofN P.nKind))
private abbrev vLast (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) :=
  Function.update (vKind keep a P size) 29 (some (ofN P.nSsz))

private abbrev wPointer (a : Args) (P : Pub) := wMid a P ++ [(spc P + 0x0, ofN a.value)]
private abbrev wBase (a : Args) (P : Pub) := wPointer a P ++ [(spc P + 0x8, ofN a.value)]

private theorem PrefixOff (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1be2) 4, .read (ofN a.serialized + 0x8) .double], Qf x) ∧
      Run base anchor 0x1be2 (Rw keep a P size) (storeView initial (ctxW a))
        0x1be6 (vOff keep a P size) (storeView initial (ctxW a)) [.fetch (base + ofN 0x1be2) 4, .read (ofN a.serialized + 0x8) .double] 1 [] := by
  exact ⟨traceTwo (hf _ _) h.readOff.2.2.2, ld (base := base) (m0 := anchor) (M := storeView initial (ctxW a)) (R := Rw keep a P size) at_162
    (by imgS) (by decide) (by decide) (vb := ofN a.serialized) (val := ofN P.bOff)
    rfl h.readOff.1 h.readOff.2.1 (fun m hm => by change m = _ at hm; rw [hm]; exact h.readOff.2.2.1)⟩

private theorem PrefixAddr (hf : ∀ ad k, Qf (.fetch ad k)) :
    (∀ x ∈ [.fetch (base + ofN 0x1be6) 2], Qf x) ∧
      Run base anchor 0x1be6 (vOff keep a P size) (storeView initial (ctxW a))
        0x1be8 (vStart keep a P size) (storeView initial (ctxW a)) [.fetch (base + ofN 0x1be6) 2] 1 [] := by
  exact ⟨traceOne (hf _ _), add (base := base) (m0 := anchor) (M := storeView initial (ctxW a)) (R := vOff keep a P size)
    at_166 (by imgS) (by decide) (by decide) (vx := ofN P.bOff) (vy := ofN a.serialized)
    rfl rfl (val := ofN (stP a P)) (by unfold stP; rw [BitVec.ofNat_add, BitVec.add_comm])⟩

private theorem PrefixSize (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1be8) 4, .read (ofN a.serialized + 0x10) .double], Qf x) ∧
      Run base anchor 0x1be8 (vStart keep a P size) (storeView initial (ctxW a))
        0x1bec (vCount keep a P size) (storeView initial (ctxW a)) [.fetch (base + ofN 0x1be8) 4, .read (ofN a.serialized + 0x10) .double] 1 [] := by
  exact ⟨traceTwo (hf _ _) h.readCount.2.2.2, ld (base := base) (m0 := anchor) (M := storeView initial (ctxW a)) (R := vStart keep a P size) at_168
    (by imgS) (by decide) (by decide) (vb := ofN a.serialized) (val := ofN (cntP P))
    rfl h.readCount.1 h.readCount.2.1 (fun m hm => by change m = _ at hm; rw [hm]; exact h.readCount.2.2.1)⟩

private theorem PrefixEndAddr (hf : ∀ ad k, Qf (.fetch ad k)) :
    (∀ x ∈ [.fetch (base + ofN 0x1bec) 4], Qf x) ∧
      Run base anchor 0x1bec (vCount keep a P size) (storeView initial (ctxW a))
        0x1bf0 (vMid keep a P size) (storeView initial (ctxW a)) [.fetch (base + ofN 0x1bec) 4] 1 [] := by
  exact ⟨traceOne (hf _ _), add (base := base) (m0 := anchor) (M := storeView initial (ctxW a)) (R := vCount keep a P size)
    at_16c (by imgS) (by decide) (by decide) (vx := ofN (stP a P)) (vy := ofN (cntP P))
    rfl rfl (val := ofN (stP a P + cntP P)) (by rw [BitVec.ofNat_add])⟩

private theorem PrefixEndWrite (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bf0) 4, .write (ofN (a.scratch + 96) + 0x18) .double], Qf x) ∧
      Run base anchor 0x1bf0 (vMid keep a P size) (storeView initial (ctxW a))
        0x1bf4 (vMid keep a P size) (storeView initial (wEnd a P)) [.fetch (base + ofN 0x1bf0) 4, .write (ofN (a.scratch + 96) + 0x18) .double] 1 [] := by
  exact ⟨traceTwo (hf _ _) h.writeEnd.2.2, sd (base := base) (m0 := anchor) (M := storeView initial (ctxW a)) (M' := storeView initial (wEnd a P)) (R := vMid keep a P size)
    at_170 (by imgS) (by decide) (vb := ofN (a.scratch + 96)) (vr := ofN (stP a P + cntP P))
    rfl rfl h.writeEnd.1 h.writeEnd.2.1 (fun _ hm => storeView_next hm)⟩

private theorem PrefixPosition (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bf4) 2, .write (spc P + 0x20) .double], Qf x) ∧
      Run base anchor 0x1bf4 (vMid keep a P size) (storeView initial (wEnd a P))
        0x1bf6 (vMid keep a P size) (storeView initial (wMid a P)) [.fetch (base + ofN 0x1bf4) 2, .write (spc P + 0x20) .double] 1 [] := by
  have P0 := h.writeFrame 0x20 (by simp)
  exact ⟨traceTwo (hf _ _) P0.2.2, sd (base := base) (m0 := anchor) (M := storeView initial (wEnd a P)) (M' := storeView initial (wMid a P)) (R := vMid keep a P size)
    at_174 (by imgS) (by decide) (vb := spc P) (vr := ofN (stP a P)) rfl rfl P0.1 P0.2.1 (fun _ hm => storeView_next (W := wEnd a P) (p := spc P + 0x20) (v := ofN (stP a P)) hm)⟩

private theorem PrefixPointer (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bf6) 2, .write (spc P + 0x0) .double], Qf x) ∧
      Run base anchor 0x1bf6 (vMid keep a P size) (storeView initial (wMid a P))
        0x1bf8 (vMid keep a P size) (storeView initial (wPointer a P)) [.fetch (base + ofN 0x1bf6) 2, .write (spc P + 0x0) .double] 1 [] := by
  have P1 := h.writeFrame 0x0 (by simp)
  exact ⟨traceTwo (hf _ _) P1.2.2, sd (base := base) (m0 := anchor) (M := storeView initial (wMid a P)) (M' := storeView initial (wPointer a P)) (R := vMid keep a P size)
    at_176 (by imgS) (by decide) (vb := spc P) (vr := ofN a.value) rfl rfl P1.1 P1.2.1 (fun _ hm => storeView_next hm)⟩

private theorem PrefixBase (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bf8) 2, .write (spc P + 0x8) .double], Qf x) ∧
      Run base anchor 0x1bf8 (vMid keep a P size) (storeView initial (wPointer a P))
        0x1bfa (vMid keep a P size) (storeView initial (wBase a P)) [.fetch (base + ofN 0x1bf8) 2, .write (spc P + 0x8) .double] 1 [] := by
  have P2 := h.writeFrame 0x8 (by simp)
  exact ⟨traceTwo (hf _ _) P2.2.2, sd (base := base) (m0 := anchor) (M := storeView initial (wPointer a P)) (M' := storeView initial (wBase a P)) (R := vMid keep a P size)
    at_178 (by imgS) (by decide) (vb := spc P) (vr := ofN a.value) rfl rfl P2.1 P2.2.1 (fun _ hm => storeView_next hm)⟩

private theorem PrefixScope (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bfa) 2, .write (spc P + 0x18) .double], Qf x) ∧
      Run base anchor 0x1bfa (vMid keep a P size) (storeView initial (wBase a P))
        0x1bfc (vMid keep a P size) (storeView initial (callStartW a P)) [.fetch (base + ofN 0x1bfa) 2, .write (spc P + 0x18) .double] 1 [] := by
  have P3 := h.writeFrame 0x18 (by simp)
  have wEq : wBase a P ++ [(spc P + 0x18, ofN (cntP P))] = callStartW a P := by
    simp only [wBase, wPointer, wMid, wEnd, callStartW, List.append_assoc, List.singleton_append] <;> rfl
  exact ⟨traceTwo (hf _ _) P3.2.2, sd (base := base) (m0 := anchor) (M := storeView initial (wBase a P)) (M' := storeView initial (callStartW a P)) (R := vMid keep a P size)
    at_17a (by imgS) (by decide) (vb := spc P) (vr := ofN (cntP P)) rfl rfl P3.1 P3.2.1 (fun _ hm => by
      have h := storeView_next (W := wBase a P) (p := spc P + 0x18) (v := ofN (cntP P)) hm
      rw [wEq] at h
      exact h)⟩

private theorem PrefixKind (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1bfc) 4, .read (ofN (ndP a P) + 0x0) .double], Qf x) ∧
      Run base anchor 0x1bfc (vMid keep a P size) (storeView initial (callStartW a P))
        0x1c00 (vKind keep a P size) (storeView initial (callStartW a P)) [.fetch (base + ofN 0x1bfc) 4, .read (ofN (ndP a P) + 0x0) .double] 1 [] := by
  exact ⟨traceTwo (hf _ _) h.readKind.2.2.2, ld (base := base) (m0 := anchor) (M := storeView initial (callStartW a P)) (R := vMid keep a P size) at_17c
    (by imgS) (by decide) (by decide) (vb := ofN (ndP a P)) (val := ofN P.nKind)
    rfl h.readKind.1 h.readKind.2.1 (fun m hm => by change m = _ at hm; rw [hm]; exact h.readKind.2.2.1)⟩

private theorem PrefixNodeSize (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ [.fetch (base + ofN 0x1c00) 4, .read (ofN (ndP a P) + 0x18) .double], Qf x) ∧
      Run base anchor 0x1c00 (vKind keep a P size) (storeView initial (callStartW a P))
        0x1c04 (vLast keep a P size) (storeView initial (callStartW a P)) [.fetch (base + ofN 0x1c00) 4, .read (ofN (ndP a P) + 0x18) .double] 1 [] := by
  exact ⟨traceTwo (hf _ _) h.readSize.2.2.2, ld (base := base) (m0 := anchor) (M := storeView initial (callStartW a P)) (R := vKind keep a P size) at_180
    (by imgS) (by decide) (by decide) (vb := ofN (ndP a P)) (val := ofN P.nSsz)
    rfl h.readSize.1 h.readSize.2.1 (fun m hm => by change m = _ at hm; rw [hm]; exact h.readSize.2.2.1)⟩

private theorem writePrefixStartExact (hf : ∀ ad k, Qf (.fetch ad k))
    (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ writePrefixStartTrace base a P, Qf x) ∧
      Run base anchor 0x1be2 (Rw keep a P size) (storeView initial (ctxW a))
        0x1bf6 (vMid keep a P size) (storeView initial (wMid a P)) (writePrefixStartTrace base a P) 6 [] := by
  obtain ⟨qA0, A0⟩ := PrefixOff (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qA1, A1⟩ := PrefixAddr (base := base) (anchor := anchor) (initial := initial) (a := a) (P := P) (keep := keep) (size := size) hf
  obtain ⟨qA2, A2⟩ := PrefixSize (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qA3, A3⟩ := PrefixEndAddr (base := base) (anchor := anchor) (initial := initial) (a := a) (P := P) (keep := keep) (size := size) hf
  obtain ⟨qS0, S0⟩ := PrefixEndWrite (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qS1, S1⟩ := PrefixPosition (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  exact ⟨traceAppend (traceAppend (traceAppend (traceAppend (traceAppend (qA0) qA1) qA2) qA3) qS0) qS1, (((((A0).trans A1).trans A2).trans A3).trans S0).trans S1⟩

private theorem writePrefixEndExact (hf : ∀ ad k, Qf (.fetch ad k))
    (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ writePrefixEndTrace base a P, Qf x) ∧
      Run base anchor 0x1bf6 (vMid keep a P size) (storeView initial (wMid a P))
        0x1c04 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) (writePrefixEndTrace base a P) 5 [] := by
  obtain ⟨qS2, S2⟩ := PrefixPointer (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qS3, S3⟩ := PrefixBase (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qS4, S4⟩ := PrefixScope (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qL0, L0⟩ := PrefixKind (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  obtain ⟨qL1, L1⟩ := PrefixNodeSize (base := base) (anchor := anchor) (initial := initial) (keep := keep) (size := size) hf h
  have run := ((((S2).trans S3).trans S4).trans L0).trans L1
  refine ⟨traceAppend (traceAppend (traceAppend (traceAppend (qS2) qS3) qS4) qL0) qL1, run.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)⟩
  intro r x hx
  have h5 : writeDispatchView keep a P size 5 = none := rfl
  have h7 : writeDispatchView keep a P size 7 = none := rfl
  have hh5 : r ≠ 5 := fun h => by subst r; rw [h5] at hx; cases hx
  have hh7 : r ≠ 7 := fun h => by subst r; rw [h7] at hx; cases hx
  by_cases h29 : r = 29
  · subst r
    exact hx
  by_cases h28 : r = 28
  · subst r
    exact hx
  by_cases h6 : r = 6
  · subst r
    exact hx
  by_cases h22 : r = 22
  · subst r
    exact hx
  simpa only [vLast, vKind, vMid, Rw, writeDispatchView,
    Function.update_of_ne h29, Function.update_of_ne h28, Function.update_of_ne h6,
    Function.update_of_ne h22, Function.update_of_ne hh5, Function.update_of_ne hh7] using hx

/-- Set the write cursor, the value pointers, and scope, and read the node tags before dispatch. -/
theorem writePrefixExact (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    (∀ x ∈ writePrefixTrace base a P, Qf x) ∧ Run base anchor 0x1be2 (Rw keep a P size) (storeView initial (ctxW a))
      0x1c04 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) (writePrefixTrace base a P) 11 [] := by
  obtain ⟨ha, first⟩ := writePrefixStartExact (base := base) (keep := keep) (size := size) hf h
  obtain ⟨hb, second⟩ := writePrefixEndExact (base := base) (keep := keep) (size := size) hf h
  exact ⟨ traceAppend ha hb, first.trans second⟩

theorem writePrefix (hf : ∀ ad k, Qf (.fetch ad k)) (h : WritePrefixData a P anchor initial Qf) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1be2 (Rw keep a P size) (storeView initial (ctxW a))
      0x1c04 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) A 11 [] := by
  obtain ⟨allowed, run⟩ := writePrefixExact (base := base) hf h
  exact ⟨_, allowed, run⟩

end

end Ssz.RISCV64.ssz_deserialize
