import SszProofs.RISCV64.ssz_deserialize.WriteSetup

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev writeFixedW (a : Args) (P : Pub) : List (Addr × Addr) :=
  callStartW a P ++ [(spc P + 0x10, 0), (spc P + 0x28, ofN (P.nMem + a.value))]

abbrev writeVarW (a : Args) (P : Pub) : List (Addr × Addr) :=
  callStartW a P ++ [(spc P + 0x10, 2)]

abbrev writeArgView (keep : Addr × Addr) (a : Args) (P : Pub) (size : Nat) : Regs :=
  Function.update (Function.update (Function.update (Function.update
    (writeDispatchView keep a P size) 10 (some (ofN (a.scratch + 96))))
    11 (some (ofN (ndP a P)))) 12 (some (spc P))) 13 (some (spc P + 0x20))

def dispatchWriteFixedTrace (base : Addr) (P : Pub) : List Access :=
  let common := [.fetch (base + ofN 0x1fc4) 4, .fetch (base + ofN 0x1fc8) 2, .fetch (base + ofN 0x1fca) 4]
  if P.nKind = 9 then common else
    let more := common ++ [.fetch (base + ofN 0x1fce) 2, .fetch (base + ofN 0x1fd0) 4]
    if P.nKind = 7 then more else more ++ [.fetch (base + ofN 0x1fd4) 4]

def dispatchWriteFixedSteps (P : Pub) : Nat := if P.nKind = 9 then 3 else if P.nKind = 7 then 5 else 6

private def writeArgsTrace (base : Addr) (N : Nat) : List Access :=
  [.fetch (base + ofN N) 2, .fetch (base + ofN (N + 2)) 2,
    .fetch (base + ofN (N + 4)) 2, .fetch (base + ofN (N + 6)) 2]

def writeArgsVarTrace (base : Addr) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x2002) 2, .fetch (base + ofN 0x2004) 2,
    .write (spc P + 0x10) .double] ++ writeArgsTrace base 0x2006

def writeArgsFixedTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1fe4) 2, .write (spc P + 0x10) .double,
    .fetch (base + ofN 0x1fe6) 4, .read (ofN (ndP a P) + 0x20) .double,
    .fetch (base + ofN 0x1fea) 2, .fetch (base + ofN 0x1fec) 2,
    .write (spc P + 0x28) .double] ++ writeArgsTrace base 0x1fee

section
variable {base : Addr} {anchor initial : Memory} {Qf : Access → Prop}
variable {keep : Addr × Addr} {a : Args} {P : Pub} {size : Nat}

private theorem drop30 (r : Reg) (w : Addr) (v : Addr)
    (h : writeDispatchView keep a P size r = some w) :
    Function.update (writeDispatchView keep a P size) 30 (some v) r = some w := by
  by_cases h30 : r = 30
  · subst r
    cases h
  · rw [Function.update_of_ne h30]
    exact h

private theorem drop30Twice (r : Reg) (w v v' : Addr) (h : writeDispatchView keep a P size r = some w) :
    Function.update (Function.update (writeDispatchView keep a P size) 30 (some v)) 30 (some v') r = some w := by
  by_cases h30 : r = 30
  · subst r
    cases h
  · rw [Function.update_of_ne h30, Function.update_of_ne h30]
    exact h

theorem dispatchWriteFixedExact (hf : ∀ ad k, Qf (.fetch ad k))
    (hs : P.nSsz < 2 ^ 64) (hk : P.nKind < 2 ^ 64) (hcount : P.bCnt < 2 ^ 64)
    (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    (∀ x ∈ dispatchWriteFixedTrace base P, Qf x) ∧
      Run base anchor 0x1fc4 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
        0x1fe4 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) (dispatchWriteFixedTrace base P) (dispatchWriteFixedSteps P) [] := by
  let R := writeDispatchView keep a P size
  let M := storeView initial (callStartW a P)
  have hsize : ofN P.nSsz ≠ (0#64 : Addr) := fun h => h0 (by
    have hn := congrArg BitVec.toNat h
    rwa [toNat_of hs] at hn)
  have A0 := brF (base := base) (m0 := anchor) (M := M) (R := R) at_184 (by imgS) (by decide)
    (vx := ofN P.nSsz) (vy := 0) rfl rfl (by simp [Branch.taken, hsize])
  have A1 := li (base := base) (m0 := anchor) (M := M) (R := R) at_188 (by imgS) (by decide) (by decide)
  let R9 := Function.update R 30 (some 9)
  let R7 := Function.update R9 30 (some 7)
  by_cases h9 : P.nKind = 9
  · have B := brT (base := base) (m0 := anchor) (M := M) (R := R9) at_18a (by imgS) (by decide)
      (vx := ofN P.nKind) (vy := 9) rfl rfl (by simp [Branch.taken, h9]) (T := 0x1fe4) (by decide)
    simp only [dispatchWriteFixedTrace, dispatchWriteFixedSteps, ite_eq_left h9]
    refine ⟨?_, ((A0.trans A1).trans B).mono (fun _ _ h => h) (fun _ h => h)
      (fun r w h => drop30 r w 9 h) (fun _ h => h)⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hf _ _
  have hne9 : ofN P.nKind ≠ (9#64 : Addr) := fun h => h9 (by have hn := congrArg BitVec.toNat h; rwa [toNat_of hk] at hn)
  have A2 := brF (base := base) (m0 := anchor) (M := M) (R := R9) at_18a (by imgS) (by decide)
    (vx := ofN P.nKind) (vy := 9) rfl rfl (by simp [Branch.taken, hne9])
  have A3 := li (base := base) (m0 := anchor) (M := M) (R := R9) at_18e (by imgS) (by decide) (by decide)
  by_cases h7 : P.nKind = 7
  · have B := brT (base := base) (m0 := anchor) (M := M) (R := R7) at_190 (by imgS) (by decide)
      (vx := ofN P.nKind) (vy := 7) rfl rfl (by simp [Branch.taken, h7]) (T := 0x1fe4) (by decide)
    simp only [dispatchWriteFixedTrace, dispatchWriteFixedSteps, ite_eq_right h9, ite_eq_left h7]
    refine ⟨?_, ((((A0.trans A1).trans A2).trans A3).trans B).mono (fun _ _ h => h)
      (fun _ h => h) (fun r w h => drop30Twice r w 9 7 h) (fun _ h => h)⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl) <;> exact hf _ _
  have hne7 : ofN P.nKind ≠ (7#64 : Addr) := fun h => h7 (by have hn := congrArg BitVec.toNat h; rwa [toNat_of hk] at hn)
  have A4 := brF (base := base) (m0 := anchor) (M := M) (R := R7) at_190 (by imgS) (by decide)
    (vx := ofN P.nKind) (vy := 7) rfl rfl (by simp [Branch.taken, hne7])
  have hc : P.bCnt = P.nSsz := by unfold FixGo at hg; omega
  have B := brT (base := base) (m0 := anchor) (M := M) (R := R7) at_194 (by imgS) (by decide)
    (vx := ofN (cntP P)) (vy := ofN P.nSsz) rfl rfl
    (by simp [Branch.taken, cntP, hc]) (T := 0x1fe4) (by decide)
  simp only [dispatchWriteFixedTrace, dispatchWriteFixedSteps, ite_eq_right h9, ite_eq_right h7]
  refine ⟨?_, (((((A0.trans A1).trans A2).trans A3).trans A4).trans B).mono (fun _ _ h => h)
    (fun _ h => h) (fun r w h => drop30Twice r w 9 7 h) (fun _ h => h)⟩
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl) | (rfl | rfl)) | rfl <;> exact hf _ _

theorem dispatchWriteFixed (hf : ∀ ad k, Qf (.fetch ad k))
    (hs : P.nSsz < 2 ^ 64) (hk : P.nKind < 2 ^ 64) (hcount : P.bCnt < 2 ^ 64)
    (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    ∃ A n, n ≤ 6 ∧ (∀ x ∈ A, Qf x) ∧
      Run base anchor 0x1fc4 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
        0x1fe4 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) A n [] := by
  obtain ⟨allowed, run⟩ := dispatchWriteFixedExact (base := base) hf hs hk hcount h0 hg
  exact ⟨_, _, by unfold dispatchWriteFixedSteps; split <;> (try split) <;> omega, allowed, run⟩

theorem dispatchWriteVar (h : P.nSsz = 0) :
    Run base anchor 0x1fc4 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
      0x2002 (writeDispatchView keep a P size) (storeView initial (callStartW a P)) [.fetch (base + ofN 0x1fc4) 4] 1 [] :=
  brT at_184 (by imgS) (by decide) (vx := ofN P.nSsz) (vy := 0) rfl rfl
    (by simp [Branch.taken, h]) (by decide)

theorem writeArgsExact (hf : ∀ ad k, Qf (.fetch ad k)) {N : Nat} {W : List (Addr × Addr)}
    (h0 : localAt N = some (.base (.scalar ⟨.add 10 0 9, 2⟩)))
    (h1 : localAt (N + 2) = some (.base (.scalar ⟨.add 11 0 18, 2⟩)))
    (h2 : localAt (N + 4) = some (.base (.scalar ⟨.add 12 0 2, 2⟩)))
    (h3 : localAt (N + 6) = some (.base (.scalar ⟨.addi 13 2 0x20, 2⟩)))
    (fit : N + 8 ≤ imageSpan) (even : N % 2 = 0) :
    (∀ x ∈ writeArgsTrace base N, Qf x) ∧ Run base anchor N (writeDispatchView keep a P size) (storeView initial W)
      (N + 8) (writeArgView keep a P size) (storeView initial W) (writeArgsTrace base N) 4 [] := by
  let R0 := writeDispatchView keep a P size
  let R1 := Function.update R0 10 (some (ofN (a.scratch + 96)))
  let R2 := Function.update R1 11 (some (ofN (ndP a P)))
  let R3 := Function.update R2 12 (some (spc P))
  let M := storeView initial W
  have r0 := mv (base := base) (m0 := anchor) (M := M) (R := R0)
    h0 (by omega) even (by decide) (vy := ofN (a.scratch + 96)) rfl
  have r1 := mv (base := base) (m0 := anchor) (M := M) (R := R1)
    h1 (by omega) (by omega) (by decide) (vy := ofN (ndP a P)) rfl
  have r2 := mv (base := base) (m0 := anchor) (M := M) (R := R2)
    h2 (by omega) (by omega) (by decide) (vy := spc P) rfl
  have r3 := addi (base := base) (m0 := anchor) (M := M) (R := R3)
    h3 (by omega) (by omega) (by decide) (v := spc P) rfl (val := spc P + 0x20) rfl
  have rr : Run base anchor N R0 M (N + 8) (writeArgView keep a P size) M
      [.fetch (base + ofN N) 2, .fetch (base + ofN (N + 2)) 2, .fetch (base + ofN (N + 4)) 2,
        .fetch (base + ofN (N + 6)) 2] 4 [] := by
    have e4 : N + 2 + 2 = N + 4 := by omega
    have e6 : N + 4 + 2 = N + 6 := by omega
    have e8 : N + 6 + 2 = N + 8 := by omega
    rw [e4] at r1
    rw [e6] at r2
    rw [e8] at r3
    exact ((r0.trans r1).trans r2).trans r3
  refine ⟨?_, rr⟩
  intro x hx
  simp only [writeArgsTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact hf _ _

theorem writeArgs (hf : ∀ ad k, Qf (.fetch ad k)) {N : Nat} {W : List (Addr × Addr)}
    (h0 : localAt N = some (.base (.scalar ⟨.add 10 0 9, 2⟩)))
    (h1 : localAt (N + 2) = some (.base (.scalar ⟨.add 11 0 18, 2⟩)))
    (h2 : localAt (N + 4) = some (.base (.scalar ⟨.add 12 0 2, 2⟩)))
    (h3 : localAt (N + 6) = some (.base (.scalar ⟨.addi 13 2 0x20, 2⟩)))
    (fit : N + 8 ≤ imageSpan) (even : N % 2 = 0) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor N (writeDispatchView keep a P size) (storeView initial W)
      (N + 8) (writeArgView keep a P size) (storeView initial W) A 4 [] := by
  obtain ⟨allowed, run⟩ := writeArgsExact (base := base) hf h0 h1 h2 h3 fit even
  exact ⟨_, allowed, run⟩

theorem writeArgsVarExact (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (spc P + 0x10).toNat % 8 = 0) (hw : anchor.canWrite (spc P + 0x10) 8 = true)
    (hq : Qf (.write (spc P + 0x10) .double)) :
    (∀ x ∈ writeArgsVarTrace base P, Qf x) ∧ Run base anchor 0x2002 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
      0x200e (writeArgView keep a P size) (storeView initial (writeVarW a P)) (writeArgsVarTrace base P) 6 [] := by
  let R := writeDispatchView keep a P size
  let M := storeView initial (callStartW a P)
  let M' := storeView initial (writeVarW a P)
  have b := li (base := base) (m0 := anchor) (M := M) (R := R) at_1c2 (by imgS) (by decide) (by decide)
  have wr := sd (base := base) (m0 := anchor) (M := M) (M' := M') (R := Function.update R 30 (some 2))
    at_1c4 (by imgS) (by decide) (vb := spc P) (vr := 2) rfl rfl ha hw
    (fun _ hn => storeView_next hn)
  obtain ⟨hA, args⟩ := writeArgsExact (base := base) (anchor := anchor) (initial := initial) (a := a) (P := P)
    (size := size) (W := writeVarW a P) hf at_1c6 at_1c8 at_1ca at_1cc (by imgS) (by decide)
  have pre := (b.trans wr).mono (fun _ _ h => h) (fun _ h => h) (fun r w h => drop30 r w 2 h) (fun _ h => h)
  refine ⟨?_, pre.trans args⟩
  intro x hx
  simp only [writeArgsVarTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl) | hx
  · exact hf _ _
  · exact hf _ _
  · exact hq
  · exact hA _ hx

theorem writeArgsVar (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (spc P + 0x10).toNat % 8 = 0) (hw : anchor.canWrite (spc P + 0x10) 8 = true)
    (hq : Qf (.write (spc P + 0x10) .double)) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x2002 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
      0x200e (writeArgView keep a P size) (storeView initial (writeVarW a P)) A 6 [] := by
  obtain ⟨allowed, run⟩ := writeArgsVarExact (base := base) hf ha hw hq
  exact ⟨_, allowed, run⟩

theorem writeArgsFixedExact (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (spc P + 0x10).toNat % 8 = 0) (hw : anchor.canWrite (spc P + 0x10) 8 = true)
    (hq : Qf (.write (spc P + 0x10) .double))
    (ha' : (spc P + 0x28).toNat % 8 = 0) (hw' : anchor.canWrite (spc P + 0x28) 8 = true)
    (hq' : Qf (.write (spc P + 0x28) .double))
    (haM : (ofN (ndP a P) + 0x20).toNat % 8 = 0)
    (hrM : anchor.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (hvM : (writes initial (callStartW a P ++ [(spc P + 0x10, 0)])).read64 (ofN (ndP a P) + 0x20) = ofN P.nMem)
    (hqM : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    (∀ x ∈ writeArgsFixedTrace base a P, Qf x) ∧ Run base anchor 0x1fe4 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
      0x1ff6 (writeArgView keep a P size) (storeView initial (writeFixedW a P)) (writeArgsFixedTrace base a P) 8 [] := by
  let R := writeDispatchView keep a P size
  let W := callStartW a P ++ [(spc P + 0x10, 0)]
  let M := storeView initial W
  let M' := storeView initial (writeFixedW a P)
  have wr := sdZ (base := base) (m0 := anchor) (M := storeView initial (callStartW a P)) (M' := M) (R := R)
    at_1a4 (by imgS) (by decide) (vb := spc P) rfl ha hw
    (fun _ hn => storeView_next hn)
  have rd := ld (base := base) (m0 := anchor) (M := M) (R := R) at_1a6 (by imgS) (by decide) (by decide)
    (vb := ofN (ndP a P)) (val := ofN P.nMem) rfl haM hrM
    (fun m hm => by change m = _ at hm; rw [hm]; exact hvM)
  have add' := add (base := base) (m0 := anchor) (M := M) (R := Function.update R 30 (some (ofN P.nMem)))
    at_1aa (by imgS) (by decide) (by decide) (vx := ofN P.nMem) (vy := ofN a.value) rfl rfl
    (val := ofN (P.nMem + a.value)) (by rw [BitVec.ofNat_add])
  have wEq : W ++ [(spc P + 0x28, ofN (P.nMem + a.value))] = writeFixedW a P := by
    unfold W writeFixedW
    rw [List.append_assoc]
    rfl
  have wr' := sd (base := base) (m0 := anchor) (M := M) (M' := M')
    (R := Function.update (Function.update R 30 (some (ofN P.nMem))) 30 (some (ofN (P.nMem + a.value))))
    at_1ac (by imgS) (by decide) (vb := spc P) (vr := ofN (P.nMem + a.value)) rfl rfl ha' hw'
    (fun _ hn => by
      have h := storeView_next (W := W) (p := spc P + 0x28) (v := ofN (P.nMem + a.value)) hn
      rw [wEq] at h
      exact h)
  obtain ⟨hA, args⟩ := writeArgsExact (base := base) (anchor := anchor) (initial := initial) (a := a) (P := P)
    (size := size) (W := writeFixedW a P) hf at_1ae at_1b0 at_1b2 at_1b4 (by imgS) (by decide)
  have pre := (((wr.trans rd).trans add').trans wr').mono (fun _ _ h => h) (fun _ h => h)
    (fun r w h => drop30Twice r w _ _ h) (fun _ h => h)
  refine ⟨?_, pre.trans args⟩
  intro x hx
  simp only [writeArgsFixedTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
  · exact hf _ _
  · exact hq
  · exact hf _ _
  · exact hqM
  · exact hf _ _
  · exact hf _ _
  · exact hq'
  · exact hA _ hx

theorem writeArgsFixed (hf : ∀ ad k, Qf (.fetch ad k))
    (ha : (spc P + 0x10).toNat % 8 = 0) (hw : anchor.canWrite (spc P + 0x10) 8 = true)
    (hq : Qf (.write (spc P + 0x10) .double))
    (ha' : (spc P + 0x28).toNat % 8 = 0) (hw' : anchor.canWrite (spc P + 0x28) 8 = true)
    (hq' : Qf (.write (spc P + 0x28) .double))
    (haM : (ofN (ndP a P) + 0x20).toNat % 8 = 0)
    (hrM : anchor.canRead (ofN (ndP a P) + 0x20) 8 = true)
    (hvM : (writes initial (callStartW a P ++ [(spc P + 0x10, 0)])).read64 (ofN (ndP a P) + 0x20) = ofN P.nMem)
    (hqM : Qf (.read (ofN (ndP a P) + 0x20) .double)) :
    ∃ A, (∀ x ∈ A, Qf x) ∧ Run base anchor 0x1fe4 (writeDispatchView keep a P size) (storeView initial (callStartW a P))
      0x1ff6 (writeArgView keep a P size) (storeView initial (writeFixedW a P)) A 8 [] := by
  obtain ⟨allowed, run⟩ := writeArgsFixedExact (base := base) hf ha hw hq ha' hw' hq' haM hrM hvM hqM
  exact ⟨_, allowed, run⟩

end

end Ssz.RISCV64.ssz_deserialize
