import SszProofs.RISCV64.ssz_deserialize.WriteControls

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable (g : Good base e m a P) (C : CallFacts e m a P)
include g C

omit g C in
/-- Every slot word lies at the corresponding offset of the validated caller frame. -/
theorem frameWord_nat {k : Nat} (hk : k ≤ 40) : spc P + ofN k = ofN (slN P + k) := by
  rw [BitVec.ofNat_add, spc_nat]

omit g C in
theorem frameWord_sub {k : Nat} (hk : k ≤ 40) : spc P + ofN k = P.sp - ofN (160 - k) := by
  unfold spc
  rw [show ofN (160 - k) = ofN 160 - ofN k from by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_of (by omega), BitVec.toNat_sub, toNat_of (by decide : 160 < 2 ^ 64), toNat_of (by omega)]
    rw [Nat.add_comm (2 ^ 64 - k), show 160 + (2 ^ 64 - k) = 160 - k + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  bv_omega

omit g in
theorem writeWordApart_frame {k k' : Nat} (hk : k ≤ 40) (hk' : k' ≤ 40)
    (sep : k + 8 ≤ k' ∨ k' + 8 ≤ k) :
    ∀ i < 8, 8 ≤ (spc P + ofN k + ofN i - (spc P + ofN k')).toNat := by
  rw [frameWord_sub hk, frameWord_sub hk']
  exact ap_kk (by have := spBig C; omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem writeWordApart_context {k : Nat} (hk : k = 16 ∨ k = 24) {j : Nat} (hj : j ≤ 40) :
    ∀ i < 8, 8 ≤ (ofN (a.scratch + 96) + ofN k + ofN i - (spc P + ofN j)).toNat := by
  rw [← BitVec.ofNat_add, frameWord_sub hj]
  refine ap_sk (spBig C) (by omega) (by omega) (fun i hi => ?_)
  have h := nsj C (j1 := 96 + k) (by omega) i hi
  simpa only [Nat.add_assoc] using h

omit g in
/-- An earlier context word is apart from the other written context word. -/
theorem writeWordApart_ctx :
    ∀ i < 8, 8 ≤ (ofN (a.scratch + 96) + ofN 16 + ofN i - (ofN (a.scratch + 96) + ofN 24)).toNat := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact ap_ss (j1 := 112) (j2 := 120) (scF C) (by decide) (by decide) (by decide)

end

/-- The context and slot words expressly written in both paths. -/
def WriteWords (m : Bytes) (a : Args) (P : Pub) (size : Nat) : Prop :=
  ctxWrite m (a.scratch + 96) = 1 ∧ ctxEnd m (a.scratch + 96) = stP a P + cntP P ∧
  slotP m (slN P) = a.value ∧ slotB m (slN P) = a.value ∧
  slotScope m (slN P) = cntP P ∧ HoldsU64 m (slN P + 32) (stP a P) ∧
  (P.nSsz = 0 → slotForm m (slN P) = 2) ∧
  (P.nSsz ≠ 0 → slotForm m (slN P) = 0 ∧ u64At m (slN P + 40) = a.value + size)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable {tail : List (Addr × Addr)}
include g C

private theorem commonWordSuffix {k : Nat} (hk : k ∈ [0, 8, 24, 32])
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    ∀ w ∈ tail, ∀ i < 8, 8 ≤ (spc P + ofN k + ofN i - w.1).toNat := by
  intro w hw
  obtain ⟨j, hj, ha⟩ := tailOK w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hj
  rw [ha]
  exact writeWordApart_frame C (by omega) (by omega) (by omega)

private theorem ctxWriteWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (ofN (a.scratch + 96) + ofN 16) = 1 := by
  apply Ssz.RISCV64.Mem.writes_read64_at init [] ([(ofN (a.scratch + 96) + ofN 24, ofN (stP a P + cntP P)), (spc P + ofN 32, ofN (stP a P)), (spc P + ofN 0, ofN a.value), (spc P + ofN 8, ofN a.value), (spc P + ofN 24, ofN (cntP P))] ++ tail)
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact writeWordApart_ctx C
    · exact writeWordApart_context (g := g) C (k := 16) (by simp) (j := 32) (by decide)
    · exact writeWordApart_context (g := g) C (k := 16) (by simp) (j := 0) (by decide)
    · exact writeWordApart_context (g := g) C (k := 16) (by simp) (j := 8) (by decide)
    · exact writeWordApart_context (g := g) C (k := 16) (by simp) (j := 24) (by decide)
  · obtain ⟨k, hk, ha⟩ := tailOK w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [ha]
    exact writeWordApart_context (g := g) C (k := 16) (by simp) (by omega)

private theorem ctxEndWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (ofN (a.scratch + 96) + ofN 24) = ofN (stP a P + cntP P) := by
  apply Ssz.RISCV64.Mem.writes_read64_at init [(ofN (a.scratch + 96) + ofN 16, 1)] ([(spc P + ofN 32, ofN (stP a P)), (spc P + ofN 0, ofN a.value), (spc P + ofN 8, ofN a.value), (spc P + ofN 24, ofN (cntP P))] ++ tail)
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact writeWordApart_context (g := g) C (k := 24) (by simp) (j := 32) (by decide)
    · exact writeWordApart_context (g := g) C (k := 24) (by simp) (j := 0) (by decide)
    · exact writeWordApart_context (g := g) C (k := 24) (by simp) (j := 8) (by decide)
    · exact writeWordApart_context (g := g) C (k := 24) (by simp) (j := 24) (by decide)
  · obtain ⟨k, hk, ha⟩ := tailOK w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [ha]
    exact writeWordApart_context (g := g) C (k := 24) (by simp) (by omega)

private theorem positionWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (spc P + ofN 32) = ofN (stP a P) := by
  apply Ssz.RISCV64.Mem.writes_read64_at init [(ofN (a.scratch + 96) + ofN 16, 1), (ofN (a.scratch + 96) + ofN 24, ofN (stP a P + cntP P))] ([(spc P + ofN 0, ofN a.value), (spc P + ofN 8, ofN a.value), (spc P + ofN 24, ofN (cntP P))] ++ tail)
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact writeWordApart_frame C (k := 32) (k' := 0) (by decide) (by decide) (by decide)
    · exact writeWordApart_frame C (k := 32) (k' := 8) (by decide) (by decide) (by decide)
    · exact writeWordApart_frame C (k := 32) (k' := 24) (by decide) (by decide) (by decide)
  · exact commonWordSuffix (g := g) C (k := 32) (by simp) tailOK w h

private theorem pointerWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (spc P + ofN 0) = ofN a.value := by
  apply Ssz.RISCV64.Mem.writes_read64_at init [(ofN (a.scratch + 96) + ofN 16, 1), (ofN (a.scratch + 96) + ofN 24, ofN (stP a P + cntP P)), (spc P + ofN 32, ofN (stP a P))] ([(spc P + ofN 8, ofN a.value), (spc P + ofN 24, ofN (cntP P))] ++ tail)
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact writeWordApart_frame C (k := 0) (k' := 8) (by decide) (by decide) (by decide)
    · exact writeWordApart_frame C (k := 0) (k' := 24) (by decide) (by decide) (by decide)
  · exact commonWordSuffix (g := g) C (k := 0) (by simp) tailOK w h

private theorem baseWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (spc P + ofN 8) = ofN a.value := by
  apply Ssz.RISCV64.Mem.writes_read64_at init [(ofN (a.scratch + 96) + ofN 16, 1), (ofN (a.scratch + 96) + ofN 24, ofN (stP a P + cntP P)), (spc P + ofN 32, ofN (stP a P)), (spc P + ofN 0, ofN a.value)] ([(spc P + ofN 24, ofN (cntP P))] ++ tail)
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact writeWordApart_frame C (k := 8) (k' := 24) (by decide) (by decide) (by decide)
  · exact commonWordSuffix (g := g) C (k := 8) (by simp) tailOK w h

private theorem scopeWord (init : Memory)
    (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    (writes init (callStartW a P ++ tail)).read64 (spc P + ofN 24) = ofN (cntP P) := by
  let priorStores := [(ofN (a.scratch + 96) + ofN 16, 1), (ofN (a.scratch + 96) + ofN 24, ofN (stP a P + cntP P)),
    (spc P + ofN 32, ofN (stP a P)), (spc P + ofN 0, ofN a.value), (spc P + ofN 8, ofN a.value)]
  have he : callStartW a P ++ tail = priorStores ++ (spc P + ofN 24, ofN (cntP P)) :: tail := rfl
  rw [he]
  exact Ssz.RISCV64.Mem.writes_read64_at init priorStores tail _ _
    (commonWordSuffix (g := g) C (k := 24) (by simp) tailOK)


theorem commonWriteWords (init : Memory) (tailOK : ∀ w ∈ tail, ∃ j ∈ [16, 40], w.1 = spc P + ofN j) :
    let mc := writeMemory init (callStartW a P ++ tail)
    ctxWrite mc (a.scratch + 96) = 1 ∧ ctxEnd mc (a.scratch + 96) = stP a P + cntP P ∧
    slotP mc (slN P) = a.value ∧ slotB mc (slN P) = a.value ∧
    slotScope mc (slN P) = cntP P ∧ HoldsU64 mc (slN P + 32) (stP a P) := by
  dsimp only
  have v64 : a.value < 2 ^ 64 := by have := g.ent.2.2.2.2.2.1; omega
  have en64 := hcs_of g
  have pos64 : stP a P < 2 ^ 64 := by omega
  have count64 : cntP P < 2 ^ 64 := by omega
  have link (x : Nat) : u64At (writeMemory init (callStartW a P ++ tail)) x =
      ((writes init (callStartW a P ++ tail)).read64 (ofN x)).toNat :=
    ContractBridge.u64At_read64 _ _ (fun _ => rfl) x
  refine ⟨?_, ?_, ?_, ?_, ?_, pos64, ?_⟩
  · unfold ctxWrite
    rw [link, BitVec.ofNat_add, ctxWriteWord g C init tailOK]
    rfl
  · unfold ctxEnd
    rw [link, BitVec.ofNat_add, ctxEndWord g C init tailOK, toNat_of en64]
  · unfold slotP
    rw [link, spc_nat P]
    have h := pointerWord g C init tailOK
    change (writes init (callStartW a P ++ tail)).read64 (spc P + (0 : Addr)) = ofN a.value at h
    rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero] at h
    rw [h, toNat_of v64]
  · unfold slotB
    rw [link, ← frameWord_nat (P := P) (by decide : 8 ≤ 40), baseWord g C init tailOK, toNat_of v64]
  · unfold slotScope
    rw [link, ← frameWord_nat (P := P) (by decide : 24 ≤ 40), scopeWord g C init tailOK, toNat_of count64]
  · rw [link, ← frameWord_nat (P := P) (by decide : 32 ≤ 40), positionWord g C init tailOK, toNat_of pos64]


private theorem fixedFormWord (init : Memory) : (writes init (writeFixedW a P)).read64 (spc P + ofN 16) = 0 :=
  Ssz.RISCV64.Mem.writes_read64_at init (callStartW a P) [(spc P + 0x28, ofN (P.nMem + a.value))]
    _ _ (fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact writeWordApart_frame C (k := 16) (k' := 40) (by decide) (by decide) (by decide))

omit g C in
private theorem fixedNextWord (init : Memory) : (writes init (writeFixedW a P)).read64 (spc P + ofN 40) =
    ofN (P.nMem + a.value) := by
  let old := callStartW a P ++ [(spc P + 0x10, (0 : Addr))]
  let dst := spc P + ofN 40
  let val := ofN (P.nMem + a.value)
  have sep : writeFixedW a P = old ++ [(dst, val)] :=
    (List.append_assoc (callStartW a P) [(spc P + 0x10, (0 : Addr))] [(dst, val)]).symm
  calc
    _ = (writes init (old ++ [(dst, val)])).read64 dst := congrArg (fun l => (writes init l).read64 dst) sep
    _ = ((writes init old).write64 dst val).read64 dst :=
      congrArg (fun mem => mem.read64 dst) (Ssz.RISCV64.Mem.writes_snoc init old dst val)
    _ = _ := Ssz.RISCV64.Bytes.read64_write64 (writes init old) dst val

theorem writeFixedWords (init : Memory) {size : Nat} (hf : P.nSsz ≠ 0)
    (hs : size = P.nMem) (hfit : a.value + size < 2 ^ 64) :
    WriteWords (writeMemory init (writeFixedW a P)) a P size := by
  let W : List (Addr × Addr) := [(spc P + 0x10, 0), (spc P + 0x28, ofN (P.nMem + a.value))]
  have wt : ∀ w ∈ W, ∃ j ∈ [16, 40], w.1 = spc P + ofN j := by
    intro w hw
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨16, by simp, rfl⟩
    · exact ⟨40, by simp, rfl⟩
  obtain ⟨mode, en, pp, pb, sc, pos⟩ := commonWriteWords (tail := W) g C init wt
  refine ⟨mode, en, pp, pb, sc, pos, fun hz => absurd hz hf, fun _ => ?_⟩
  have form := fixedFormWord g C init
  have next := fixedNextWord (a := a) (P := P) init
  unfold slotForm
  rw [ContractBridge.u64At_read64 _ (writes init (writeFixedW a P)) (fun _ => rfl),
    ← frameWord_nat (P := P) (by decide : 16 ≤ 40), form,
    ContractBridge.u64At_read64 _ (writes init (writeFixedW a P)) (fun _ => rfl),
    ← frameWord_nat (P := P) (by decide : 40 ≤ 40), next, ← hs, Nat.add_comm size a.value, toNat_of hfit]
  exact ⟨rfl, rfl⟩

theorem writeVariableWords (init : Memory) {size : Nat} (hf : P.nSsz = 0) :
    WriteWords (writeMemory init (writeVarW a P)) a P size := by
  let W : List (Addr × Addr) := [(spc P + 0x10, 2)]
  have wt : ∀ w ∈ W, ∃ j ∈ [16, 40], w.1 = spc P + ofN j := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨16, by simp, rfl⟩
  obtain ⟨mode, en, pp, pb, sc, pos⟩ := commonWriteWords (tail := W) g C init wt
  refine ⟨mode, en, pp, pb, sc, pos, fun _ => ?_, fun hn => absurd hf hn⟩
  have h : (writes init (writeVarW a P)).read64 (spc P + ofN 16) = 2 :=
    Ssz.RISCV64.Mem.writes_read64_at init (callStartW a P) [] _ _ (fun w hw => by cases hw)
  unfold slotForm
  rw [ContractBridge.u64At_read64 _ (writes init (writeVarW a P)) (fun _ => rfl),
    ← frameWord_nat (P := P) (by decide : 16 ≤ 40), h]
  rfl


end

end Ssz.RISCV64.ssz_deserialize
