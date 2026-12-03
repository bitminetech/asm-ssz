import SszProofs.Reference.CallSiteDecodeFacts
import SszProofs.Reference.CallSiteBounds

/-!
Call-site lemmas, decode part 11: recursion bounds of `ssz_decode_value`.

Frames (asm/core/*/ssz.s; the convention of `CallSiteBounds`: the `ENTER` frame and, on
x86-64, the return address):
- `ssz_decode_value`, `ENTER 96` (ARM64, RISC-V) or `ENTER 112` (x86-64): 192, 192, 176 bytes.
- `ssz_deserialize`, `ssz_deserialize_size`, `ENTER 64`: 160, 160, 128 bytes.

A call of node `i` with `ℓ` levels of nested types (`levelsOf`) and slot `s` uses
`frames ℓ e` frames of `ssz_decode_value`, where `e = extra D i s` is 1 for a
variable-size container in place (label 30 calls the same node again as a nested value)
and 0 else: `frames ℓ e = max (2ℓ − 2) 1 + e`. Every child call (`DecCall`) has fewer
frames: `call_frames` (own frame plus the child's at most the caller's), from
`call_levels` and `cont_levels` (a container has at least two levels: its field list is
not empty). So `frames` is also the measure of the recursion (`decRank`).

Stack: `decStack isa ℓ e = frames ℓ e × dvFrame isa`.
- From the L2 entries (`DE_TOP`): the root call has `e = 0` (a fixed-size root in place,
  or a variable-size root at `SSZ_FORM_TOP`) and at most 12 levels, so at most 22 frames:
  `l2Frame + 22 × dvFrame` = 4384 (ARM64), 4000 (x86-64), 4384 (RISC-V), exactly
  `L2.deserializeStack` (`top_stack`).
- The contract of `ssz_decode_value` takes `DecodeValue.decodeStack` (24 frames: 4224 on
  x86-64, 4608 on ARM64 and RISC-V; serialization.md, Limits). Every entry fits, the worst
  (a variable-size container in place with 12 levels, 23 frames: 4048, 4416) included
  (`dv_stack`, `dv_stack_spec`).
-/

namespace Ssz.Proofs.Reference.CallSite.DecodeBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.EncodeLevels Ssz.Proofs.Reference.CallSite.DecodeRel

/-- The frame of `ssz_decode_value`. -/
def dvFrame : Isa → Nat
  | .x86_64 => 176
  | .arm64 => 192
  | .riscv64 => 192

/-- The frame of `ssz_deserialize` and `ssz_deserialize_size`. -/
def l2Frame : Isa → Nat
  | .x86_64 => 128
  | .arm64 => 160
  | .riscv64 => 160

/-- 1 for a variable-size container in place, else 0. -/
def extra (D : Descriptor) (i : Nat) (s : SlotRef) : Nat :=
  if s.form = formPlace ∧ (nodeRec D i).sszSize = 0 ∧ (nodeRec D i).kind = kindContainer then 1 else 0

/-- The frames of a call with `l` levels. -/
def frames (l e : Nat) : Nat := max (2 * l - 2) 1 + e

def decStack (isa : Isa) (l e : Nat) : Nat := frames l e * dvFrame isa

/-- The measure of a call. -/
def decRank (D : Descriptor) (i : Nat) (s : SlotRef) : Nat := frames (levelsOf D i) (extra D i s)

theorem frames_self (l : Nat) : 1 + frames l 0 ≤ frames l 1 := by unfold frames; omega

theorem frames_down {l l' e e' : Nat} (hl : l' + 1 ≤ l) (h1 : 1 ≤ l') (h2 : 2 ≤ l' ∨ e' = 0) (he : e' ≤ 1) :
    1 + frames l' e' ≤ frames l e := by
  unfold frames
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem levels_pos (hN : MerkleSeq.AllValid D) {k : Nat} (hk : k < D.nodesCount) : 1 ≤ levelsOf D k := by
  obtain ⟨_, y, _, hy, _⟩ := hN k hk
  unfold levelsOf
  rw [hy]; exact Bounds.info_levels_pos _ _ _ _ hy

/-- A container node has at least two levels: its field list is not empty. -/
theorem cont_levels (hN : MerkleSeq.AllValid D) {j : Nat} (hj : j < D.nodesCount)
    (hk : (nodeRec D j).kind = kindContainer) : 2 ≤ levelsOf D j := by
  have hn := node_of_lt hj
  obtain ⟨fs, hfs, hne, hrec, _⟩ := EncodeComposes.container_facts D hN j _ hn hk
  obtain ⟨f, rest, rfl⟩ : ∃ f rest, fs = f :: rest := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons f rest => exact ⟨f, rest, rfl⟩
  have hf : f ∈ fieldRecs D (nodeRec D j) := by rw [EncodeComposes.fieldRecs_eq D _ _ hfs]; simp
  have h1 := field_levels_lt D hN j _ hn hk f hf
  obtain ⟨c, hc, _⟩ := hrec 0 (by simp)
  have h2 := levels_pos hN (MerkleReaders.node_lt hc)
  simp only [List.getElem_cons_zero] at h2
  omega

/-- Every child call has fewer frames than its caller: own frame plus the child's at most
the caller's. -/
theorem call_frames {m : Memory} {e pos0 F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (hN : MerkleSeq.AllValid D) (hp : CallOk D e pos0 (F + 1) i s scope st) {j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (h : DecCall D m e F i s scope st j t sc st') (hj : j < D.nodesCount) :
    1 + decRank D j t ≤ decRank D i s := by
  unfold decRank
  rcases call_levels hN hp h with ⟨rfl, hpl, hs, hk, ht⟩ | hl
  · have e1 : extra D j s = 1 := by unfold extra; rw [if_pos ⟨hpl, hs, hk⟩]
    have e0 : extra D j t = 0 := by
      unfold extra; rw [if_neg]; intro h'; rw [ht] at h'; exact absurd h'.1 (by decide)
    rw [e1, e0]; exact frames_self _
  · apply frames_down hl (levels_pos hN hj)
    · unfold extra
      by_cases hx : t.form = formPlace ∧ (nodeRec D j).sszSize = 0 ∧ (nodeRec D j).kind = kindContainer
      · exact Or.inl (cont_levels hN hj hx.2.2)
      · rw [if_neg hx]; exact Or.inr rfl
    · unfold extra; split <;> omega

/-- The stack of a child call plus the caller's frame is at most the caller's stack. -/
theorem stack_call (isa : Isa) {l e l' e' : Nat} (h : 1 + frames l' e' ≤ frames l e) :
    dvFrame isa + decStack isa l' e' ≤ decStack isa l e := by
  unfold decStack
  have := Nat.mul_le_mul_right (dvFrame isa) h
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem decodeStack_eq (isa : Isa) : DecodeValue.decodeStack isa = 24 * dvFrame isa := by
  cases isa <;> rfl

/-- Every call with at most 12 levels fits the contract's bound. -/
theorem dv_stack (isa : Isa) {l e : Nat} (hl : l ≤ Builder.maxLevels) (he1 : e ≤ 1) :
    decStack isa l e ≤ DecodeValue.decodeStack isa := by
  rw [decodeStack_eq]
  unfold decStack frames
  have hm : Builder.maxLevels = 12 := rfl
  have hf : max (2 * l - 2) 1 + e ≤ 24 := by omega
  exact Nat.mul_le_mul_right _ hf

/-- The same for an entry of the contract, its stack as `stackBound` states it. -/
theorem dv_stack_spec (isa : Isa) {m : Memory} {a : DecodeValue.Args} (he : DecodeValue.entry m a) :
    decStack isa (levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a))
      (extra (DecodeValue.D m a) (DecodeValue.nodeIndex m a) (DecodeValue.slotRef m a)) ≤
      DecodeValue.spec.stackBound isa m a := by
  have hl := (dec_levels he).2
  exact dv_stack isa hl (by unfold extra; split <;> omega)

/-- From an L2 entry: its frame plus the root call's frames (`e = 0`, at most 12 levels)
is at most `L2.deserializeStack`, with equality at 12 levels. -/
theorem top_stack (isa : Isa) {l : Nat} (hl : l ≤ Builder.maxLevels) :
    l2Frame isa + decStack isa l 0 ≤ L2.deserializeStack isa := by
  unfold decStack frames
  have hm : Builder.maxLevels = 12 := rfl
  have hf : max (2 * l - 2) 1 + 0 ≤ 22 := by omega
  cases isa <;> simp only [dvFrame, l2Frame, L2.deserializeStack] <;> omega

theorem top_stack_exact (isa : Isa) : l2Frame isa + decStack isa Builder.maxLevels 0 = L2.deserializeStack isa := by
  cases isa <;> decide

end Ssz.Proofs.Reference.CallSite.DecodeBounds
