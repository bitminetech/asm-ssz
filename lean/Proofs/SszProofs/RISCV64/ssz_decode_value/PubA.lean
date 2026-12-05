import SszProofs.RISCV64.ssz_decode_value.PubACount
import SszProofs.Reference.FrameContractCodec

/-! The agreement of two calls (P0): the numbers, the records and the case conditions of two calls
whose memories agree on `pubRead` are equal.

`nums_pub` is `DecodeValueFrame.nums_frame` for the narrow set `pubRead` (descriptor bytes, the first
32 bytes of the `Ctx`, the slot, the cursor): the numbers the code reads are the same. The
walk results (`inner` and the label verdicts) are equal under agreement by the reference
statement `InnerAgree` (a named hypothesis, `Agree2.inner` and its consequences). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.Frame

/-- The numbers a call reads, the same in `m'` when `m'` agrees with `m` on `pubRead m a`. -/
theorem nums_pub {m m' : Bytes} {a : Args} (he : entry m a) (ha : ∀ p, pubReadTop m a p → m' p = m p) :
    DescSame (D m a) (D m' a) ∧ nodeIndex m' a = nodeIndex m a ∧ slotRef m' a = slotRef m a ∧
      scope m' a = scope m a ∧ pos m' a = pos m a ∧ ((slotRef m a).form = formPlace → next m' a = next m a) ∧ endAddr m' a = endAddr m a ∧
      writes m' a = writes m a := by
  have hx := he.1
  have hsf := he.2.2.2.1
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have hcx : a.ctx + 64 ≤ 2 ^ 64 := hx.2.2.1
  have hS := descSame_of_agree hx.1 (fun p hp => ha p (Or.inl hp))
  have hs := sameBytes_of_agree (m := m) (m' := m') (fun p hp => ha p (Or.inr (Or.inr (Or.inl hp)))) hsf
  have hc : SameBytes m m' a.cursor 8 := sameBytes_of_agree (m := m) (m' := m') (fun p hp => ha p (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))) (by omega)
  have hxb := sameBytes_of_agree (m := m) (m' := m') (fun p hp => ha p (Or.inr (Or.inl hp))) (by omega)
  refine ⟨hS, nodeIndex_same hS a.node, slotAt_same (sb_sub hs (Nat.le_refl _) (by omega)), u64_in hs 24 (by omega),
    u64At_same hc, ?_, u64_in hxb 24 (by omega), ?_⟩
  · intro hp
    exact u64At_same (sameBytes_of_agree
      (fun p h => ha p (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hp, h⟩)))))) (by omega))
  · unfold writes
    rw [show ctxWrite m' a.ctx = ctxWrite m a.ctx from u64_in hxb 16 (by omega)]

/-- `pubRead` is the same predicate at the agreeing memory. -/
theorem pubRead_same {m m' : Bytes} {a : Args} (he : entry m a) (ha : ∀ p, pubReadTop m a p → m' p = m p)
    (p : Crypto.Baseline.Address) : pubReadTop m' a p ↔ pubReadTop m a p := by
  obtain ⟨hS, -, hsl, -, hp, -, hen, -⟩ := nums_pub he ha
  have hz : (descriptorAt m' a.desc).size = (descriptorAt m a.desc).size := hS.size
  unfold pubReadTop
  rw [hz, hsl, hp, hen]

/-- Agreement is symmetric on `pubRead`. -/
theorem agree_symm {m m' : Bytes} {a : Args} (he : entry m a) (ha : ∀ p, pubReadTop m a p → m' p = m p) :
    ∀ p, pubReadTop m' a p → m p = m' p := fun p hp => (ha p ((pubRead_same he ha p).mp hp)).symm

section
variable {C₁ C₂ : Call}

/-- The numbers of two agreeing calls. -/
theorem Agree2.nums (g : Good C₁) (h : Agree2 C₁ C₂) :
    DescSame (D C₁.m C₁.a) (D C₂.m C₁.a) ∧ nodeIndex C₂.m C₁.a = nodeIndex C₁.m C₁.a ∧
      slotRef C₂.m C₁.a = slotRef C₁.m C₁.a ∧ scope C₂.m C₁.a = scope C₁.m C₁.a ∧
      pos C₂.m C₁.a = pos C₁.m C₁.a ∧ ((Ssz.RISCV64.ssz_decode_value.sl C₁).form = formPlace → next C₂.m C₁.a = next C₁.m C₁.a) ∧
      endAddr C₂.m C₁.a = endAddr C₁.m C₁.a ∧ writes C₂.m C₁.a = writes C₁.m C₁.a :=
  nums_pub g.ent h.mem

theorem Agree2.sl (g : Good C₁) (h : Agree2 C₁ C₂) : Ssz.RISCV64.ssz_decode_value.sl C₂ = Ssz.RISCV64.ssz_decode_value.sl C₁ := by
  unfold Ssz.RISCV64.ssz_decode_value.sl; rw [h.a]; exact (Agree2.nums g h).2.2.1

theorem Agree2.nd (g : Good C₁) (h : Agree2 C₁ C₂) : nd C₂ = nd C₁ := by
  obtain ⟨hS, hi, -⟩ := Agree2.nums g h
  unfold Ssz.RISCV64.ssz_decode_value.nd; rw [h.a, nodeIndex_room, hi]
  exact nodeRec_same hS g.node_eq.2

theorem Agree2.st0 (g : Good C₁) (h : Agree2 C₁ C₂) (hp : (Ssz.RISCV64.ssz_decode_value.sl C₁).form = formPlace) : Ssz.RISCV64.ssz_decode_value.st0 C₂ = Ssz.RISCV64.ssz_decode_value.st0 C₁ := by
  obtain ⟨-, -, -, -, hpos, hn, -⟩ := Agree2.nums g h
  unfold Ssz.RISCV64.ssz_decode_value.st0; rw [h.a, pos_room, next_room, hpos, hn hp]

theorem Agree2.stA (g : Good C₁) (h : Agree2 C₁ C₂) : stA C₂ = stA C₁ := by
  unfold Ssz.RISCV64.ssz_decode_value.stA
  rw [Agree2.sl g h, Agree2.nd g h]
  by_cases hp : (Ssz.RISCV64.ssz_decode_value.sl C₁).form = formPlace
  · rw [Agree2.st0 g h hp]
  · rw [if_pos hp, if_pos hp]
    have hpos := (Agree2.nums g h).2.2.2.2.1
    unfold Ssz.RISCV64.ssz_decode_value.st0
    rw [h.a, pos_room, hpos]

theorem Agree2.rA (g : Good C₁) (h : Agree2 C₁ C₂) : rA C₂ = rA C₁ := by
  unfold Ssz.RISCV64.ssz_decode_value.rA; rw [Agree2.sl g h]

theorem Agree2.bA (g : Good C₁) (h : Agree2 C₁ C₂) : bA C₂ = bA C₁ := by
  unfold Ssz.RISCV64.ssz_decode_value.bA; rw [Agree2.sl g h]

theorem Agree2.scope (g : Good C₁) (h : Agree2 C₁ C₂) : scope C₂.m C₂.a = scope C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.2.2.1

theorem Agree2.endAddr (g : Good C₁) (h : Agree2 C₁ C₂) : endAddr C₂.m C₂.a = endAddr C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.2.2.2.2.2.1

theorem Agree2.writes (g : Good C₁) (h : Agree2 C₁ C₂) : writes C₂.m C₂.a = writes C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.2.2.2.2.2.2

theorem Agree2.pos (g : Good C₁) (h : Agree2 C₁ C₂) : pos C₂.m C₂.a = pos C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.2.2.2.1

theorem Agree2.st0_pos (g : Good C₁) (h : Agree2 C₁ C₂) :
    (Ssz.RISCV64.ssz_decode_value.st0 C₂).pos = (Ssz.RISCV64.ssz_decode_value.st0 C₁).pos := Agree2.pos g h

theorem Agree2.next (g : Good C₁) (h : Agree2 C₁ C₂) (hp : (Ssz.RISCV64.ssz_decode_value.sl C₁).form = formPlace) : next C₂.m C₂.a = next C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.2.2.2.2.1 hp

theorem Agree2.nodeIndex (g : Good C₁) (h : Agree2 C₁ C₂) : nodeIndex C₂.m C₂.a = nodeIndex C₁.m C₁.a := by
  rw [h.a]; exact (Agree2.nums g h).2.1

theorem Agree2.isLeaf (g : Good C₁) (h : Agree2 C₁ C₂) : IsLeaf C₂ ↔ IsLeaf C₁ := by
  unfold IsLeaf; rw [Agree2.sl g h, Agree2.nd g h]

theorem Agree2.is20 (g : Good C₁) (h : Agree2 C₁ C₂) : Is20 C₂ ↔ Is20 C₁ := by
  unfold Is20; rw [Agree2.sl g h, Agree2.nd g h]

theorem Agree2.is30 (g : Good C₁) (h : Agree2 C₁ C₂) : Is30 C₂ ↔ Is30 C₁ := by
  unfold Is30; rw [Agree2.sl g h, Agree2.nd g h]

theorem Agree2.is40 (g : Good C₁) (h : Agree2 C₁ C₂) : Is40 C₂ ↔ Is40 C₁ := by
  unfold Is40; rw [Agree2.sl g h, Agree2.nd g h]

end

end Ssz.RISCV64.ssz_decode_value.Pub
