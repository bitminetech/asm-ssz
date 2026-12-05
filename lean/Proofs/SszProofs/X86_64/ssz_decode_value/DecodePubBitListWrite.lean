import SszProofs.X86_64.ssz_decode_value.DecodePubBitListWriteClear

/-! Both writing executions take the same BitList branches and access the same addresses. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 6500000

private theorem bit_write_plain {n : Nat} {i : Instr} (hi : i ∈ bitWriteCode n) : isCall i = false := by
  rw [bitWriteCode, List.mem_append] at hi
  rcases hi with left | right
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at left
    rcases left with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have eq := (List.mem_replicate.mp right).2
    subst i
    rfl

private theorem bit_write_delimiter {m : Bytes} {a : Args} {s : DState} : Nat.log2 (lastB m a s) < 8 := by
  by_cases z : lastB m a s = 0
  · simp [z]
  · exact (Nat.log2_lt z).2 (show lastB m a s < 2 ^ 8 from (byteAt m (s.pos + scope m a - 1)).toBitVec.isLt)

private theorem bit_finish_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (pos : s₂.pos = s₁.pos) (next : s₂.next = s₁.next) (last : lastB m₂ a s₂ = lastB m₁ a s₁)
    (data : bitData m₂ a s₂ = bitData m₁ a s₁)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (L₁ : BitStoreEnd e₁ m₁ a u₁ (bitWriteState m₁ a r b s₁) (Nat.log2 (lastB m₁ a s₁)) 778)
    (L₂ : BitStoreEnd e₂ m₂ a u₂ (bitWriteState m₂ a r b s₂) (Nat.log2 (lastB m₂ a s₂)) 778)
    (r8₁ : u₁.regs.get .r8 = nv s₁.next) (r8₂ : u₂.regs.get .r8 = nv s₂.next)
    (w50₁ : lw e₁ u₁ 0x50 = nv (bitData m₁ a s₁)) (w50₂ : lw e₂ u₂ 0x50 = nv (bitData m₂ a s₂))
    (step₁ : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a) (st0 m₁ a) =
      decFinish (slotRef m₁ a) (.ok (bsSt m₁ a r b s₁ (Nat.log2 (lastB m₁ a s₁)))))
    (step₂ : decStep (D m₂ a) m₂ (kid m₂ a) (endAddr m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (scope m₂ a) (st0 m₂ a) =
      decFinish (slotRef m₂ a) (.ok (bsSt m₂ a r b s₂ (Nat.log2 (lastB m₂ a s₂))))) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have d₁ : Nat.log2 (lastB m₁ a s₁) < 8 := bit_write_delimiter
  have d₂ : Nat.log2 (lastB m₂ a s₂) < 8 := bit_write_delimiter
  obtain ⟨t₁, v₁, P₁, C₁, R₁, M₁, I₁, A₁⟩ := delimiter_check h₁ L₁ (by omega)
  obtain ⟨t₂, v₂, P₂, C₂, R₂, M₂, I₂, A₂⟩ := delimiter_check h₂ L₂ (by omega)
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, sp]
  apply paired_prefix P₁ P₂ S
  by_cases z : Nat.log2 (lastB m₁ a s₁) = 0
  · exact round_same h₁ h₂ E (by simpa only [if_pos z] using C₁) (by simpa only [last, if_pos z] using C₂)
  · have nz₂ : Nat.log2 (lastB m₂ a s₂) ≠ 0 := by rwa [last]
    obtain ⟨x₁, w₁, Q₁, F₁, J₁, B₁⟩ := bit_clear_run h₁ (by simpa only [if_neg z] using C₁) z d₁
      (by rw [R₁, r8₁]) (by rw [lw, M₁]; exact w50₁) wr₁ step₁
    obtain ⟨x₂, w₂, Q₂, F₂, J₂, B₂⟩ := bit_clear_run h₂ (by simpa only [if_neg nz₂] using C₂) nz₂ d₂
      (by rw [R₂, r8₂]) (by rw [lw, M₂]; exact w50₂) wr₂ step₂
    have T : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [J₁] at B₁
        rw [J₂] at B₂
        rw [B₁, B₂, sp, next, data]
    exact paired_prefix Q₁ Q₂ T (round_same h₁ h₂ E F₁ (by simpa only [last] using F₂))

private theorem not_refused {m : Bytes} {a : Args} (he : entry m a) (wr : writes m a = true) {c : Nat}
    (bad : walk m a = .error c) : False := by
  rw [pa_meas_of_err he bad] at wr
  cases wr

/-- Write mode starts only after the reference walk has accepted the BitList. -/
theorem bit_list_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr₁ : writes m₁ a = true) (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (kind : (nd m₁ a).kind = kindBitList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 609) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 609) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have wr₂ : writes m₂ a = true := by rw [writes_iff, A.write]; exact (writes_iff _ _).mp wr₁
  have ndEq : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindBitList := by rwa [ndEq]
  have span₁ : ¬endAddr m₁ a < s₁.pos + scope m₁ a := fun x => not_refused h₁.entry wr₁ (step_bits_trunc at₁ kind x)
  have span₂ : ¬endAddr m₂ a < s₂.pos + scope m₂ a := by rwa [A.endAddr, pos, A.scope]
  have nz₁ : scope m₁ a ≠ 0 := fun x => not_refused h₁.entry wr₁ (step_bits_empty at₁ kind span₁ x)
  have nz₂ : scope m₂ a ≠ 0 := by rwa [A.scope]
  have pos₁ := (partAt_facts h₁.entry at₁).2.1
  have pos₂ := (partAt_facts h₂.entry at₂).2.1
  have last := last_byte_same A pos₁ pos₂ span₁ nz₁
  have last₁ : lastB m₁ a s₁ ≠ 0 := by
    intro z
    have bad := step_bits_zero at₁ kind span₁ nz₁ z
    split at bad <;> exact not_refused h₁.entry wr₁ bad
  have last₂ : lastB m₂ a s₂ ≠ 0 := by rwa [last]
  have sizeEq : bitLength m₂ a s₂ = bitLength m₁ a s₁ := by unfold bitLength; rw [last, A.scope]
  have dataEq : bitData m₂ a s₂ = bitData m₁ a s₁ := by unfold bitData; rw [sizeEq]
  have limit₁ : ¬(nd m₁ a).length < bitLength m₁ a s₁ := fun x =>
    not_refused h₁.entry wr₁ (step_bits_limit at₁ kind span₁ nz₁ last₁ x)
  have limit₂ : ¬(nd m₂ a).length < bitLength m₂ a s₂ := by rwa [ndEq, sizeEq]
  have step₁ := step_bits_ok at₁ kind span₁ nz₁ last₁ limit₁
  have step₂ := step_bits_ok at₂ kind₂ span₂ nz₂ last₂ limit₂
  have fit₁ : s₁.next + roundUp8 (bitData m₁ a s₁) < 2 ^ 64 := h₁.next_lt step₁
  have fit₂ : s₂.next + roundUp8 (bitData m₂ a s₂) < 2 ^ 64 := h₂.next_lt step₂
  have nextEq : s₂.next = s₁.next := by
    simpa only [Nat.mod_eq_of_lt (show s₂.next < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s₁.next < 2 ^ 64 by omega)] using next
  have code : SpanCode 609 .rdi 0x57e#64 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, i609_l, i613_l, i617_l,
      i620_l, i623_l, by rw [offset_eq]; rfl⟩
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, _, _, rsi₁, rsi₂, O⟩ :=
    part_span_same h₁ h₂ E A code pos at₁ at₂ L₁ L₂
  apply paired_prefix P₁ P₂ O
  have U₁ : PartLabel e₁ m₁ a v₁ r b s₁ 629 := by simpa only [if_neg span₁] using C₁
  have U₂ : PartLabel e₂ m₂ a v₂ r b s₂ 629 := by simpa only [if_neg span₁] using C₂
  obtain ⟨x₁, z₁, Q₁, _, V₁, i₁, a₁⟩ := scope_run h₁ U₁ rsi₁
  obtain ⟨x₂, z₂, Q₂, _, V₂, i₂, a₂⟩ := scope_run h₂ U₂ rsi₂
  have S : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂]
  apply paired_prefix Q₁ Q₂ S
  have B₁ : BitListLabel e₁ m₁ a z₁ r b s₁ 642 := by simpa only [if_neg nz₁] using V₁
  have B₂ : BitListLabel e₂ m₂ a z₂ r b s₂ 642 := by simpa only [if_neg nz₂] using V₂
  obtain ⟨y₁, f₁, R₁, ax₁, F₁, j₁, b₁⟩ := last_byte_run h₁ B₁ pos₁ span₁ nz₁
  obtain ⟨y₂, f₂, R₂, ax₂, F₂, j₂, b₂⟩ := last_byte_run h₂ B₂ pos₂ span₂ nz₂
  have T : SameObs e₁ e₂ (observe z₁ (y₁.map Prod.snd)) (observe z₂ (y₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := z₁) (s₂ := z₂) E j₁ j₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · rw [j₁] at b₁
      rw [j₂] at b₂
      rw [b₁, b₂, pos, A.scope]
  apply paired_prefix R₁ R₂ T
  have F₁' : BitListLabel e₁ m₁ a f₁ r b s₁ 677 := by simpa only [if_neg last₁] using F₁
  have F₂' : BitListLabel e₂ m₂ a f₂ r b s₂ 677 := by simpa only [if_neg last₂] using F₂
  obtain ⟨w₁, g₁, H₁, D₁, save₁, k₁, d₁⟩ := bit_size_run h₁ F₁' ax₁ last₁ nz₁ span₁
  obtain ⟨w₂, g₂, H₂, D₂, save₂, k₂, d₂⟩ := bit_size_run h₂ F₂' ax₂ last₂ nz₂ span₂
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have Z : SameObs e₁ e₂ (observe f₁ (w₁.map Prod.snd)) (observe f₂ (w₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E k₁ k₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [k₁] at d₁
      rw [k₂] at d₂
      rw [d₁, d₂, sp]
  apply paired_prefix H₁ H₂ Z
  have D₁' : BitSizeState e₁ m₁ a g₁ s₁ 704 := by simpa only [if_neg limit₁] using D₁
  have D₂' : BitSizeState e₂ m₂ a g₂ s₂ 704 := by simpa only [if_neg limit₂] using D₂
  obtain ⟨l₁, q₁, K₁, E₁, n₁, w50₁, J₁, A₁⟩ := bit_write_copy h₁ D₁'
    ((save₁ _ (by decide) (by decide)).trans F₁'.label.dest) ((save₁ _ (by decide) (by decide)).trans F₁'.label.base)
    ((save₁ _ (by decide) (by decide)).trans F₁'.start) at₁ span₁ nz₁ step₁ wr₁
  obtain ⟨l₂, q₂, K₂, E₂, n₂, w50₂, J₂, A₂⟩ := bit_write_copy h₂ D₂'
    ((save₂ _ (by decide) (by decide)).trans F₂'.label.dest) ((save₂ _ (by decide) (by decide)).trans F₂'.label.base)
    ((save₂ _ (by decide) (by decide)).trans F₂'.start) at₂ span₂ nz₂ step₂ wr₂
  rw [dataEq] at K₂ J₂
  have X : SameObs e₁ e₂ (observe g₁ (l₁.map Prod.snd)) (observe g₂ (l₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E J₁ J₂ (fun _ hi => bit_write_plain hi) ?_
    rw [J₁] at A₁
    rw [J₂] at A₂
    rw [A₁, A₂]
    unfold bitWriteAccess
    rw [sp, pos, nextEq, dataEq]
  exact paired_prefix K₁ K₂ X
    (bit_finish_write_same h₁ h₂ E pos nextEq last dataEq wr₁ wr₂ E₁ E₂ n₁ n₂ w50₁ w50₂ step₁ step₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
