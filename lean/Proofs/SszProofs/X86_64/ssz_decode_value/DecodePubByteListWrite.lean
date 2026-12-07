import SszProofs.X86_64.ssz_decode_value.DecodePubByteList
import SszProofs.X86_64.ssz_decode_value.DecodePubByteListWriteStore

/-! ByteList paths pair their actual writer accesses after the length and span checks. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem byte_write_plain {n : Nat} {i : Instr} (hi : i ∈ byteWriteCode n) : isCall i = false := by
  unfold byteWriteCode at hi
  rw [List.mem_append] at hi
  rcases hi with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have eq := (List.mem_replicate.mp h).2
    subst i
    rfl

private theorem byte_write_next_fit {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {r b : Nat} {s : DState}
    (part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s)
    (kind : (nd m a).kind = kindByteList) (limit : ¬(nd m a).length < scope m a)
    (fits : ¬endAddr m a < s.pos + scope m a) : s.next < 2 ^ 64 := by
  have route : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r b s)) := by rw [step_bl part kind, if_neg limit, if_neg fits]
  have bound : s.next + roundUp8 (scope m a) < 2 ^ 64 := h.next_lt route
  omega

/-- Both executions of a ByteList in write mode have identical stores and access order. -/
theorem byte_list_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr : writes m₁ a = true) (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (kind : (nd m₁ a).kind = kindByteList)
    (part₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (part₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 498) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 498) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have wr₂ : writes m₂ a = true := by rw [writes_iff, A.write]; exact (writes_iff _ _).mp wr
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindByteList := by rwa [node]
  have limit : ¬(nd m₁ a).length < scope m₁ a := by
    intro bad
    have err : walk m₁ a = .error Ssz.Status.LIMIT := by rw [walk_step, step_bl part₁ kind, if_pos bad]; rfl
    rw [pa_meas_of_err h₁.entry err] at wr
    cases wr
  have limit₂ : ¬(nd m₂ a).length < scope m₂ a := by rwa [node, A.scope]
  have span : ¬endAddr m₁ a < s₁.pos + scope m₁ a := by
    intro bad
    have err : walk m₁ a = .error Ssz.Status.TRUNCATED := by
      rw [walk_step, step_bl part₁ kind, if_neg limit, if_pos bad]
      rfl
    rw [pa_meas_of_err h₁.entry err] at wr
    cases wr
  have span₂ : ¬endAddr m₂ a < s₂.pos + scope m₂ a := by rwa [A.endAddr, pos, A.scope]
  have next₁Fit := byte_write_next_fit h₁ part₁ kind limit span
  have next₂Fit := byte_write_next_fit h₂ part₂ kind₂ limit₂ span₂
  have dst : s₂.next = s₁.next := by
    simpa only [Nat.mod_eq_of_lt next₁Fit, Nat.mod_eq_of_lt next₂Fit] using next
  obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, B₁, B₂, _, _, T⟩ := byte_list_head_same h₁ h₂ E A L₁ L₂
  have B₁' : PartLabel e₁ m₁ a v₁ r b s₁ 509 := by simpa [limit] using B₁
  have B₂' : PartLabel e₂ m₂ a v₂ r b s₂ 509 := by simpa [limit] using B₂
  obtain ⟨u₁', w₁, u₂', w₂, q₁, q₂, C₁, C₂, _, _, src₁, src₂, U⟩ :=
    byte_span_same h₁ h₂ E A pos part₁ part₂ B₁' B₂'
  have C₁' : PartLabel e₁ m₁ a w₁ r b s₁ 529 := by simpa [span] using C₁
  have C₂' : PartLabel e₂ m₂ a w₂ r b s₂ 529 := by simpa [span] using C₂
  obtain ⟨b₁, z₁, _, W₁, K₁, r₁, cu₁, i₁, a₁⟩ := byte_list_write_store h₁ C₁' src₁ part₁ kind limit span wr
  obtain ⟨b₂, z₂, _, W₂, K₂, r₂, cu₂, i₂, a₂⟩ := byte_list_write_store h₂ C₂' src₂ part₂ kind₂ limit₂ span₂ wr₂
  rw [A.scope] at W₂ i₂
  have V : SameObs e₁ e₂ (observe w₁ (b₁.map Prod.snd)) (observe w₂ (b₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E i₁ i₂ (fun _ hi => byte_write_plain hi) ?_
    rw [i₁] at a₁
    rw [i₂, pos, dst, A.scope] at a₂
    exact a₁.trans a₂.symm
  obtain ⟨x₁, f₁, _, F₁, Z₁, pc₁, cur₁, j₁, d₁⟩ := round_cursor h₁ K₁ cu₁ r₁
  obtain ⟨x₂, f₂, _, F₂, Z₂, pc₂, cur₂, j₂, d₂⟩ := round_cursor h₂ K₂ cu₂ r₂
  have X : SameObs e₁ e₂ (observe z₁ (x₁.map Prod.snd)) (observe z₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := z₁) (s₂ := z₂) E j₁ j₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [j₁] at d₁
      rw [j₂] at d₂
      exact d₁.trans d₂.symm
  have w₁' := p₁.append q₁
  have w₂' := p₂.append q₂
  have pair := SameObs.run_app w₁'.run w₂'.run (SameObs.run_app p₁.run p₂.run T U) V
  exact ⟨_, _, f₁, _, f₂, (w₁'.append W₁).append F₁, (w₂'.append W₂).append F₂,
    BodyEnd.success Z₁ Z₂ pc₁ pc₂ cur₁ cur₂,
    SameObs.run_app (w₁'.append W₁).run (w₂'.append W₂).run pair X⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
