import SszProofs.X86_64.ssz_encode_value.PubTwoCopy

/-! The paired `PartRef` read at label 30. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt part_byteList)

set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem Pr.part_words (P : Pr e₁ e₂ m₁ m₂ a) {r b : Nat} (H : PartAt (slotRef m₁ a) (nd m₁ a) r b) :
    partOffset m₂ r = partOffset m₁ r ∧ partCount m₂ r = partCount m₁ r := by
  obtain ⟨fit, span⟩ := P.h₁.part_span H
  have in_span : ∀ {t}, r ≤ t → t + 8 ≤ r + 16 → ∀ p, Within t 8 p → pubRead m₁ a p := by
    intro t t₀ t₁ p hp
    refine Or.inr (Or.inr (Or.inr (Or.inr (span p ?_))))
    unfold Within at hp ⊢
    omega
  exact ⟨P.u64 (x := r) (by omega) (in_span (by omega) (by omega)),
    P.u64 (x := r + 8) (by omega) (in_span (by omega) (by omega))⟩

end

theorem two_part_head : TwoPartHead := by
  intro e₁ e₂ m₁ m₂ a P r b hrb u₁ u₂ A₁ A₂
  have hrb₂ : PartAt (slotRef m₂ a) (nd m₂ a) r b := by rw [P.slotEq, P.ndEq]; exact hrb
  obtain ⟨p₁, t₁, k₁⟩ := P.h₁.part_head_path hrb A₁
  obtain ⟨p₂, t₂, k₂⟩ := P.h₂.part_head_path hrb₂ A₂
  have rsp : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  have access : PathAcc pPart u₁ u₂ := by
    ev_path [PathAcc, pPart, A₁.base.live, A₂.base.live, A₁.base.rsp, A₂.base.rsp,
      A₁.r14, A₂.r14, A₁.r15, A₂.r15, rsp]
  exact ⟨_, _, path_two P.E pPart u₁ u₂ l_pPart p₁ p₂ access, t₁, t₂, k₁, by rw [← P.ndEq]; exact k₂⟩

private theorem part_select_calls (link : Link) (s : Cpu) (kind : Nat) :
    Machine.calls link (observe s (partSelectCode kind)) = [] := by
  apply calls_none
  intro x hx
  have h : (partSelectCode kind).all (fun i => !isCall i) = true := by
    by_cases k9 : kind = kindContainer <;> by_cases k4 : kind = kindByteList <;> by_cases k6 : kind = kindBitList <;>
      simp only [partSelectCode, k9, k4, k6, if_true, if_false] <;> decide
  have mem : x.2 ∈ partSelectCode kind := by
    simpa only [observe_instr] using List.mem_map_of_mem (f := Prod.snd) hx
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h x.2 mem

private theorem matchPart {C B L A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Prop}
    (cb : ¬(C ∧ B)) (cl : ¬(C ∧ L)) (bl : ¬(B ∧ L))
    (left : C ∧ A₁ ∨ B ∧ B₁ ∨ L ∧ C₁ ∨ ¬C ∧ ¬B ∧ ¬L ∧ D₁)
    (right : C ∧ A₂ ∨ B ∧ B₂ ∨ L ∧ C₂ ∨ ¬C ∧ ¬B ∧ ¬L ∧ D₂) :
    C ∧ A₁ ∧ A₂ ∨ B ∧ B₁ ∧ B₂ ∨ L ∧ C₁ ∧ C₂ ∨ ¬C ∧ ¬B ∧ ¬L ∧ D₁ ∧ D₂ := by
  tauto

theorem two_part_kinds : TwoPartKinds := by
  intro e₁ e₂ m₁ m₂ a P r b hrb u₁ u₂ A₁ A₂ f₁ f₂
  have hrb₂ : PartAt (slotRef m₂ a) (nd m₂ a) r b := by rw [P.slotEq, P.ndEq]; exact hrb
  obtain ⟨offs, counts⟩ := P.part_words hrb
  obtain ⟨x₁, t₁, n₁, piece₁, code₁, acc₁, exit₁⟩ := P.h₁.part_select A₁ f₁
  obtain ⟨x₂, t₂, n₂, piece₂, code₂, acc₂, exit₂⟩ := P.h₂.part_select A₂ (by rw [P.ndEq]; exact f₂)
  have sameCode : x₁.map Prod.snd = x₂.map Prod.snd := by rw [code₁, code₂, P.ndEq]
  have len : n₂ = n₁ := by
    have eq := congrArg List.length sameCode
    simpa only [List.length_map, piece₁.len, piece₂.len] using eq.symm
  have T := Two.of_pieces P.E piece₁.rp (piece₂.rp.congr_len' len)
    (by rw [acc₁, acc₂, P.ndEq]) (by rw [code₁, code₂, part_select_calls, part_select_calls])
  rw [P.ndEq, offs, counts] at exit₂
  have byKind {x y : Nat} (hne : x ≠ y) :
      ¬((nd m₁ a).kind = x ∧ (nd m₁ a).kind = y) :=
    fun ⟨hx, hy⟩ => hne (hx.symm.trans hy)
  rcases matchPart (byKind (show kindContainer ≠ kindByteList by decide))
    (byKind (show kindContainer ≠ kindBitList by decide))
    (byKind (show kindByteList ≠ kindBitList by decide)) exit₁ exit₂ with
    ⟨k9, ⟨_, A⟩, ⟨_, B⟩⟩ | ⟨k4, ⟨_, A⟩, ⟨_, B⟩⟩ | ⟨k6, ⟨_, A⟩, ⟨_, B⟩⟩ |
      ⟨k9, k4, k6, ⟨_, A⟩, ⟨_, B⟩⟩
  · exact ⟨t₁, t₂, T, Or.inl ⟨k9, A, B⟩⟩
  · have hW {e : Env} {m : Bytes} (h : Setup e m a) (part : PartAt (slotRef m a) (nd m a) r b)
        (kind : (nd m a).kind = kindByteList) :
        W0 m a = ByteArray.empty ++ bytesAt m (b + partOffset m r) (partCount m r) := by
      rw [(h.w0_part part).1]
      unfold encPart
      simp only [kind, show kindByteList ≠ kindContainer by decide, if_false, if_true]
    have w₁ := hW P.h₁ hrb k4
    have w₂ := hW P.h₂ hrb₂ (by rw [P.ndEq]; exact k4)
    obtain ⟨fit, span⟩ := part_byteList P.h₁.allValid P.h₁.slotValid hrb k4
    have data : ∀ k < partCount m₁ r, slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a)
        (nv (b + partOffset m₁ r + k)) := fun k hk => span _ (by
          unfold Within
          have kfit : b + partOffset m₁ r + k < 2 ^ 64 := by omega
          rw [nv_toNat kfit]
          omega)
    have room : ByteArray.empty.size + partCount m₁ r ≤ encodedLength m₁ a := by
      rw [P.h₁.len_eq, w₁, ByteArray.size_append, Ssz.Layout.bytesAt_size]
    obtain ⟨v₁, v₂, copy, B₁, B₂, pc₁, pc₂, o₁, o₂, _⟩ := two_copy e₁ e₂ m₁ m₂ a P 213
      (Or.inr (Or.inl rfl)) t₁ t₂ A.base B.base A.rip B.rip (b + partOffset m₁ r) (partCount m₁ r)
      .empty A.src (by rw [← offs]; exact B.src) A.count (by rw [← counts]; exact B.count)
      A.out0 B.out0 room (P.h₁.inspan_src ⟨fit, span⟩) data fit
    have J := two_jmp P.E 237 0x2bd#64 5 l_237 943 (by decide) (by rw [ev_offset]; decide)
      pc₁ pc₂ B₁.live B₂.live (P.h₁.text_of B₁.mem) (P.h₂.text_of B₂.mem) P.h₁.adm.valid P.h₂.adm.valid
    exact ⟨_, _, (T.append copy).append J, Or.inr (Or.inl ⟨k4, ⟨B₁.rip _, rfl, by rw [w₁]; exact o₁⟩,
      ⟨B₂.rip _, rfl, by rw [w₂, offs, counts]; exact o₂⟩⟩)⟩
  · exact ⟨t₁, t₂, T, Or.inr (Or.inr (Or.inl ⟨k6, A, B⟩))⟩
  · exact ⟨t₁, t₂, T, Or.inr (Or.inr (Or.inr ⟨k9, k4, k6, A, B⟩))⟩

end Ssz.X86_64.ssz_encode_value
