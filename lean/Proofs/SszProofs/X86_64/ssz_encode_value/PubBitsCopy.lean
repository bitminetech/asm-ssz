import SszProofs.X86_64.ssz_encode_value.PubPart

/-! A bit-list copy with the same public observations in both runs. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt part_bitList)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev bitCopyBytes (m : Bytes) (r b : Nat) : ByteArray :=
  .empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)

theorem bit_copy_size (m : Bytes) (r b : Nat) : (bitCopyBytes m r b).size = (partCount m r + 7) / 8 := by
  simp only [bitCopyBytes, ByteArray.size_append, ByteArray.size_empty, Nat.zero_add, Ssz.Layout.bytesAt_size]

theorem two_bits_copy {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Pr e₁ e₂ m₁ m₂ a) {r b : Nat}
    (part : PartAt (slotRef m₁ a) (nd m₁ a) r b) (kind : (nd m₁ a).kind = kindBitList)
    {s₁ s₂ : Cpu} (A₁ : AtP e₁ m₁ a s₁ 248 r b) (A₂ : AtP e₂ m₂ a s₂ 248 r b) :
    ∃ t₁ t₂, Two e₁ e₂ s₁ t₁ s₂ t₂ ∧ AtDelim e₁ m₁ a t₁ (bitCopyBytes m₁ r b) (partCount m₁ r) ∧
      AtDelim e₂ m₂ a t₂ (bitCopyBytes m₂ r b) (partCount m₁ r) := by
  have part₂ : PartAt (slotRef m₂ a) (nd m₂ a) r b := by rw [P.slotEq, P.ndEq]; exact part
  have kind₂ : (nd m₂ a).kind = kindBitList := by rw [P.ndEq]; exact kind
  obtain ⟨off, count⟩ := P.part_words part
  obtain ⟨path₁, B₁⟩ := P.h₁.bits_pre part kind A₁
  obtain ⟨path₂, B₂⟩ := P.h₂.bits_pre part₂ kind₂ A₂
  have access : PathAcc [(248, i248), (251, i251), (255, i255)] s₁ s₂ := by
    ev_path [PathAcc, A₁.base.live, A₂.base.live]
  have head := path_two P.E _ s₁ s₂ l_p248 path₁ path₂ access
  obtain ⟨fit, span⟩ := part_bitList P.h₁.allValid P.h₁.slotValid part kind
  have bound := Ssz.Proofs.Reference.CallSite.EncodeChild.delim_size (bitCopyBytes m₁ r b) (partCount m₁ r)
  rw [← P.h₁.w0_bits part kind, bit_copy_size] at bound
  have room : ByteArray.empty.size + (partCount m₁ r + 7) / 8 ≤ encodedLength m₁ a := by
    rw [P.h₁.len_eq, ByteArray.size_empty]; omega
  have data : ∀ j < (partCount m₁ r + 7) / 8, slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a)
      (nv (b + partOffset m₁ r + j)) := fun j hj => span _ (by
        have addressFits : b + partOffset m₁ r + j < 2 ^ 64 := by omega
        unfold Within
        rw [nv_toNat addressFits]
        omega)
  obtain ⟨u₁, u₂, copy, C₁, C₂, pc₁, pc₂, o₁, o₂, _, _, keep₁, keep₂⟩ :=
    two_copy e₁ e₂ m₁ m₂ a P 259 (Or.inr (Or.inr (Or.inl rfl))) _ _ B₁.base B₂.base B₁.rip B₂.rip
      (b + partOffset m₁ r) ((partCount m₁ r + 7) / 8) .empty B₁.src (by rw [← off]; exact B₂.src)
      B₁.count (by rw [← count]; exact B₂.count) B₁.out0 B₂.out0 room (P.h₁.inspan_src ⟨fit, span⟩) data fit
  have out₂ : Out m₂ a u₂.mem (bitCopyBytes m₂ r b) := by
    unfold bitCopyBytes; rw [off, count]; exact o₂
  obtain ⟨tail₁, R₁⟩ := P.h₁.bits_post C₁ pc₁ ((keep₁ 40 (by decide)).trans B₁.bits) o₁
  obtain ⟨tail₂, R₂⟩ := P.h₂.bits_post C₂ pc₂ ((keep₂ 40 (by decide)).trans B₂.bits) out₂
  have sp : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  have tailAccess : PathAcc [(283, i283), (288, i288), (292, i292)] u₁ u₂ := by
    ev_path [PathAcc, C₁.live, C₂.live, C₁.rsp, C₂.rsp, C₁.r13, C₂.r13, sp]
  have tail := path_two P.E _ u₁ u₂ l_p283 tail₁ tail₂ tailAccess
  exact ⟨_, _, (head.append copy).append tail, R₁, by rw [← count]; exact R₂⟩

end Ssz.X86_64.ssz_encode_value
