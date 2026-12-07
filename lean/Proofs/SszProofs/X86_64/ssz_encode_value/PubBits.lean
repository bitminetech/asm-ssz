import SszProofs.X86_64.ssz_encode_value.PubBitsCopy
import SszProofs.X86_64.ssz_encode_value.Delim3

/-! Public observations for both delimiter cases of a bit list. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem delim_zero_calls (link : Link) (s : Cpu) (write : Bool) :
    Machine.calls link (observe s (delimZeroCode write)) = [] := by cases write <;> rfl

private theorem delim_bit_calls (link : Link) (s : Cpu) (write : Bool) :
    Machine.calls link (observe s (delimBitCode write)) = [] := by cases write <;> rfl

theorem two_bits : TwoBits := by
  intro e₁ e₂ m₁ m₂ a P r b part kind s₁ s₂ A₁ A₂
  have part₂ : Ssz.Proofs.Reference.CallSite.EncodeChild.PartAt (slotRef m₂ a) (nd m₂ a) r b := by
    rw [P.slotEq, P.ndEq]; exact part
  have kind₂ : (nd m₂ a).kind = kindBitList := by rw [P.ndEq]; exact kind
  obtain ⟨_, count⟩ := P.part_words part
  obtain ⟨d₁, d₂, copy, D₁, D₂⟩ := two_bits_copy P part kind A₁ A₂
  have w₁ : W0 m₁ a = markDelimiter (bitCopyBytes m₁ r b) (partCount m₁ r) := P.h₁.w0_bits part kind
  have w₂ : W0 m₂ a = markDelimiter (bitCopyBytes m₂ r b) (partCount m₁ r) := by
    rw [← count]; exact P.h₂.w0_bits part₂ kind₂
  have size : (bitCopyBytes m₂ r b).size = (bitCopyBytes m₁ r b).size := by
    rw [bit_copy_size, bit_copy_size, count]
  by_cases zero : partCount m₁ r % 8 = 0
  · obtain ⟨x₁, t₁, n₁, p₁, code₁, acc₁, done₁, _⟩ := P.h₁.delim_zero_observed w₁ zero D₁
    obtain ⟨x₂, t₂, n₂, p₂, code₂, acc₂, done₂, _⟩ := P.h₂.delim_zero_observed w₂ zero D₂
    have code : x₁.map Prod.snd = x₂.map Prod.snd := by rw [code₁, code₂, P.writesEq]
    have n : n₂ = n₁ := by
      have eq := congrArg List.length code
      simpa only [List.length_map, p₁.len, p₂.len] using eq.symm
    have tail := Two.of_pieces P.E p₁.rp (p₂.rp.congr_len' n)
      (by rw [acc₁, acc₂, P.outEq, P.writesEq, size]) (by rw [code₁, code₂, delim_zero_calls, delim_zero_calls])
    exact ⟨t₁, t₂, copy.append tail, done₁, done₂⟩
  · have length₁ : 1 ≤ (bitCopyBytes m₁ r b).size := by rw [bit_copy_size]; omega
    have length₂ : 1 ≤ (bitCopyBytes m₂ r b).size := by rw [size]; exact length₁
    obtain ⟨x₁, t₁, n₁, p₁, code₁, acc₁, done₁, _⟩ := P.h₁.delim_bit_observed w₁ zero length₁ D₁
    obtain ⟨x₂, t₂, n₂, p₂, code₂, acc₂, done₂, _⟩ := P.h₂.delim_bit_observed w₂ zero length₂ D₂
    have code : x₁.map Prod.snd = x₂.map Prod.snd := by rw [code₁, code₂, P.writesEq]
    have n : n₂ = n₁ := by
      have eq := congrArg List.length code
      simpa only [List.length_map, p₁.len, p₂.len] using eq.symm
    have tail := Two.of_pieces P.E p₁.rp (p₂.rp.congr_len' n)
      (by rw [acc₁, acc₂, P.outEq, P.writesEq, size]) (by rw [code₁, code₂, delim_bit_calls, delim_bit_calls])
    exact ⟨t₁, t₂, copy.append tail, done₁, done₂⟩

end Ssz.X86_64.ssz_encode_value
