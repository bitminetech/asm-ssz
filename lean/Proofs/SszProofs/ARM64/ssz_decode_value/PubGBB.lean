import SszProofs.ARM64.ssz_decode_value.PubGBA
import SszProofs.ARM64.ssz_decode_value.PubR
import Mathlib.Data.Nat.Find

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Layout (byteAt)
open Ssz.Reference (DState decBitList)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem firstNonzero (m : Bytes) (P S : Nat) :
    ∃ i, i ≤ S ∧ (∀ k, k < i → (byteAt m (P + k)).toNat = 0) ∧
      (i < S → (byteAt m (P + i)).toNat ≠ 0) := by
  classical
  by_cases h : ∃ k, k < S ∧ (byteAt m (P + k)).toNat ≠ 0
  · obtain ⟨hi, hz⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hi.le, ?_, fun _ => hz⟩
    intro k hk
    by_contra hn
    exact (Nat.find_min h hk) ⟨by omega, hn⟩
  · refine ⟨S, le_rfl, ?_, fun hs => (Nat.lt_irrefl _ hs).elim⟩
    intro k hk
    by_contra hn
    exact h ⟨k, hk, hn⟩

private theorem zero_scan_verdict {m : Bytes} {a : Args} {r b i : Nat} {stp : DState}
    (hp : Ssz.Proofs.Reference.CallSite.DecodeRel.PartAt (D m a) (nodeIndex m a)
      (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList)
    (hfit : stp.pos + scope m a ≤ endAddr m a) (h0 : scope m a ≠ 0)
    (hlast : (byteAt m (stp.pos + scope m a - 1)).toNat = 0)
    (hi : i ≤ scope m a) (hz : ∀ k, k < i → (byteAt m (stp.pos + k)).toNat = 0)
    (hn : i < scope m a → (byteAt m (stp.pos + i)).toNat ≠ 0) :
    wv m a = .error (if i = scope m a then Ssz.Status.NO_DELIMITER else Ssz.Status.TRAILING_ZEROS) := by
  rw [wv_eq, bits_part hp hk]
  unfold decBitList
  rw [if_neg (Nat.not_lt_of_ge hfit), if_neg h0]
  dsimp only
  rw [if_pos hlast]
  by_cases h : i = scope m a
  · have hall := (all_zero_iff stp.pos (scope m a) (m := m)).mpr (by simpa [h] using hz)
    simp [hall, h, Ssz.Reference.decFinish]
  · have hlt : i < scope m a := by omega
    have hall : ¬ (List.range (scope m a)).all (fun k => (byteAt m (stp.pos + k)).toNat = 0) = true :=
      fun ha => hn hlt ((all_zero_iff stp.pos (scope m a) (m := m)).mp ha i hlt)
    simp [hall, h, Ssz.Reference.decFinish]

/-- The two runs take the same BitList branches and scan the same encoded bytes. -/
theorem bitlist_pair : JBitListP := by
  intro e₁ e₂ m₁ m₂ a pr ra J u₁ evs₁ u₂ evs₂ r b stp hp₁ hp₂ hk p₁ p₂
  have hB := pr.base.symm
  have hT : (T0 e₂).sp = (T0 e₁).sp := by rw [sp_T0, sp_T0]; unfold S0; rw [pr.sp]
  have hk₂ : (nd m₂ a).kind = Ssz.Layout.kindBitList := by rw [ra.nd]; exact hk
  obtain ⟨_, hpos, _, _⟩ := part_facts pr.he₁ baseLe hp₁
  have hleft : pos m₁ a ≤ stp.pos := Nat.le_of_eq hpos.symm
  have hend : stp.pos ≤ endAddr m₁ a := by rw [hpos]; exact pr.he₁.2.2.2.2.2.2.1
  have end2 : stp.pos ≤ endAddr m₂ a := by rw [ra.endA]; exact hend
  have byte_eq (hfit : stp.pos + scope m₁ a ≤ endAddr m₁ a) {k : Nat} (hk : k < scope m₁ a) :
      byteAt m₂ (stp.pos + k) = byteAt m₁ (stp.pos + k) :=
    enc_byte_agree pr (by omega) (by omega)
  have x₁ := bits_head_ev pr.he₁ pr.A₁ baseLe (Acc.start p₁.core) p₁.pc hp₁ hk p₁.regs p₁.cur
  have x₂ := bits_head_ev pr.he₂ pr.A₂ baseLe (Acc.start p₂.core) p₂.pc hp₂ hk₂ p₂.regs p₂.cur
  have fit (h : ¬ endAddr m₁ a - stp.pos < scope m₁ a) :
      stp.pos + scope m₁ a ≤ endAddr m₁ a := by omega
  have last (h : ¬ endAddr m₁ a - stp.pos < scope m₁ a) (hn : scope m₁ a ≠ 0) :
      byteAt m₂ (stp.pos + scope m₁ a - 1) = byteAt m₁ (stp.pos + scope m₁ a - 1) := by
    rw [show stp.pos + scope m₁ a - 1 = stp.pos + (scope m₁ a - 1) by omega]
    exact byte_eq (fit h) (by omega)
  rcases x₁ with ⟨t₁, d₁⟩ | ⟨t₁, z₁, d₁⟩ | ⟨t₁, z₁, b₁, v₁, ac₁, pc₁, x15₁, x12₁⟩ |
    ⟨t₁, z₁, b₁, v₁, ac₁, pc₁, rr₁, c₁, x11₁, x12₁, x14₁⟩
  · rcases x₂ with ⟨_, d₂⟩ | ⟨t₂, _⟩ | ⟨t₂, _⟩ | ⟨t₂, _⟩
    · exact pair_err tail_err_n pr d₁ d₂ (by rw [hB, hT])
    all_goals exact (t₂ (by rw [ra.endA, ra.scope]; exact t₁)).elim
  · rcases x₂ with ⟨t₂, _⟩ | ⟨_, _, d₂⟩ | ⟨_, z₂, _⟩ | ⟨_, z₂, _⟩
    · exact (t₁ (by rw [← ra.endA, ← ra.scope]; exact t₂)).elim
    · exact pair_err tail_err_n pr d₁ d₂ (by rw [hB, hT])
    all_goals exact (z₂ (by rw [ra.scope]; exact z₁)).elim
  · have fit1 := fit t₁
    have fit2 : stp.pos + scope m₂ a ≤ endAddr m₂ a := by rw [ra.scope, ra.endA]; exact fit1
    have nz2 : scope m₂ a ≠ 0 := by rw [ra.scope]; exact z₁
    have last2 : (byteAt m₂ (stp.pos + scope m₂ a - 1)).toNat = 0 := by
      rw [ra.scope, last t₁ z₁, b₁]
    rcases x₂ with ⟨t₂, _⟩ | ⟨_, z₂, _⟩ | ⟨_, _, _, v₂, ac₂, pc₂, x15₂, x12₂⟩ | ⟨_, _, b₂, _⟩
    · exact (t₁ (by rw [← ra.endA, ← ra.scope]; exact t₂)).elim
    · exact (nz2 z₂).elim
    · obtain ⟨i, hi, hz, hn⟩ := firstNonzero m₁ stp.pos (scope m₁ a)
      have hi2 : i ≤ scope m₂ a := by rw [ra.scope]; exact hi
      have hz2 : ∀ k, k < i → (byteAt m₂ (stp.pos + k)).toNat = 0 := by
        intro k hki
        rw [byte_eq fit1 (by omega), hz k hki]
      have hn2 : i < scope m₂ a → (byteAt m₂ (stp.pos + i)).toNat ≠ 0 := by
        rw [ra.scope]
        intro hik
        rw [byte_eq fit1 hik]
        exact hn hik
      have hc₁ := zero_scan_verdict hp₁ hk fit1 z₁ b₁ hi hz hn
      have hc₂ := zero_scan_verdict hp₂ hk₂ fit2 nz2 last2 hi2 hz2 hn2
      rw [ra.scope] at hc₂
      have d₁ := zscan_ev pr.he₁ pr.A₁ hleft fit1 hi hz hn hc₁ rfl i u₁ v₁ evs₁ _ 0
        (Nat.sub_zero i).symm (Nat.zero_le i) ac₁ pc₁ x15₁ x12₁
      have d₂ := zscan_ev pr.he₂ pr.A₂ (by rw [ra.pos]; exact hleft) fit2 hi2 hz2 hn2 hc₂
        (by rw [ra.scope]) i u₂ v₂ evs₂ _ 0 (Nat.sub_zero i).symm (Nat.zero_le i) ac₂ pc₂ x15₂ x12₂
      exact pair_err tail_err_n pr d₁ d₂ (by rw [hB, hT, ra.scope])
    · exact (b₂ last2).elim
  · have fit1 := fit t₁
    have fit2 : stp.pos + scope m₂ a ≤ endAddr m₂ a := by rw [ra.scope, ra.endA]; exact fit1
    have nz2 : scope m₂ a ≠ 0 := by rw [ra.scope]; exact z₁
    have hl : byteAt m₂ (stp.pos + scope m₂ a - 1) = byteAt m₁ (stp.pos + scope m₁ a - 1) := by
      rw [ra.scope, last t₁ z₁]
    have last2 : (byteAt m₂ (stp.pos + scope m₂ a - 1)).toNat ≠ 0 := by rw [hl]; exact b₁
    rcases x₂ with ⟨t₂, _⟩ | ⟨_, z₂, _⟩ | ⟨_, _, b₂, _⟩ |
      ⟨_, _, _, v₂, ac₂, pc₂, rr₂, c₂, x11₂, x12₂, x14₂⟩
    · exact (t₁ (by rw [← ra.endA, ← ra.scope]; exact t₂)).elim
    · exact (nz2 z₂).elim
    · exact (last2 b₂).elim
    · have y₁ := jdelim_ev pr.he₁ pr.A₁ baseLe ac₁ pc₁ hp₁ hk rr₁ c₁ fit1 z₁ b₁ x11₁ x12₁ x14₁
      have y₂ := jdelim_ev pr.he₂ pr.A₂ baseLe ac₂ pc₂ hp₂ hk₂ rr₂ c₂ fit2 nz2 last2 x11₂ x12₂ x14₂
      have hl' := last t₁ z₁
      simp only [ra.nd, ra.scope, hl', ra.writes] at y₂
      rcases y₁ with ⟨l₁, d₁⟩ | ⟨l₁, w₁, a₁, at₁, ct₁⟩
      · rcases y₂ with ⟨_, d₂⟩ | ⟨l₂, _⟩
        · exact pair_err tail_err_n pr d₁ d₂ (by rw [hB, hT])
        · exact (l₂ l₁).elim
      · rcases y₂ with ⟨l₂, _⟩ | ⟨_, w₂, a₂, at₂, ct₂⟩
        · exact (l₁ l₂).elim
        · have step₁ := bits_part_ok hp₁ hk (Nat.not_lt_of_ge fit1) z₁ b₁ l₁
          have step₂ := bits_part_ok hp₂ hk₂ (Nat.not_lt_of_ge fit2) nz2 last2
            (by rw [ra.nd, hl, ra.scope]; exact l₁)
          have hs := st_agree ra step₁ step₂
          rw [hl, ra.scope] at hs
          rw [hs] at ct₂
          exact pair_at J step₁ (AtOut.of_acc a₁ at₁ ct₁) (AtOut.of_acc a₂ at₂ ct₂) (by rw [hB, hT])

theorem pathBP : PathBP := pathBP_of RefAgreeP_proved tail_err_n bitlist_pair

end Ssz.ARM64.ssz_decode_value.Pub
