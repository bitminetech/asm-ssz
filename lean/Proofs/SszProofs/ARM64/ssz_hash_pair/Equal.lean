import SszProofs.ARM64.ssz_hash_pair.Call

/-!
`Ssz.ARM64.ssz_hash_pair.equal`: the ARM64 `ssz_hash_pair` meets its contract
`Ssz.Contract.HashPair.spec` under the ARM64 `Machine` (`machine`), with the
instruction bound `stepBound` (6293).
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.HashPair
open Ssz.Layout (rootAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm'
  have adm := adm_of adm'
  obtain ⟨t, shaEvs, walk, len, inside, sp, regs, x18, x0, root, frame⟩ := call he adm
  have nosha := filter_sha inside
  refine ⟨⟨t, _, _, walk.1, rfl⟩, ?_⟩
  intro f run hexec
  obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, fun h _ hp => hp.elim, ?_, ?_, ?_⟩, walk.back, sp, ?_, x18⟩
  · erw [project_status, x0]; rfl
  · erw [project_after]; exact root
  · intro p hp
    erw [project_writes] at hp
    obtain ⟨ev, hev, hown, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    rcases List.mem_append.mp hev with h1 | h3
    · rcases List.mem_append.mp h1 with h | h
      · rcases ownTrace_ok he adm ev (List.mem_append_left _ h) acc hacc p hpa with s | i | ⟨wr, _⟩
        · exact absurd s ns
        · exact absurd i ni
        · exact wr hw
      · rw [own_false (inside ev h)] at hown; cases hown
    · rcases ownTrace_ok he adm ev (List.mem_append_right _ h3) acc hacc p hpa with s | i | ⟨wr, _⟩
      · exact absurd s ns
      · exact absurd i ni
      · exact wr hw
  · intro p hp
    erw [project_reads] at hp
    obtain ⟨ev, hev, hown, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    rcases List.mem_append.mp hev with h1 | h3
    · rcases List.mem_append.mp h1 with h | h
      · rcases ownTrace_ok he adm ev (List.mem_append_left _ h) acc hacc p hpa with s | i | ⟨_, rd⟩
        · exact absurd s ns
        · exact absurd i ni
        · exact rd hw
      · rw [own_false (inside ev h)] at hown; cases hown
    · rcases ownTrace_ok he adm ev (List.mem_append_right _ h3) acc hacc p hpa with s | i | ⟨_, rd⟩
      · exact absurd s ns
      · exact absurd i ni
      · exact rd hw
  · intro p h1 h2
    erw [project_after]
    exact frame p h1 h2
  · intro c hc
    erw [project_calls, calls_call nosha] at hc
    simp only [calls, List.mem_filterMap, List.mem_filter] at hc
    obtain ⟨ev, ⟨hev, _⟩, hname⟩ := hc
    rcases ownTrace_targets e m a ev hev with h | h
    · rw [h] at hname; cases hname
    · rw [h] at hname
      simp only [Option.map_some, Option.some.injEq] at hname
      rw [← hname]
      simp [calleeName, spec]
  · erw [project_stack, stackUse_call nosha]
    apply foldl_max_le _ _ _ (Nat.zero_le _)
    intro v hv
    simp only [List.mem_map, List.mem_filter] at hv
    obtain ⟨ev, ⟨hev, _⟩, rfl⟩ := hv
    exact ownTrace_low adm ev hev
  · erw [project_steps]
    unfold stepBound
    have := ownTrace_length e m a
    simp only [ownTrace, List.length_append] at this
    simp only [List.length_append, len]
    omega
  · intro k h1 h2
    exact regs k h1 (by omega)

end Ssz.ARM64.ssz_hash_pair
