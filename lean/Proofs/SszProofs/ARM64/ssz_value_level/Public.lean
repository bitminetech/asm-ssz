import SszProofs.ARM64.ssz_value_level.Equal

/-!
`Ssz.ARM64.ssz_value_level.public_trace`: two calls from entries with the same
public machine state and the same readable bytes have the same events, so the
same reads, writes, calls and step count. The events depend on the element
node's `ssz_size` and kind only on the paths that read them (`trV_congr`).
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The element values agree where label 30 reads them. -/
def Q30 (esz ekd esz' ekd' : BitVec 64) : Prop := esz = esz' ∧ (esz ≠ 0#64 → ekd = ekd')

theorem tr30_congr {base S L E esz ekd esz' ekd' : BitVec 64} (h : Q30 esz ekd esz' ekd') :
    tr30 base S L E esz ekd = tr30 base S L E esz' ekd' := by
  obtain ⟨h1, h2⟩ := h
  subst h1
  unfold tr30
  by_cases hz : esz = 0#64
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz, h2 hz]

theorem tr40_congr {base S L N C Ch FA FA' : BitVec 64} (h : Ch = spineCh → FA = FA') :
    tr40 base S L N C Ch FA = tr40 base S L N C Ch FA' := by
  unfold tr40
  by_cases hs : Ch = spineCh
  · rw [if_pos hs, if_pos hs, h hs]
  · rw [if_neg hs, if_neg hs]

theorem tr20_congr {base S L N C R kind E esz ekd esz' ekd' Ch FA FA' : BitVec 64}
    (h : kind ≠ 9#64 → kind ≠ 4#64 → kind ≠ 6#64 → Q30 esz ekd esz' ekd')
    (hF : kind = 9#64 → Ch = spineCh → FA = FA') :
    tr20 base S L N C R kind E esz ekd Ch FA = tr20 base S L N C R kind E esz' ekd' Ch FA' := by
  unfold tr20 tr23
  by_cases k9 : kind = 9#64
  · simp only [if_pos k9]
    rw [tr40_congr (hF k9)]
  by_cases k4 : kind = 4#64
  · simp only [if_neg k9, if_pos k4]
  by_cases k6 : kind = 6#64
  · simp only [if_neg k9, if_neg k4, if_pos k6]
  rw [tr30_congr (h k9 k4 k6)]
  simp only [if_neg k9]

theorem trV_congr {base S L N C SL p form kind ssz E esz ekd esz' ekd' Ch FA FA' : BitVec 64}
    (hn : form ≠ 0#64 → kind ≠ 9#64 → kind ≠ 4#64 → kind ≠ 6#64 → Q30 esz ekd esz' ekd')
    (hp : form = 0#64 → ssz = 0#64 → kind ≠ 9#64 → kind ≠ 4#64 → kind ≠ 6#64 → Q30 esz ekd esz' ekd')
    (hv : form = 0#64 → ssz ≠ 0#64 → kind = 7#64 → Q30 esz ekd esz' ekd')
    (hF : kind = 9#64 → Ch = spineCh → FA = FA') :
    trV base S L N C SL p form kind ssz E esz ekd Ch FA = trV base S L N C SL p form kind ssz E esz' ekd' Ch FA' := by
  unfold trV
  by_cases hf : form = 0#64
  · rw [if_neg (not_not.mpr hf), if_neg (not_not.mpr hf)]
    by_cases hz : ssz = 0#64
    · rw [if_pos hz, if_pos hz, tr20_congr (hp hf hz) hF]
    rw [if_neg hz, if_neg hz]
    by_cases k9 : kind = 9#64
    · rw [if_pos k9, if_pos k9, tr40_congr (hF k9)]
    rw [if_neg k9, if_neg k9]
    by_cases k7 : kind = 7#64
    · rw [if_pos k7, if_pos k7, tr30_congr (hv hf hz k7)]
    · rw [if_neg k7, if_neg k7]
  · rw [if_pos hf, if_pos hf]
    by_cases k9 : kind = 9#64
    · rw [if_pos k9, if_pos k9, tr40_congr (hF k9)]
    rw [if_neg k9, if_neg k9, tr20_congr (hn hf) hF]

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem rd_same (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {A : BitVec 64} (h : Rd8 (readable m₁ a) A) : e₁.state.mem.read64 A = e₂.state.mem.read64 A :=
  read64_congr fun k hk => by
    rw [adm₁.memory, adm₂.memory]
    exact same _ (h _ (within_offset A k 8 hk (by omega)))

theorem trOf_same (he₁ : entry m₁ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) : trOf e₁.base e₁.state = trOf e₂.base e₂.state := by
  have ok := okR_of he₁ adm₁
  have rs := fun {A : BitVec 64} (h : Rd8 (readable m₁ a) A) => rd_same adm₁ adm₂ same h
  obtain ⟨hb, -, -, -, hsp, hr⟩ := pub
  have r0 : aC e₁.state = aC e₂.state := hr 0 (Or.inl (by decide))
  have r1 : aN e₁.state = aN e₂.state := hr 1 (Or.inl (by decide))
  have r2 : aS e₁.state = aS e₂.state := hr 2 (Or.inl (by decide))
  have r3 : Lv e₁.state = Lv e₂.state := hr 3 (Or.inl (by decide))
  have vp : vP e₁.state = vP e₂.state := by unfold vP; rw [rs ok.sl0, r2]
  have vf : vForm e₁.state = vForm e₂.state := by unfold vForm; rw [rs ok.sl16, r2]
  have vk : vKind e₁.state = vKind e₂.state := by unfold vKind; rw [rs ok.n0, r1]
  have vs : vSsz e₁.state = vSsz e₂.state := by unfold vSsz; rw [rs ok.n24, r1]
  have ea : EA e₁.state = EA e₂.state := by unfold EA; rw [rs ok.c0, rs ok.n16, r0, r1]
  have q : ∀ R : R30 (readable m₁ a) (EA e₁.state) (vEsz e₁.state) (vEkd e₁.state),
      Q30 (vEsz e₁.state) (vEkd e₁.state) (vEsz e₂.state) (vEkd e₂.state) := by
    intro R
    refine ⟨?_, fun hz => ?_⟩
    · unfold vEsz; rw [rs R.sz, ea]
    · unfold vEkd; rw [rs (R.kd hz), ea]
  have vch : vCh e₁.state = vCh e₂.state := by unfold vCh; rw [rs ok.n56, r1]
  have vfa : vKind e₁.state = 9#64 → vCh e₁.state = spineCh → vFA e₁.state = vFA e₂.state := by
    intro k9 hs
    obtain ⟨h16, h8, -⟩ := (ok.c40 k9).spine hs
    unfold vFA
    rw [rs h8, rs h16, rs ok.n8, r0, r1]
  unfold trOf
  rw [trV_congr (fun hf k9 k4 k6 => q (ok.elem.2 (fun h => absurd h hf) k9 k4 k6))
    (fun hf hz k9 k4 k6 => q (ok.elem.2 (fun _ => hz) k9 k4 k6)) (fun hf hz k7 => q (ok.elem.1 hf hz k7)) vfa]
  rw [hb, hsp, r3, r1, r0, r2, vp, vf, vk, vs, ea, vch]

end

theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁' adm₂' pub same h₁ h₂
  have adm₁ := adm_of adm₁'
  have adm₂ := adm_of adm₂'
  have same' : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => same p hp (fun h => h)
  obtain ⟨g₁, w₁, -⟩ := run_of he₁ adm₁
  obtain ⟨g₂, w₂, -⟩ := run_of he₂ adm₂
  obtain ⟨rfl, rfl⟩ := exec_unique h₁ w₁
  obtain ⟨rfl, rfl⟩ := exec_unique h₂ w₂
  have ht := trOf_same he₁ adm₁ adm₂ pub same'
  erw [project_reads, project_reads, project_writes, project_writes, project_calls, project_calls,
    project_steps, project_steps, ht, dataBytes_congr pub false, dataBytes_congr pub true, calls_congr pub]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Ssz.ARM64.ssz_value_level
