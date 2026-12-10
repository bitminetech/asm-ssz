import SszProofs.ARM64.ssz_active_fields_word.Equal

/-!
`Ssz.ARM64.ssz_active_fields_word.public_trace`: two calls from entries with the same public
machine state and the same readable bytes have the same events, so the same reads, writes,
calls and step count. The only loads that shape the events are `node.length`, `node.element`,
`ctx.fields` and the `flags` of the field records; all are readable bytes.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ActiveFieldsWord

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem flags_same (P : BitVec 64 → Prop) (M₁ M₂ : Memory) (h : ∀ A, AfRd8 P A → M₁.read64 A = M₂.read64 A) :
    ∀ n A, FlagsFoot P M₁ n A → flagsList M₁ n A = flagsList M₂ n A
  | 0, _, _ => rfl
  | n + 1, A, hf => by
    obtain ⟨h1, _, h3⟩ := hf
    simp only [flagsList]
    rw [h _ h1, flags_same P M₁ M₂ h n (A + 32#64) h3]

theorem loopTr_congr (base S O : BitVec 64) (M₁ M₂ : Memory) :
    ∀ n A, flagsList M₁ n A = flagsList M₂ n A → loopTr base S O M₁ n A = loopTr base S O M₂ n A
  | 0, _, _ => rfl
  | n + 1, A, h => by
    simp only [flagsList, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := loopTr_congr base S O M₁ M₂ n (A + 32#64) h2
    simp only [loopTr, h1, h3]

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem trAF_same (he₁ : entry m₁ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    trAF e₁.base e₁.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.out)
        e₁.state.mem =
      trAF e₂.base e₂.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.out)
        e₂.state.mem := by
  obtain ⟨hb, -, -, -, hsp, -⟩ := pub
  obtain ⟨hC, hE, hL, hfl⟩ := reads_of he₁ adm₁
  have rs : ∀ {A : BitVec 64}, AfRd8 (readable m₁ a) A → e₁.state.mem.read64 A = e₂.state.mem.read64 A :=
    fun {A} h => read64_congr fun k hk => by
      rw [adm₁.memory, adm₂.memory]
      exact same _ (h _ (within_offset A k 8 hk (by omega)))
  have h8 := rs hL
  have hF : firstRec e₁.state.mem (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) =
      firstRec e₂.state.mem (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) := by
    unfold firstRec
    rw [rs hC, rs hE]
  have flags := flags_same (readable m₁ a) e₁.state.mem e₂.state.mem (fun A hA => rs hA) _ _ hfl
  have lt := loopTr_congr e₂.base e₂.state.sp (BitVec.ofNat 64 a.out) e₁.state.mem e₂.state.mem _ _ flags
  unfold trAF
  rw [hb, hsp, ← h8, ← hF, lt]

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
  have ht := trAF_same he₁ adm₁ adm₂ pub same'
  have key : ∀ (T₁ T₂ : List Event) (g₁ g₂ : Arm64.State), T₁ = T₂ →
      (project e₁ g₁ T₁).reads = (project e₂ g₂ T₂).reads ∧
      (project e₁ g₁ T₁).writes = (project e₂ g₂ T₂).writes ∧
      (project e₁ g₁ T₁).calls = (project e₂ g₂ T₂).calls ∧
      (project e₁ g₁ T₁).steps = (project e₂ g₂ T₂).steps := by
    intro T₁ T₂ g₁ g₂ h
    subst h
    exact ⟨dataBytes_congr pub false _, dataBytes_congr pub true _, calls_congr pub _, rfl⟩
  exact key _ _ _ _ ht

end Ssz.ARM64.ssz_active_fields_word
