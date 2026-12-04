import SszProofs.X86_64.ssz_active_fields_word.Equal
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! `Ssz.X86_64.ssz_active_fields_word.publicTrace`: the reads, writes, callees and the instruction
count depend only on the public entry state and the readable bytes. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference

theorem accP_congr (m₁ m₂ : Bytes) (out : Nat) :
    ∀ (n x : Nat), (∀ k < n, u64At m₁ (x + 32 * k + 24) = u64At m₂ (x + 32 * k + 24)) →
      accP m₁ out x n = accP m₂ out x n := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x h
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [accP, h0]
    rw [ih (x + 32) (fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show x + 32 * (k + 1) + 24 = x + 32 + 32 * k + 24 by omega] at this)]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A u64 of the descriptor is the same in two memories that agree on the readable bytes. -/
theorem u64_agree {m' : Bytes} (agree : ∀ p, readable m a p → m p = m' p) (y : Nat) (lo : a.desc ≤ y)
    (hi : y + 8 ≤ a.desc + (descriptorAt m a.desc).size) : u64At m y = u64At m' y := by
  have l := h.layout.1
  exact ssz_hash_pair.readLE_congr m m' y 8 (fun i hi' => agree _ (Or.inr (by
    unfold descriptorBytes Within
    show a.desc ≤ (nv (y + i)).toNat ∧ (nv (y + i)).toNat < a.desc + (descriptorAt m a.desc).size
    rw [toNat_ofNat_lt (by omega)]; omega)))

theorem accTop_agree {m' : Bytes} (agree : ∀ p, readable m a p → m p = m' p) (sp : Val) :
    accTop m a sp = accTop m' a sp := by
  obtain ⟨hl0, hle, hP, hpos⟩ := h.facts
  have l := h.layout
  have nin := h.node_in
  have eL : u64At m (a.node + 8) = u64At m' (a.node + 8) := h.u64_agree agree _ (by omega) (by omega)
  have eE : u64At m (a.node + 16) = u64At m' (a.node + 16) := h.u64_agree agree _ (by omega) (by omega)
  have eF : u64At m (a.desc + 24) = u64At m' (a.desc + 24) := h.u64_agree agree _ (by omega) (by omega)
  have hfa : (descriptorAt m a.desc).fieldAddr (El m a) =
      a.desc + (descriptorAt m a.desc).fieldsOffset + 32 * El m a := by
    unfold Descriptor.fieldAddr fieldStride; rfl
  have hX : (descriptorAt m' a.desc).fieldAddr (El m' a) = (descriptorAt m a.desc).fieldAddr (El m a) := by
    have e1 : (descriptorAt m' a.desc).fieldAddr (El m' a) =
        a.desc + u64At m' (a.desc + 24) + 32 * u64At m' (a.node + 16) := rfl
    have e2 : (descriptorAt m a.desc).fieldAddr (El m a) =
        a.desc + u64At m (a.desc + 24) + 32 * u64At m (a.node + 16) := rfl
    rw [e1, e2, ← eF, ← eE]
  have eLn : Ln m' a = Ln m a := eL.symm
  unfold accTop
  rw [hX, eLn]
  rw [accP_congr m m' a.out (Ln m a) ((descriptorAt m a.desc).fieldAddr (El m a))]
  intro k hk
  exact h.u64_agree agree _ (by omega) (by omega)

end Setup

/-- `ssz_active_fields_word` on x86-64: reads, writes, callees and the instruction count are the
same for two entries with the same public state and the same readable bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  obtain ⟨t₁, g₁, run₁, cl₁, -, -, -, acc₁, len₁, -, nc₁, -⟩ := h₁.final
  obtain ⟨t₂, g₂, run₂, cl₂, -, -, -, acc₂, len₂, -, nc₂, -⟩ := h₂.final
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
  have tr := h₁.accTop_agree (fun p hp => agree p hp id) (e₁.cpu.regs.get .rsp)
  have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
    rw [acc₁, acc₂, tr, hr]
  have hL : u64At m₁ (a.node + 8) = u64At m₂ (a.node + 8) :=
    h₁.u64_agree (fun p hp => agree p hp id) _ (by have := h₁.node_in; omega) (by have := h₁.node_in; omega)
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [nc₁, nc₂]
  · show t₁'.length = t₂'.length; rw [len₁, len₂]; unfold stepBound; rw [hL]

end Ssz.X86_64.ssz_active_fields_word
