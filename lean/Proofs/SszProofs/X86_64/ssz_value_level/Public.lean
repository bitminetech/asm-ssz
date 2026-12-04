import SszProofs.X86_64.ssz_value_level.NoWrap
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! `Ssz.X86_64.ssz_value_level.publicTrace`: the reads, writes, callees and the
instruction count depend only on the public entry state and the readable bytes. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

theorem tr30_congr (r₁ r₂ : Nat → Nat) (lv ea : Nat) (sp : Val) (h24 : r₁ (ea + 24) = r₂ (ea + 24))
    (h0 : r₁ ea = r₂ ea) : tr30 r₁ lv ea sp = tr30 r₂ lv ea sp := by
  unfold tr30; rw [h24, h0]

theorem trTop_congr (r₁ r₂ : Nat → Nat) (ctx node slot lv : Nat) (sp : Val)
    (eF : r₁ (slot + 16) = r₂ (slot + 16)) (eP : r₁ slot = r₂ slot) (eK : r₁ node = r₂ node)
    (eC : r₁ (node + 56) = r₂ (node + 56)) (eS : r₁ (node + 24) = r₂ (node + 24))
    (tp : trPart r₁ lv node ctx sp = trPart r₂ lv node ctx sp)
    (tl : trL40 r₁ lv node ctx sp = trL40 r₂ lv node ctx sp)
    (t30 : r₁ node = 7 → tr30 r₁ lv (r₁ (node + 16) * 72 + r₁ ctx) sp = tr30 r₂ lv (r₂ (node + 16) * 72 + r₂ ctx) sp) :
    trTop r₁ ctx node slot lv sp = trTop r₂ ctx node slot lv sp := by
  unfold trTop trTail
  rw [tp, tl, eF, eP, eC, eS]
  by_cases k7 : r₁ node = 7
  · rw [t30 k7, eK]
  · have k7' : r₂ node ≠ 7 := by rw [← eK]; exact k7
    simp only [eK, k7', if_false]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem u64_agree {m' : Bytes} (agree : ∀ p, readable m a p → m p = m' p) (x : Nat)
    (hr : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + j))) : u64At m x = u64At m' x :=
  ssz_hash_pair.readLE_congr m m' x 8 (fun i hi => agree _ (hr i hi))

/-- The access list of the run is the same for a memory that agrees on the readable bytes. -/
theorem trTop_agree {m' : Bytes} (agree : ∀ p, readable m a p → m p = m' p) (sp : Val) :
    trTop (u64At m) a.ctx a.node a.slot a.level sp = trTop (u64At m') a.ctx a.node a.slot a.level sp := by
  have hn := h.node_index
  have nd : ∀ k, k + 8 ≤ 72 → u64At m (a.node + k) = u64At m' (a.node + k) := fun k hk =>
    h.u64_agree agree _ (fun j hj => by rw [hn.2, Nat.add_assoc]; exact h.readable_node _ hn.1 _ (by omega))
  have sl : ∀ k, k + 8 ≤ 32 → u64At m (a.slot + k) = u64At m' (a.slot + k) := fun k hk =>
    h.u64_agree agree _ (fun j hj => by rw [Nat.add_assoc]; exact h.readable_slot _ (by omega))
  have eF := sl 16 (by decide)
  have eP : u64At m a.slot = u64At m' a.slot := by simpa using sl 0 (by decide)
  have eK : u64At m a.node = u64At m' a.node := by simpa using nd 0 (by decide)
  have eC := nd 56 (by decide)
  have eS := nd 24 (by decide)
  have eE := nd 16 (by decide)
  have eX : u64At m a.ctx = u64At m' a.ctx :=
    h.u64_agree agree _ (fun j hj => h.readable_ctx j (by omega))
  have eX8 : u64At m (a.ctx + 8) = u64At m' (a.ctx + 8) :=
    h.u64_agree agree _ (fun j hj => by rw [Nat.add_assoc]; exact h.readable_ctx (8 + j) (by omega))
  have e8 := nd 8 (by decide)
  have tl : trL40 (u64At m) a.level a.node a.ctx sp = trL40 (u64At m') a.level a.node a.ctx sp := by
    simp only [trL40, flagsN, eC, e8, eE, eX8]
  by_cases k78 : K m a = 7 ∨ K m a = 8
  · have ef := h.elem_facts k78
    have en : ∀ k, k + 8 ≤ 72 → u64At m ((D m a).nodeAddr (u64At m (a.node + 16)) + k) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16)) + k) := fun k hk =>
      h.u64_agree agree _ (fun j hj => by rw [Nat.add_assoc]; exact h.readable_node _ ef.1 _ (by omega))
    have e24 := en 24 (by decide)
    have e0 : u64At m ((D m a).nodeAddr (u64At m (a.node + 16))) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16))) := by simpa using en 0 (by decide)
    rw [← ef.2] at e24 e0
    have t30 : tr30 (u64At m) a.level (u64At m (a.node + 16) * 72 + u64At m a.ctx) sp =
        tr30 (u64At m') a.level (u64At m' (a.node + 16) * 72 + u64At m' a.ctx) sp := by
      rw [tr30_congr _ _ _ _ _ e24 e0, eE, eX]
    apply trTop_congr _ _ _ _ _ _ _ eF eP eK eC eS _ tl (fun _ => t30)
    unfold trPart; rw [tl, t30, eK]
  · have kk : ∀ x : Nat, x = u64At m a.node → x ≠ 7 ∧ x ≠ 8 := fun x hx => by
      subst hx; exact ⟨fun c => k78 (Or.inl c), fun c => k78 (Or.inr c)⟩
    have k7 := (kk _ rfl).1
    by_cases kp : K m a = 4 ∨ K m a = 6 ∨ K m a = 9
    · have k' : u64At m' a.node = 4 ∨ u64At m' a.node = 6 ∨ u64At m' a.node = 9 := by rw [← eK]; exact kp
      apply trTop_congr _ _ _ _ _ _ _ eF eP eK eC eS _ tl (fun c => absurd c k7)
      unfold trPart; rw [eK]
      rcases k' with k | k | k <;> simp [k, tl]
    · -- not a part kind: the slot is in place with a fixed size, and no part is read
      have hF : F m a = 0 := by
        by_contra hF
        by_cases k9 : K m a = 9
        · exact kp (Or.inr (Or.inr k9))
        · have := ((h.slot_nested hF).2.2.2 k9).2; omega
      have hS : u64At m (a.node + 24) ≠ 0 := by
        intro hS
        have := (h.slot_place_part hF hS).2.2; omega
      have k9 : u64At m a.node ≠ 9 := fun c => kp (Or.inr (Or.inr c))
      have hF' : u64At m' (a.slot + 16) = 0 := by rw [← eF]; exact hF
      have hS' : u64At m' (a.node + 24) ≠ 0 := by rw [← eS]; exact hS
      have k9' : u64At m' a.node ≠ 9 := by rw [← eK]; exact k9
      have k7' : u64At m' a.node ≠ 7 := by rw [← eK]; exact k7
      have hF0 : u64At m (a.slot + 16) = 0 := hF
      unfold trTop trTail
      simp only [hF0, hF', hS, hS', k9, k9', k7, k7', ne_eq, not_true_eq_false, if_false, eC, eP]

end Setup

theorem calls_none_eq {e : Env} {f : X86.Cpu} {tr : List (Val × Instr)} (h : Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = []) :
    (project e f tr).calls = [] := h

/-- `ssz_value_level` on x86-64: reads, writes, callees and the instruction count are the same
for two entries with the same public state and the same readable bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  obtain ⟨t₁, g₁, M₁, run₁, cl₁, -, -, -, -, acc₁, len₁, -, nc₁, -⟩ := h₁.final
  obtain ⟨t₂, g₂, M₂, run₂, cl₂, -, -, -, -, acc₂, len₂, -, nc₂, -⟩ := h₂.final
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
  have tr := h₁.trTop_agree (fun p hp => agree p hp id) (e₁.cpu.regs.get .rsp)
  have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
    rw [acc₁, acc₂, tr, hr]
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [nc₁, nc₂]
  · show t₁'.length = t₂'.length; rw [len₁, len₂, tr, hr]

end Ssz.X86_64.ssz_value_level
