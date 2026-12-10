import SszProofs.X86_64.ssz_child_level.PublicNarrow

/-! A narrow trace lemma of `ssz_value_level` for its call in `ssz_hash_tree_root`
(`sameRunD`): two runs whose memories agree on the descriptor, the first two `Ctx` words (the
`nodes` address) and the slot words at offsets 0 and 16 have the same reads, writes, calls and
step count; only the placement, the entry RSP and the stack bound must agree. The `sha`
ByteList and the last `Ctx` bytes, which `ssz_hash_tree_root` does not write before the call,
are not needed. Same proof as `publicTrace` with `trTop_agreeD`. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem node_desc (j : Nat) (hj : j < (D m a).nodesCount) (k : Nat) (hk : k < 72) :
    descriptorBytes m a.desc (BitVec.ofNat 64 ((D m a).nodeAddr j + k)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact within_of (by rw [← e]; exact l) (by omega) (by omega)

theorem ctx_w (k : Nat) (hk : k < 16) : Within a.ctx 16 (BitVec.ofNat 64 (a.ctx + k)) :=
  within_of (by have := h.ctxFits; omega) (by omega) (by omega)

/-- `trTop_agreeN` with agreement only on the descriptor and the first two `Ctx` words. -/
theorem trTop_agreeD {m' : Bytes} (agree : ∀ p, (descriptorBytes m a.desc p ∨ Within a.ctx 16 p) → m p = m' p)
    (eP : u64At m a.slot = u64At m' a.slot) (eF : u64At m (a.slot + 16) = u64At m' (a.slot + 16)) (sp : Val) :
    trTop (u64At m) a.ctx a.node a.slot a.level sp = trTop (u64At m') a.ctx a.node a.slot a.level sp := by
  have hn := h.node_index
  have nd : ∀ k, k + 8 ≤ 72 → u64At m (a.node + k) = u64At m' (a.node + k) := fun k hk =>
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
      rw [hn.2, Nat.add_assoc]; exact Or.inl (h.node_desc _ hn.1 _ (by omega))))
  have eK : u64At m a.node = u64At m' a.node := by simpa using nd 0 (by decide)
  have eC := nd 56 (by decide)
  have eS := nd 24 (by decide)
  have eE := nd 16 (by decide)
  have eX : u64At m a.ctx = u64At m' a.ctx :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (Or.inr (h.ctx_w j (by omega))))
  have eX8 : u64At m (a.ctx + 8) = u64At m' (a.ctx + 8) :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (Or.inr (by
      have := h.ctx_w (8 + j) (by omega); rwa [← Nat.add_assoc] at this)))
  have e8 := nd 8 (by decide)
  have tl : trL40 (u64At m) a.level a.node a.ctx sp = trL40 (u64At m') a.level a.node a.ctx sp := by
    simp only [trL40, flagsN, eC, e8, eE, eX8]
  by_cases k78 : K m a = 7 ∨ K m a = 8
  · have ef := h.elem_facts k78
    have en : ∀ k, k + 8 ≤ 72 → u64At m ((D m a).nodeAddr (u64At m (a.node + 16)) + k) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16)) + k) := fun k hk =>
      ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
        rw [Nat.add_assoc]; exact Or.inl (h.node_desc _ ef.1 _ (by omega))))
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
    · have hF : F m a = 0 := by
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

/-- Two runs of `ssz_value_level` from memories that agree on the descriptor, the first two `Ctx`
words and the slot words 0 and 16 have the same trace. -/
theorem sameRunD {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {f₁ f₂ : Cpu} {r₁ r₂ : Ssz.Contract.Run}
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a) (adm₁ : machine.admissible e₁ m₁ a)
    (adm₂ : machine.admissible e₂ m₂ a) (same : MerkleRec.SameEnv e₁ e₂)
    (agree : ∀ p, (descriptorBytes m₁ a.desc p ∨ Within a.ctx 16 p) → m₁ p = m₂ p)
    (eP : u64At m₁ a.slot = u64At m₂ a.slot) (eF : u64At m₁ (a.slot + 16) = u64At m₂ (a.slot + 16))
    (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) : MerkleRec.SameRun r₁ r₂ := by
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hr, hb⟩ := same
  obtain ⟨t₁, g₁, M₁, run₁, cl₁, -, -, -, -, acc₁, len₁, -, nc₁, -⟩ := h₁.final
  obtain ⟨t₂, g₂, M₂, run₂, cl₂, -, -, -, -, acc₂, len₂, -, nc₂, -⟩ := h₂.final
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
  have tr := h₁.trTop_agreeD agree eP eF (e₁.cpu.regs.get .rsp)
  have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
    rw [acc₁, acc₂, tr, hr]
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [nc₁, nc₂]
  · show t₁'.length = t₂'.length; rw [len₁, len₂, tr, hr]

end Ssz.X86_64.ssz_value_level
