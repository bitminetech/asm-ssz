import SszProofs.RISCV64.ssz_subtree_root.PubTwo

/-! The leaf call of `ssz_subtree_root` in the two runs: the two call memories agree on the
leaf's `RdL` (`rdL_two`), and after the call the first 80 bytes of `level` are equal again
(`lv_after`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (leafArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two leaf call memories agree on the leaf's `RdL`. -/
theorem rdL_two (P : PC b e₁ e₂ m₁ m₂ a) {u₁ u₂ s₁ s₂ : CPU} {k : Nat}
    (M₁ : MemOk b e₁ m₁ a s₁.mem) (M₂ : MemOk b e₂ m₂ a s₂.mem)
    (w₁ : s₁.mem = writes u₁.mem [(sp1 e₁ + 0x0, ofN (lo m₁ a) + ofN k)])
    (w₂ : s₂.mem = writes u₂.mem [(sp1 e₂ + 0x0, ofN (lo m₂ a) + ofN k)])
    (l₁ : ∀ i < 80, s₁.mem.read8 (addr (a.level + i)) = u₁.mem.read8 (addr (a.level + i)))
    (l₂ : ∀ i < 80, s₂.mem.read8 (addr (a.level + i)) = u₂.mem.read8 (addr (a.level + i)))
    (lv : LvEq a u₁ u₂) :
    ∀ p, RdL (fun q => s₁.mem.read8 q) (leafArgs m₁ a (sp1 e₁).toNat) p → s₁.mem.read8 p = s₂.mem.read8 p := by
  obtain ⟨d1, z1, sp1'⟩ := sharedM P.ent₁ P.adm₁ M₁.chg
  obtain ⟨d, z, sp⟩ := P.shared
  have mv : ∀ p, (descriptorBytes m₁ a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxZero m₁ a.ctx) (65 * 32) p ∨
      slotSpan (D m₁ a) m₁ a.node a.slot p) → s₁.mem.read8 p = s₂.mem.read8 p := by
    intro p hq
    have h2 : descriptorBytes m₂ a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxZero m₂ a.ctx) (65 * 32) p ∨
        slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rcases hq with hq | hq | hq | hq
      · exact Or.inl (by rw [d]; exact hq)
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (Or.inl (by rw [z]; exact hq)))
      · exact Or.inr (Or.inr (Or.inr (by show slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p; rw [sp]; exact hq)))
    have hr : RdS m₁ a p := by
      rcases hq with hq | hq | hq | hq
      · exact Or.inl hq
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (Or.inl hq))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))
    rw [keptS P.ent₁ P.adm₁ M₁.chg hq, keptS P.ent₂ P.adm₂ M₂.chg h2]
    exact P.ag p hr
  intro p hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · have hp' : descriptorBytes (fun q => s₁.mem.read8 q) a.desc p := hp
    exact mv p (Or.inl (by rw [← d1]; exact hp'))
  · exact mv p (Or.inr (Or.inl hp))
  · have hp' : Within (ctxZero (fun q => s₁.mem.read8 q) a.ctx) (65 * 32) p := hp
    exact mv p (Or.inr (Or.inr (Or.inl (by rw [← z1]; exact hp'))))
  · have hp' : Within a.level 80 p := hp
    obtain ⟨i, hi, rfl⟩ := within_eq' hp'
    rw [l₁ i hi, l₂ i hi]
    exact lv i hi
  · have hp' : Within (sp1 e₁).toNat 8 p := hp
    rw [w₁, w₂, P.lo_eq, P.sp1_eq]
    apply read8_one
    unfold Within at hp'
    generalize sp1 e₁ = S at hp' ⊢
    bv_omega
  · have hp' : slotSpan (descriptorAt (fun q => s₁.mem.read8 q) a.desc) (fun q => s₁.mem.read8 q) a.node a.slot p := hp
    exact mv p (Or.inr (Or.inr (Or.inr (by show slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p; rw [← sp1']; exact hp'))))

/-- After the leaf call the first 80 bytes of `level` are equal in the two runs. -/
theorem lv_after {s₁ s₂ out₁ out₂ : CPU} {ac : Ssz.Contract.LevelLeaf.Args} {st₁ st₂ : Nat} (hl : ac.level = a.level)
    (he : Ssz.Contract.LevelLeaf.entry (fun q => s₁.mem.read8 q) ac)
    (ag : ∀ p, RdL (fun q => s₁.mem.read8 q) ac p → s₁.mem.read8 p = s₂.mem.read8 p)
    (r₁ : Ssz.Contract.LevelLeaf.result (fun q => s₁.mem.read8 q) ac st₁ (fun q => out₁.mem.read8 q))
    (r₂ : Ssz.Contract.LevelLeaf.result (fun q => s₂.mem.read8 q) ac st₂ (fun q => out₂.mem.read8 q))
    (k₁ : ∀ i < 64, out₁.mem.read8 (addr (a.level + i)) = s₁.mem.read8 (addr (a.level + i)))
    (k₂ : ∀ i < 64, out₂.mem.read8 (addr (a.level + i)) = s₂.mem.read8 (addr (a.level + i)))
    (ls : LvEq a s₁ s₂) : LvEq a out₁ out₂ := by
  have r₂' := leaf_result_frameN he (fun p hp => (ag p hp).symm) r₂
  unfold Ssz.Contract.LevelLeaf.result at r₁
  simp only at r₁ r₂'
  obtain ⟨-, -, a1, a2, -⟩ := r₁
  obtain ⟨-, -, b1, b2, -⟩ := r₂'
  rw [hl] at a1 a2 b1 b2
  intro i hi
  by_cases h64 : i < 64
  · rw [k₁ i h64, k₂ i h64]; exact ls i hi
  · by_cases h72 : i < 72
    · have := byte_of_u64eq (a1.2.trans b1.2.symm) (i - 64) (by omega)
      rw [show a.level + 64 + (i - 64) = a.level + i by omega] at this
      exact this
    · have := byte_of_u64eq (a2.2.trans b2.2.symm) (i - 72) (by omega)
      rw [show a.level + 72 + (i - 72) = a.level + i by omega] at this
      exact this

end

end Ssz.RISCV64.ssz_subtree_root
