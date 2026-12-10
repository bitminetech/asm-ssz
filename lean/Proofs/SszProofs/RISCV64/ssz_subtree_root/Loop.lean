import SszProofs.RISCV64.ssz_subtree_root.Merge4

/-! `ssz_subtree_root`: the merge loop by induction on `64 − j` (`mergeLoop`), one leaf turn
(`turn`), and the leaf loop by induction on `m − k` (`leafLoopRun`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (Frontier)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem mergeLoop (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {k : Nat} {Fk : Frontier} :
    ∀ n j u, 64 - j = n → AtM b e m a r0 k j Fk u →
      ∃ v A s cs, Seg e.base e.cpu.mem u 0 v 0 A s cs ∧ (∀ x ∈ A, Q b e m a x) ∧
        s ≤ n * (14 + ssz_hash_pair.steps) + 17 ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtL b e m a r0 (k + 1) v := by
  intro n
  induction n with
  | zero =>
    intro j u hn h
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨v, A, s, cs, g, q, hs, hc, hj, h'⟩ := mergeHash ent adm hb hlt h hbit
      omega
    · obtain ⟨v, A, s, g, q, hs, h'⟩ := mergeEnd ent adm (by omega) hlt h (by omega)
      exact ⟨v, A, s, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, h'⟩
  | succ n ih =>
    intro j u hn h
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨v, A, s, cs, g, q, hs, hc, hj, h'⟩ := mergeHash ent adm hb hlt h hbit
      obtain ⟨w, A2, s2, cs2, g2, q2', hs2, hc2, h2⟩ := ih (j + 1) v (by omega) h'
      refine ⟨w, A ++ A2, s + s2, cs ++ cs2, g.trans g2, ?_, ?_, ?_, h2⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact q x hx
        · exact q2' x hx
      · rw [Nat.succ_mul]; omega
      · intro c hc'
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact hc c hc'
        · exact hc2 c hc'
    · obtain ⟨v, A, s, g, q, hs, h'⟩ := mergeEnd ent adm (by omega) hlt h (by omega)
      exact ⟨v, A, s, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, h'⟩

/-- The steps of one leaf turn. -/
def turnSteps (KL : Nat) : Nat := KL + 64 * (14 + ssz_hash_pair.steps) + 27

/-- **One leaf turn.** -/
theorem turn (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat} {KL : Nat} (eqL : LeafEq sbL KL b m a) {r0 : Frontier × ByteArray} {k : Nat} {u : CPU} (h : AtL b e m a r0 k u)
    (hkm : k < mm m a) :
    ∃ v A s cs, Seg e.base e.cpu.mem u 0 v 0 A s cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      s ≤ turnSteps KL ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtL b e m a r0 (k + 1) v := by
  obtain ⟨v, A, s, cs, g, q, hs, hc, h1⟩ := turnLeaf ent adm hb hlt eqL h hkm
  obtain ⟨w, A2, s2, cs2, g2, q2', hs2, hc2, h2⟩ := mergeLoop ent adm hb hlt 64 0 v rfl h1
  refine ⟨w, A ++ A2, s + s2, cs ++ cs2, g.trans g2, ?_, ?_, ?_, h2⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact q x hx
    · exact q2' x hx
  · unfold turnSteps; omega
  · intro c hc'
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact hc c hc'
    · exact hc2 c hc'

/-- **The leaf loop**, from leaf `k` to leaf `m`. -/
theorem leafLoopRun (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat} {KL : Nat} (eqL : LeafEq sbL KL b m a) {r0 : Frontier × ByteArray} :
    ∀ n k u, mm m a - k = n → AtL b e m a r0 k u →
      ∃ v A s cs, Seg e.base e.cpu.mem u 0 v 0 A s cs ∧ (∀ x ∈ A, Q b e m a x) ∧
        s ≤ n * turnSteps KL ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtL b e m a r0 (mm m a) v := by
  intro n
  induction n with
  | zero =>
    intro k u hn h
    have hk : k = mm m a := by have := h.hk; omega
    subst hk
    exact ⟨u, [], 0, [], Ssz.RISCV64.Seg.Seg.refl 0 h.mem.auth, fun x hx => absurd hx List.not_mem_nil,
      by omega, fun c hc => absurd hc List.not_mem_nil, h⟩
  | succ n ih =>
    intro k u hn h
    obtain ⟨v, A, s, cs, g, q, hs, hc, h1⟩ := turn ent adm hb hlt eqL h (by omega)
    obtain ⟨w, A2, s2, cs2, g2, q2', hs2, hc2, h2⟩ := ih (k + 1) v (by omega) h1
    refine ⟨w, A ++ A2, s + s2, cs ++ cs2, g.trans g2, ?_, ?_, ?_, h2⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact q x hx
      · exact q2' x hx
    · rw [Nat.succ_mul]; omega
    · intro c hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact hc c hc'
      · exact hc2 c hc'

end

end Ssz.RISCV64.ssz_subtree_root
