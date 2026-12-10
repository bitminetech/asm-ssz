import SszProofs.RISCV64.ssz_subtree_root.Close4

/-! `ssz_subtree_root`: one closing step (`closeStep`) and the closing loop by induction on
`depth − j` (`closeLoop`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (Frontier)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem closeStep (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU} (h : AtC b e m a F1 c0 j p u)
    (hj : j < dp m a) :
    ∃ v p' A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 19 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtC b e m a F1 c0 (j + 1) p' v := by
  have h2 : mm m a / 2 ^ j % 2 = 0 ∨ mm m a / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  cases p with
  | true =>
    rcases h2 with h2 | h2
    · obtain ⟨v, A, n, cs, g, q, hn, hc, h'⟩ := closeC ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, q, hn, hc, h'⟩
    · obtain ⟨v, A, n, cs, g, q, hn, hc, h'⟩ := closeB ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, q, hn, hc, h'⟩
  | false =>
    rcases h2 with h2 | h2
    · obtain ⟨v, A, g, q, h', -⟩ := closeD ent adm (by omega) h hj h2
      exact ⟨v, false, A, 8, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, h'⟩
    · obtain ⟨v, A, n, cs, g, q, hn, hc, h'⟩ := closeA ent adm hb hlt h hj h2
      exact ⟨v, true, A, n, cs, g, q, hn, hc, h'⟩

theorem closeLoop (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} :
    ∀ n j p u, dp m a - j = n → AtC b e m a F1 c0 j p u →
      ∃ v p' A s cs, Seg e.base e.cpu.mem u 0 v 0 A s cs ∧ (∀ x ∈ A, Q b e m a x) ∧
        s ≤ n * (19 + ssz_hash_pair.steps) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtC b e m a F1 c0 (dp m a) p' v := by
  intro n
  induction n with
  | zero =>
    intro j p u hn h
    have hj : j = dp m a := by have := h.hj; omega
    subst hj
    exact ⟨u, p, [], 0, [], Ssz.RISCV64.Seg.Seg.refl 0 h.mem.auth, fun x hx => absurd hx List.not_mem_nil,
      by omega, fun c hc => absurd hc List.not_mem_nil, h⟩
  | succ n ih =>
    intro j p u hn h
    obtain ⟨v, p', A, s, cs, g, q, hs, hc, h1⟩ := closeStep ent adm hb hlt h (by omega)
    obtain ⟨w, p'', A2, s2, cs2, g2, q2', hs2, hc2, h2⟩ := ih (j + 1) p' v (by omega) h1
    refine ⟨w, p'', A ++ A2, s + s2, cs ++ cs2, g.trans g2, ?_, ?_, ?_, h2⟩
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
