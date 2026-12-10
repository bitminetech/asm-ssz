import SszProofs.RISCV64.ssz_level_root.MixHash

/-! `ssz_level_root` on RISC-V: one entry's `EqualAt` from the callees' (`step`). The joint
induction (MerkleRec.lean) supplies the `EqualAt` of `ssz_subtree_root` (depth below 64) and of
`ssz_progressive_root` (depth 64); the calls of `ssz_hash_pair` and `ssz_active_fields_word` use
their `equal`. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (prArgs)

/-- **`ssz_level_root`, one entry.** From the `EqualAt` of `ssz_subtree_root` (depth below 64) and
of `ssz_progressive_root` (depth 64), both at stack bound `b − 144`, at every call memory that
keeps the descriptor, `EqualAt` of `ssz_level_root` at stack bound `b`, for any step bound that
covers 57 instructions, one callee call, one `ssz_hash_pair` call and one
`ssz_active_fields_word` call (`afB`). -/
theorem step {b : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hb : 144 + 576 ≤ b)
    (hbs : b ≤ spec.stackBound .riscv64 m a)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (stArgs a r))
    {sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat}
    (eqP : ∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (prArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbP (Prog.machine (b - 144)) mc (prArgs a r))
    {sbR : Bytes → Args → Nat}
    (hsbS : ∀ mc r, AgreeOn (descriptorBytes m a.desc) m mc →
      57 + sbS mc (stArgs a r) + ssz_hash_pair.steps + afB ≤ sbR m a)
    (hsbP : ∀ mc r, AgreeOn (descriptorBytes m a.desc) m mc →
      57 + sbP mc (prArgs a r) + ssz_hash_pair.steps + afB ≤ sbR m a) :
    EqualAt spec .riscv64 sbR (Root.machine b) m a := by
  intro e adm
  have adm' : Adm b e m a := adm
  obtain ⟨u, A0, n0, cs0, g0, q0, hn0, hc0, h1⟩ : ∃ u A n cs, Seg e.base e.cpu.mem e.cpu 0 u 0 A n cs ∧
      (∀ x ∈ A, Q b e m a x) ∧ n + 29 + ssz_hash_pair.steps + afB ≤ sbR m a ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      After1 b e m a u := by
    by_cases hd : (L m a).depth = 64
    · obtain ⟨s, A0, g0, q0, st⟩ := toCallP ent adm' (by omega) hd
      obtain ⟨u, A1, n1, cs1, g1, q1, hn1, hc1, h1⟩ := afterProg ent adm' hb hd (fun mc h1 h2 => eqP mc _ h1 h2) st
      have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) :=
        fun p hp => keep_readable adm' (by omega) st.mem (Or.inl (Or.inl hp))
      have hS := hsbP (mcOf s) (sp1 e).toNat hD
      refine ⟨u, A0 ++ A1, 26 + n1, [] ++ cs1, g0.trans g1,
        fun x hx => (List.mem_append.mp hx).elim (q0 x) (q1 x), ?_, ?_, h1⟩
      · omega
      · intro c hc; rw [List.nil_append] at hc; exact hc1 c hc
    · obtain ⟨s, A0, g0, q0, st⟩ := toCall ent adm' (by omega) hd
      obtain ⟨u, A1, n1, cs1, g1, q1, hn1, hc1, h1⟩ := afterSub ent adm' hb hd (fun mc h1 h2 => eqS mc _ h1 h2) st
      have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) :=
        fun p hp => keep_readable adm' (by omega) st.mem (Or.inl (Or.inl hp))
      have hS := hsbS (mcOf s) (sp1 e).toNat hD
      have e1 : sbS (mcOf s) (subArgs e a) = sbS (mcOf s) (stArgs a (sp1 e).toNat) := rfl
      refine ⟨u, A0 ++ A1, 26 + n1, [] ++ cs1, g0.trans g1,
        fun x hx => (List.mem_append.mp hx).elim (q0 x) (q1 x), ?_, ?_, h1⟩
      · omega
      · intro c hc; rw [List.nil_append] at hc; exact hc1 c hc
  obtain ⟨t, A2, n2, cs2, g2, q2, hn2, hc2, hu⟩ : ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧
      (∀ x ∈ A, Q b e m a x) ∧ n ≤ 15 + ssz_hash_pair.steps + afB ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      AtFin b e m a t := by
    by_cases hm : (L m a).mixin = 0
    · obtain ⟨t, A, g, q, hu⟩ := pathZero ent adm' h1 hm
      exact ⟨t, A, 2, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, hu⟩
    · exact pathMix ent adm' hb h1 hm
  obtain ⟨t, d, qf, E, chg⟩ := finish adm' (by omega) hu
  have D := (g0.trans g2).done d
  refine equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hbs ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact q0 x hx
    · exact q2 x hx
    · exact qf x hx
  · omega
  · intro c hc
    simp only [List.mem_append, List.nil_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hc0 c hc
    · exact hc2 c hc
    · exact absurd hc List.not_mem_nil
  · exact E.res.1

end Ssz.RISCV64.ssz_level_root
