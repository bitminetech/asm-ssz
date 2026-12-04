import SszProofs.RISCV64.ssz_level_root.Mix

/-! `ssz_level_root` on RISC-V: one entry's `EqualAt` from the callee's (`step`). The joint
induction (MerkleRec.lean) supplies the callee's `EqualAt` for `ssz_subtree_root`; the call of
`ssz_hash_pair` uses its `equal`. -/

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

/-- **`ssz_level_root`, one entry.** From the `EqualAt` of `ssz_subtree_root` at stack bound
`b − 144` at every call memory that keeps the descriptor and every range address, `EqualAt` of
`ssz_level_root` at stack bound `b`, for any step bound that covers 51 instructions, one
`ssz_subtree_root` call and one `ssz_hash_pair` call. -/
theorem step {b : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hb : 144 + 576 ≤ b)
    (hbs : b ≤ spec.stackBound .riscv64 m a)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (stArgs a r))
    {sbR : Bytes → Args → Nat}
    (hsb : ∀ mc r, AgreeOn (descriptorBytes m a.desc) m mc → 51 + sbS mc (stArgs a r) + ssz_hash_pair.steps ≤ sbR m a) :
    EqualAt spec .riscv64 sbR (Root.machine b) m a := by
  intro e adm
  have adm' : Adm b e m a := adm
  obtain ⟨s, A0, g0, q0, st⟩ := toCall ent adm' (by omega)
  obtain ⟨out, A1, n1, cs1, g1, q1, hn1, hc1, P, hR⟩ := callSub ent adm' hb (fun mc h1 h2 => eqS mc _ h1 h2) st
  have h : After1 b e m a s out := ⟨st, P, hR⟩
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have hS := hsb (mcOf s) (sp1 e).toNat hD
  have key : ∃ u A n cs, Seg e.base e.cpu.mem out 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 12 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
    by_cases hm : (L m a).mixin = 0
    · obtain ⟨u, A, g, q, hu⟩ := pathZero ent adm' hb h hm
      exact ⟨u, A, 2, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, hu⟩
    · exact pathMix ent adm' hb h hm
  obtain ⟨u, A2, n2, cs2, g2, q2, hn2, hc2, hu⟩ := key
  obtain ⟨t, d, qf, E, chg⟩ := finish adm' (by omega) hu
  have D := ((g0.trans g1).trans g2).done d
  refine equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hbs ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact q0 x hx
    · exact q1 x hx
    · exact q2 x hx
    · exact qf x hx
  · have e1 : sbS (mcOf s) (subArgs e a) = sbS (mcOf s) (stArgs a (sp1 e).toNat) := rfl
    omega
  · intro c hc
    simp only [List.mem_append, List.nil_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hc1 c hc
    · exact hc2 c hc
    · exact absurd hc List.not_mem_nil
  · exact E.res.1

end Ssz.RISCV64.ssz_level_root
