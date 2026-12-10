import SszProofs.RISCV64.ssz_progressive_root.Fold

/-! `ssz_progressive_root` on RISC-V: one entry's `EqualAt` from the `EqualAt` of `ssz_subtree_root`
at stack bound `b - 144` (`step`), for the joint induction of `MerkleRec`. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (spineLo spineFold spineWith zeroNode fold_init spineFold_correct spineLast_spec spineLast)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs)

set_option maxHeartbeats 6400000 in
/-- **`ssz_progressive_root`, one entry.** From the `EqualAt` of `ssz_subtree_root` at stack bound
`b - 144`, at every call memory that keeps the descriptor, `EqualAt` of `ssz_progressive_root` at stack
bound `b`, for any step bound that covers the entry, the first loop, up to 33 turns of the second
loop (each a sub call of at most `KS` steps and a hash call) and the exit. -/
theorem step {b : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hb : 144 + 576 ≤ b)
    (hbs : b ≤ spec.stackBound .riscv64 m a)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (stArgs a r t))
    {KS : Nat} (hKS : ∀ mc r t, AgreeOn (descriptorBytes m a.desc) m mc → sbS mc (stArgs a r t) ≤ KS)
    {sbP : Bytes → Args → Nat} (hsb : 1000 + 33 * (100 + KS + ssz_hash_pair.steps + 64) ≤ sbP m a) :
    EqualAt spec .riscv64 sbP (Prog.machine b) m a := by
  intro e adm
  have adm' : Adm b e m a := adm
  have hb1 : 144 ≤ b := by omega
  have hbS : b - 144 + 144 ≤ b := by omega
  have hbh : ssz_hash_pair.bound + 144 ≤ b := by unfold ssz_hash_pair.bound; omega
  have F := facts ent adm'
  obtain ⟨t, A, n, cs, g, q, hn, hc, hu⟩ : ∃ t A n cs, Seg e.base e.cpu.mem e.cpu 0 t 0 A n cs ∧
      (∀ x ∈ A, Q b e m a x) ∧ n ≤ 959 + 33 * (KS + ssz_hash_pair.steps) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      AtFin b e m a t := by
    by_cases hz : cnt m a ≤ lo m a
    · obtain ⟨s, A, n, g, q, hn, hf, -⟩ := zeroPath ent adm' hb1 hz
      exact ⟨s, A, n, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, hf⟩
    · have hlt : lo m a < cnt m a := by omega
      obtain ⟨s, k, A1, g1, q1, hs, -⟩ := enterS ent adm' hb1 hlt
      obtain ⟨v, k', A2, n2, g2, q2, hn2, hE⟩ := searchLoop ent adm' 32 (lo m a) (dp m a) k s (by
        have := Ssz.Reference.level_le_32 F.cntLt (show spineLo k < cnt m a by rw [← hs.inv.2.1]; exact hs.inv.2.2)
        omega) hs
      obtain ⟨m', hkm, hm32, hsl, hlt', hle'⟩ := spineLast_spec (cnt m a) F.cntLt (cnt m a - lo m a) (lo m a) (dp m a) k
        (Nat.le_refl _) hs.inv
      have hdk := hs.inv.1
      have hlok := hs.inv.2.1
      rw [hsl] at hE
      obtain ⟨w, A3, g3, q3, hF, -⟩ := entryF ent adm' hb1 hE (by omega)
      obtain ⟨x, A4, n4, cs4, g4, q4, hn4, hc4, hX⟩ := foldLoop ent adm' hb1 hbS hbh hKS eqS (m' - k) (spineLo m') (2 * m')
        k' zeroNode w (by omega) hF
      have hfold : spineFold (leafF m a) (cnt m a) (dp m a) (spineLo m') (2 * m') zeroNode =
          spineWith (leafF m a) (cnt m a) (lo m a) (dp m a) := by
        rw [hdk, hlok]
        exact spineFold_correct (leafF m a) (cnt m a) k (m' - k) m' _ _ _ (by omega) (fold_init _ hlt' hle')
      have hm33 : (m' - k + 1) * (19 + KS + ssz_hash_pair.steps) ≤ 33 * (19 + KS + ssz_hash_pair.steps) :=
        Nat.mul_le_mul_right _ (by omega)
      refine ⟨x, A1 ++ (A2 ++ (A3 ++ A4)), 21 + (n2 + (4 + n4)), [] ++ ([] ++ ([] ++ cs4)),
        g1.trans (g2.trans (g3.trans g4)), fun y hy => ?_, by omega, ?_,
        ⟨hX.pc, hX.regs.sp, hX.regs.r8, hX.regs.r27, hX.mem.slots, hX.mem.auth, hX.mem.chg,
          ⟨rfl, by rw [hX.out, hfold], hX.mem.walk, hX.mem.wsize⟩⟩⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact q1 y hy
        · rcases List.mem_append.mp hy with hy | hy
          · exact q2 y hy
          · rcases List.mem_append.mp hy with hy | hy
            · exact q3 y hy
            · exact q4 y hy
      · intro c hc'
        simp only [List.nil_append] at hc'
        exact hc4 c hc'
  obtain ⟨t', d, qf, E, chg, -⟩ := finish adm' hb1 hu
  have D := g.done d
  refine equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hbs ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact q x hx
    · exact qf x hx
  · omega
  · intro c hc'
    have : c ∈ cs := by simpa using hc'
    exact hc c this
  · exact E.res.1

end Ssz.RISCV64.ssz_progressive_root
