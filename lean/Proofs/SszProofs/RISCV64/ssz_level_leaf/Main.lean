import SszProofs.RISCV64.ssz_level_leaf.PackedE
import SszProofs.RISCV64.ssz_level_leaf.ChildE
import SszProofs.RISCV64.ssz_level_leaf.ChildG

/-! `ssz_level_leaf` on RISC-V: one entry's `EqualAt` from the `EqualAt` of `ssz_level_root` on
the child (`step`). The joint induction (MerkleRec.lean) supplies it. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)

/-- **`ssz_level_leaf`, one entry.** -/
theorem step {b : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hb : 96 + 128 ≤ b)
    (hbs : b ≤ spec.stackBound .riscv64 m a)
    {sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat}
    (eqR : (L m a).mode ≠ Ssz.Layout.modePacked →
      Ssz.Reference.childGap (descriptorAt m a.desc) (L m a) (idx m a) = false →
      ∀ mc, Ssz.Contract.LevelRoot.entry mc (rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbR (Root.machine (b - 96)) mc (rootArgs m a))
    {K : Nat} (hK : (L m a).mode ≠ Ssz.Layout.modePacked →
      Ssz.Reference.childGap (descriptorAt m a.desc) (L m a) (idx m a) = false →
      ∀ mc, AgreeOn (descriptorBytes m a.desc) m mc → sbR mc (rootArgs m a) ≤ K)
    {sbL : Bytes → Args → Nat} (hsb : 720 ≤ sbL m a ∧ 720 + (400 + 11 * 2 ^ 64) + K ≤ sbL m a) :
    EqualAt spec .riscv64 sbL (Leaf.machine b) m a := by
  intro e adm
  have adm' : Adm b e m a := adm
  obtain ⟨A0, R0⟩ := pre ent adm' (by omega)
  obtain ⟨s0, g0, st0⟩ := R0.1 adm'.placed e.cpu (by
    have F := facts ent adm'
    refine ⟨adm'.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
    intro x v hx
    have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
        (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
        (23, e.cpu.reg 23), (10, BitVec.ofNat 64 a.ctx), (11, BitVec.ofNat 64 a.level),
        (12, BitVec.ofNat 64 a.index), (13, BitVec.ofNat 64 a.work), (14, BitVec.ofNat 64 a.out)]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
        ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
        ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
        ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩, ⟨by decide, by rw [← F.r14]; rfl⟩⟩) x v hx
    simpa using this)
  have key : ∃ u A n cs, Seg e.base e.cpu.mem s0 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      18 + n + 14 ≤ sbL m a ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
    have h5 : ssz_child_level.stepBound (fun p => s0.mem.read8 p) (Ssz.Proofs.Reference.CallSite.LeafCall.clArgs a) ≤
        400 + 11 * 2 ^ 64 := by
      unfold ssz_child_level.stepBound
      have := u64_lt (fun p => s0.mem.read8 p) (Ssz.Proofs.Reference.CallSite.LeafCall.clArgs a).index
      have := u64_lt (fun p => s0.mem.read8 p) (u64At (fun p => s0.mem.read8 p)
        ((Ssz.Proofs.Reference.CallSite.LeafCall.clArgs a).level + 16) + 8)
      omega
    by_cases hm : (L m a).mode = Ssz.Layout.modePacked
    · obtain ⟨u, A, n, g, q, hn, hu⟩ := pathPacked ent adm' (by omega) hm st0
      exact ⟨u, A, n, [], g, q, by omega, fun c hc => absurd hc List.not_mem_nil, hu⟩
    · by_cases hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = true
      · obtain ⟨u, A, n, cs, g, q, hn, hc, hu⟩ := pathGap ent adm' hb hm hg st0
        exact ⟨u, A, n, cs, g, q, by omega, hc, hu⟩
      · have hg' : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false := by simpa using hg
        obtain ⟨u, A, n, cs, g, q, hn, hc, hu⟩ := pathChild ent adm' hb hm hg' (eqR hm hg') (hK hm hg') st0
        exact ⟨u, A, n, cs, g, q, by omega, hc, hu⟩
  obtain ⟨u, A2, n2, cs2, g2, q2, hn2, hc2, hu⟩ := key
  obtain ⟨t, d, qf, E, chg⟩ := finish adm' (by omega) hu
  have D := (g0.trans g2).done d
  refine equalAt_of_done adm' D ?_ (by omega) ?_ E.res E.res.1 chg hbs ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q2 x hx
    · exact qf x hx
  · intro c hc
    simp only [List.mem_append, List.nil_append] at hc
    rcases hc with hc | hc
    · exact hc2 c hc
    · exact absurd hc List.not_mem_nil

end Ssz.RISCV64.ssz_level_leaf
