import SszProofs.RISCV64.ssz_subtree_root.PubCloseR

/-! The two-run step of `ssz_subtree_root` (`MerkleRec.sub_pub : SubPubStep`).

The two runs start from the same base and `sp` at memories that agree on `RdS`. They share
the public numbers `lo`, `count`, `depth` (`PC`), so they take the same path: the zero path,
or the setup, the leaf loop (`leafTwo`: each leaf call by the induction hypothesis, each hash
call by `hash_same`), the loop exit, the closing loop (`closeTwo`) and the end copy. Every
other access is a function of the base, `sp`, the arguments and the public numbers. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.Frame (AgreeOn)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The end state with the result (the last part of `subStep`). -/
theorem fin_of (hlt : lo m a < cnt m a) {u1 u2 u4 u5 : CPU} {p : Bool}
    (h2 : AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u1.mem) (Hm m a u1.mem)) (mm m a) u2)
    (h4 : AtC b e m a (Fm m a u2.mem) (closeRun (Fm m a u2.mem) (mm m a) (dp m a) 0 false (Hm m a u2.mem))
      (dp m a) p u4)
    (h5 : AtE b e m a u5)
    (hroot : rootAt (fun q => u5.mem.read8 q) a.out = (if p then Hm m a u4.mem else Fm m a u2.mem (dp m a))) :
    AtFin b e m a u5 := by
  refine ⟨h5.pc, h5.sp, h5.r8, h5.r27, h5.slots, h5.auth, h5.chg, ?_⟩
  refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a 0 _ (Fm m a u1.mem)
    (Hm m a u1.mem)).mpr ⟨rfl, ?_, h5.walk, h5.ws⟩
  rw [hroot]
  exact (res_walk hlt h2.inv h4.inv).symm

end

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two runs from the entry to the end state. -/
theorem key_two (P : PC b e₁ e₂ m₁ m₂ a) {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat} {KL : Nat} (eqL₁ : LeafEq sbL KL b m₁ a) (eqL₂ : LeafEq sbL KL b m₂ a) (pubL : PubLeaf b m₁ a) :
    ∃ u₁ u₂, Two e₁ e₂ e₁.cpu u₁ e₂.cpu u₂ ∧ AtFin b e₁ m₁ a u₁ ∧ AtFin b e₂ m₂ a u₂ ∧ LvEq a u₁ u₂ := by
  have hb := P.hb
  obtain ⟨s₁, g0₁, st₁⟩ := (pre_x P.ent₁ P.adm₁ (by omega)).1 P.adm₁.placed e₁.cpu (st0 P.ent₁ P.adm₁)
  obtain ⟨s₂, g0₂, st₂⟩ := (pre_x P.ent₂ P.adm₂ (by omega)).1 P.adm₂.placed e₂.cpu (st0 P.ent₂ P.adm₂)
  have T0 : Two e₁ e₂ e₁.cpu s₁ e₂.cpu s₂ := Two.of g0₁ g0₂ (by simp only [pre_x_A, ← P.hB, ← P.hSP]) rfl
  by_cases hle : cnt m₁ a ≤ lo m₁ a
  · have hle₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt_eq, P.lo_eq]; exact hle
    obtain ⟨u₁, g₁, -, f₁, z₁⟩ := pathZero_x P.ent₁ P.adm₁ (by omega) hle st₁
    obtain ⟨u₂, g₂, -, f₂, z₂⟩ := pathZero_x P.ent₂ P.adm₂ (by omega) hle₂ st₂
    have lF := (facts P.ent₁ P.adm₁).lF
    exact ⟨u₁, u₂, T0.trans (Two.of g₁ g₂ (by simp only [pathZero_x_A, ← P.hB, P.zero_eq, P.dp_eq]) rfl), f₁, f₂,
      fun i hi => by
        rw [z₁ i hi, z₂ i hi]
        exact P.ag _ (Or.inr (Or.inl (Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega))))⟩
  · have hlt : lo m₁ a < cnt m₁ a := by omega
    have hlt₂ := lo_lt₂ P hlt
    obtain ⟨u1₁, g1₁, -, -, h1₁, lv1₁⟩ := pathSetupT_x P.ent₁ P.adm₁ (by omega) hlt st₁
    obtain ⟨u1₂, g1₂, -, -, h1₂, lv1₂⟩ := pathSetupT_x P.ent₂ P.adm₂ (by omega) hlt₂ st₂
    try simp only [P.dp_eq, P.cnt_eq, P.lo_eq, P.L_eq] at g1₂
    have T1 := Two.of g1₁ g1₂ (by simp only [pathSetupT_x_A, sp1, ← P.hB, ← P.hSP, P.dp_eq, P.cnt_eq, P.lo_eq,
      P.L_eq]) rfl
    have lv1 : LvEq a u1₁ u1₂ := by
      intro i hi
      have lF := (facts P.ent₁ P.adm₁).lF
      rw [lv1₁ i hi, lv1₂ i hi]
      exact P.ag _ (Or.inr (Or.inl (Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega))))
    obtain ⟨u2₁, u2₂, T2, h2₁, h2₂, lv2⟩ := leafTwo P hlt eqL₁ eqL₂ pubL (mm m₁ a) 0 u1₁ u1₂ (by omega) h1₁ h1₂ lv1
    obtain ⟨u3₁, g3₁, -, h3₁, k3₁⟩ := exitLoop_x P.ent₁ P.adm₁ (by omega) hlt h2₁
    obtain ⟨u3₂, g3₂, -, h3₂, k3₂⟩ := exitLoop_x P.ent₂ P.adm₂ (by omega) hlt₂ h2₂
    have T3 := Two.of g3₁ g3₂ (by simp only [exitLoop_x_A, sp1, ← P.hB, ← P.hSP]) rfl
    have lv3 : LvEq a u3₁ u3₂ := fun i hi => by rw [k3₁ i hi, k3₂ i hi]; exact lv2 i hi
    obtain ⟨u4₁, u4₂, p, T4, h4₁, h4₂, lv4⟩ := closeTwo P hlt (dp m₁ a) 0 false u3₁ u3₂ (by omega) h3₁ h3₂ lv3
    cases p with
    | true =>
      obtain ⟨u5₁, g5₁, -, -, e5₁, r5₁, k5₁⟩ := pathEndT_x P.ent₁ P.adm₁ (by omega) h4₁
      obtain ⟨u5₂, g5₂, -, -, e5₂, r5₂, k5₂⟩ := pathEndT_x P.ent₂ P.adm₂ (by omega) h4₂
      exact ⟨u5₁, u5₂, (((T0.trans T1).trans T2).trans T3).trans (T4.trans (Two.of g5₁ g5₂
        (by simp only [pathEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eq]) rfl)),
        fin_of hlt h2₁ h4₁ e5₁ r5₁, fin_of hlt₂ h2₂ h4₂ e5₂ r5₂,
        fun i hi => by rw [k5₁ i hi, k5₂ i hi]; exact lv4 i hi⟩
    | false =>
      obtain ⟨u5₁, g5₁, -, -, e5₁, r5₁, k5₁⟩ := pathEndF_x P.ent₁ P.adm₁ (by omega) h4₁
      obtain ⟨u5₂, g5₂, -, -, e5₂, r5₂, k5₂⟩ := pathEndF_x P.ent₂ P.adm₂ (by omega) h4₂
      exact ⟨u5₁, u5₂, (((T0.trans T1).trans T2).trans T3).trans (T4.trans (Two.of g5₁ g5₂
        (by simp only [pathEndF_x_A, sp1, ← P.hB, ← P.hSP, P.dp_eq]) rfl)),
        fin_of hlt h2₁ h4₁ e5₁ r5₁, fin_of hlt₂ h2₂ h4₂ e5₂ r5₂,
        fun i hi => by rw [k5₁ i hi, k5₂ i hi]; exact lv4 i hi⟩

end

/-- **The two-run step of `ssz_subtree_root`.** -/
theorem _root_.Ssz.RISCV64.MerkleRec.sub_pub : SubPubStep := by
  intro b m₁ a ent₁ hb1 _hb2 eqL pubL m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  have hb : 128 + 576 ≤ b := Nat.le_trans (stackT_sub_hash (sub_stackT ent₁).1) hb1
  have P : PC b e₁ e₂ m₁ m₂ a := ⟨ent₁, ent₂, adm₁', adm₂', hb, hB, hSP, ag⟩
  obtain ⟨hdesc, -, -⟩ := P.shared
  have conv : ∀ mc, AgreeOn (descriptorBytes m₂ a.desc) m₂ mc → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc := by
    intro mc hag p hp
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl (Or.inl hp))).symm
  have eqL₁ : LeafEq sbLeaf (Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst KK
      (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m₁ a.desc) a.node)) b m₁ a :=
    ⟨eqL, fun mc ac hd hn hag => le_of_eq (by
      unfold sbLeaf lvL; rw [hd, hn, levelsOf_agree ent₁.1.1 hag])⟩
  have eqL₂ : LeafEq sbLeaf (Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst KK
      (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m₁ a.desc) a.node)) b m₂ a :=
    ⟨fun mc ac he hd hn hag => eqL mc ac he hd hn (conv mc hag),
      fun mc ac hd hn hag => eqL₁.2 mc ac hd hn (conv mc hag)⟩
  obtain ⟨u₁, u₂, ⟨A, n, cs, g₁, g₂⟩, f₁, f₂, lvE⟩ := key_two P eqL₁ eqL₂ pubL
  obtain ⟨d₁, dn₁, -, -, -, fm₁⟩ := finish adm₁' (by omega) f₁
  obtain ⟨d₂, dn₂, -, -, -, fm₂⟩ := finish adm₂' (by omega) f₂
  obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := g₁.done dn₁
  obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := g₂.done dn₂
  have u₁' := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂' := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁' u₂'
  obtain ⟨ho₁, rfl⟩ := u₁'
  obtain ⟨ho₂, rfl⟩ := u₂'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold Machine.accesses
    rw [da₁, da₂]
    simp only [finAcc, hB, hSP]
  · rw [dc₁, hB, dc₂]
  · rw [dl₁, dl₂]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := within_eq' hp
    rw [ho₁, ho₂, fm₁, fm₂]
    exact lvE i hi

end Ssz.RISCV64.ssz_subtree_root
