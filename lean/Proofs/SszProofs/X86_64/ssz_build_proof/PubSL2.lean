import SszProofs.X86_64.ssz_build_proof.PubSL1
import SszProofs.X86_64.ssz_build_proof.PubSubLv

/-! `SubLvEq`, proved: copy of `PairT.pairT` and `sub_pubT` (PubTSub4) that also returns that the
first 80 `level` bytes of the two final states are equal. The zero path and the closing part write
only `out` and the stack; the loops carry `LvEq` (`leaf_loop_twoT`, `close_loop_twoT`). -/

namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A part that keeps every byte outside `out` keeps the level. -/
theorem lvKeep_out {u v : Cpu} (off : ∀ p, ¬Within a.out 32 p → v.mem.read p = u.mem.read p) : LvKeep a u v :=
  fun i hi => by
    have lf := h.levelFits
    have of := h.outFits
    have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold Apart levelSize at ol
    refine off _ ?_
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega

end Setup

section
variable {n : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (X : PairT n e₁ e₂ m₁ m₂ a)
include X

theorem PairT.finishLv {g₁ g₂ : Cpu} (T : T2T e₁ e₂ m₁ m₂ a e₁.cpu g₁ e₂.cpu g₂) (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂)
    (lvg : LvEq a g₁ g₂) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length ∧ LvEq a F₁ F₂ := by
  obtain ⟨tr₁, tr₂, k, P₁, P₂, S⟩ := T
  obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly, mF₁, mF₂⟩ := tail_lv X.h₁ X.h₂ X.E x₁ x₂
  exact ⟨tr₁ ++ y₁, F₁, tr₂ ++ y₂, F₂, P₁.run.append Ry₁, by rw [P₁.closes]; exact Cy₁,
    P₂.run.append Ry₂, by rw [P₂.closes]; exact Cy₂, SameObs.run_app P₁.run P₂.run S Sy,
    by simp [P₁.len, P₂.len, Ly], fun i hi => by rw [mF₁, mF₂]; exact lvg i hi⟩

theorem PairT.pairLv :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length ∧ LvEq a F₁ F₂ := by
  have PNT := X.PNT
  have CZ := X.ctxZero_eqT
  obtain ⟨u₁, u₂, T0, A₁, A₂, b₁, b₂⟩ := head_two X.h₁ X.h₂ X.E
  have hcnt := PNT.cnt_eq
  have hlo := PNT.lo
  rcases b₁ with ⟨hc₁, rip₁⟩ | ⟨hc₁, rip₁⟩ <;> rcases b₂ with ⟨hc₂, rip₂⟩ | ⟨hc₂, rip₂⟩
  · -- the main path
    obtain ⟨w₁, P1, W1⟩ := X.h₁.count_x A₁ rip₁ hc₁
    obtain ⟨w₂, P2, W2⟩ := X.h₂.count_x A₂ rip₂ hc₂
    rw [PNT.dp] at P2
    have T1 : T2T e₁ e₂ m₁ m₂ a u₁ w₁ u₂ w₂ := Two.of_xp X.E P1 P2 (by rw [fs_same X.E])
    obtain ⟨v₁, Q1, cv₁, rv₁, bp₁, wz₁, o₁⟩ := X.h₁.work_x W1 hc₁
    obtain ⟨v₂, Q2, cv₂, rv₂, bp₂, wz₂, o₂⟩ := X.h₂.work_x W2 hc₂
    rw [PNT.L] at Q2
    have T1' : T2T e₁ e₂ m₁ m₂ a w₁ v₁ w₂ v₂ := Two.of_xp X.E Q1 Q2 (by
      unfold Setup.workAcc; rw [PNT.L, PNT.lw_eq]; simp only [fs_same X.E])
    have s₁ : LSt e₁ m₁ a v₁ 0 (fun j => rootAt v₁.mem.read (subtreeSlotAt a.work j))
        (rootAt v₁.mem.read (hN m₁ a)) := ⟨cv₁, bp₁, fun j _ => rfl, rfl, wz₁⟩
    have s₂ : LSt e₂ m₂ a v₂ 0 (fun j => rootAt v₂.mem.read (subtreeSlotAt a.work j))
        (rootAt v₂.mem.read (hN m₂ a)) := ⟨cv₂, bp₂, fun j _ => rfl, rfl, wz₂⟩
    have lv0 := X.lvEq_entryT o₁ o₂
    obtain ⟨x₁, x₂, G₁, G₂, g₁, g₂, TL, L1, L2, rx1, rx2, lvx⟩ :=
      leaf_loop_twoT X (mm m₁ a) (k := 0) (by omega) s₁ s₂ rv₁ rv₂ lv0
    obtain ⟨y₁, C1, Y1, ry1, oy1⟩ := X.h₁.close_start_x L1 rx1
    obtain ⟨y₂, C2, Y2, ry2, oy2⟩ := X.h₂.close_start_x L2 rx2
    have T3 : T2T e₁ e₂ m₁ m₂ a x₁ y₁ x₂ y₂ := Two.of_xp X.E C1 C2 (by rw [fs_same X.E])
    have lvy := lvx.keep (X.h₁.lvKeep_off oy1) (X.h₂.lvKeep_off oy2)
    obtain ⟨z₁, z₂, p', H₁, H₂, i₁, i₂, TC, Z1, Z2, rz1, rz2, lvz⟩ :=
      close_loop_twoT X (dp m₁ a) (j := 0) (by omega) Y1 Y2 ry1 ry2 lvy
    obtain ⟨f₁, F1, xf₁, qf₁⟩ := X.h₁.fin_lv Z1 rz1
    obtain ⟨f₂, F2, xf₂, qf₂⟩ := X.h₂.fin_lv Z2 rz2
    have T5 : T2T e₁ e₂ m₁ m₂ a z₁ f₁ z₂ f₂ := Two.of_xp X.E F1 F2 (by
      simp only [fs_same X.E]; rw [PNT.hN_eq, PNT.dp])
    exact X.finishLv (T0.append (T1.append (T1'.append (TL.append (T3.append (TC.append T5)))))) xf₁ xf₂ (lvz.keep (X.h₁.lvKeep_out qf₁) (X.h₂.lvKeep_out qf₂))
  · exfalso; rw [hcnt, hlo] at hc₂; omega
  · exfalso; rw [hcnt, hlo] at hc₂; omega
  · -- the zero path
    obtain ⟨g₁, Z1, x₁, qz₁⟩ := X.h₁.zero_lv A₁ rip₁
    obtain ⟨g₂, Z2, x₂, qz₂⟩ := X.h₂.zero_lv A₂ rip₂
    exact X.finishLv (T0.append (Two.of_xp X.E Z1 Z2 (by simp only [fs_same X.E]; rw [CZ, PNT.dp]))) x₁ x₂
      (((X.lvEq_entryT (fun p hs _ => A₁.off p hs) (fun p hs _ => A₂.off p hs)).keep
        (X.h₁.lvKeep_out qz₁) (X.h₂.lvKeep_out qz₂)))


end

end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference

/-- `SubLvEq`: two runs of `ssz_subtree_root` end with equal first 80 `level` bytes. -/
theorem _root_.Ssz.X86_64.ssz_build_proof.subLvEq : ssz_build_proof.SubLvEq := by
  intro m₁ a ent₁ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hμ : CallSite.Measure.measure (SubtreeRoot.D m₁ a) a.node .subtree <
      CallSite.Measure.measure (SubtreeRoot.D m₁ a) a.node .subtree + 1 := Nat.lt_succ_self _
  have hμ₂ : CallSite.Measure.measure (SubtreeRoot.D m₂ a) a.node .subtree <
      CallSite.Measure.measure (SubtreeRoot.D m₁ a) a.node .subtree + 1 := by
    unfold SubtreeRoot.D; rw [measure_same hD]; exact hμ
  have big : ∀ m, SubtreeRoot.entry m a → 704 ≤ MerkleTight.bS m a := fun m ent => by
    have := (CallSite.Bounds.sub_stack .x86_64 ent).1
    have hl : 1 ≤ lvS m a := this
    unfold MerkleTight.bS; omega
  have h₁ : ssz_subtree_root.Setup e₁ m₁ a (MerkleTight.bS m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_subtree_root.Setup e₂ m₂ a (MerkleTight.bS m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L, lv⟩ :=
    (⟨MerkleTight.jointT _, h₁, h₂, hμ, hμ₂, E, ag⟩ : ssz_subtree_root.PairT _ e₁ e₂ m₁ m₂ a).pairLv
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact lv

end Ssz.X86_64.MerkleRec
