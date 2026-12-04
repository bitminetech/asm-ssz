import SszProofs.RISCV64.ssz_value_level.Ref

/-! Under the entry, the admissible machine and `PartBelow`, the `Level` that the
RISC-V code computes is `valueLevelWalk`. `PartBelow` comes from the entry
(`LevelBounds.value_level_partBelow`, after `SlotFits` became strict). -/

namespace Ssz.RISCV64.ssz_value_level

open Ssz.Contract.ValueLevel
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)

theorem asm_eq {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    asmLevel m a (pubOf m a) = valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a) := by
  obtain ⟨i, F⟩ := dfacts ent
  have hsm := walk_small ent adm F
  have sv := ent.2.2.2.2.1
  have hpb' : PartBelow m a := Ssz.Proofs.ValueCover.value_level_partBelow m a ent
  unfold PartBelow at hpb'
  rw [nodeIndex_eq F] at sv hpb' ⊢
  have hn := node_eq F
  have hf := sv_facts hn sv.2.1
  obtain ⟨pk, ps, pc, -, pp, pf, -⟩ := pub_node (m := m) (a := a)
  have sfit := sv.2.2.2
  unfold SlotFits at sfit
  rw [hn] at sfit hpb'
  simp only [Option.getD_some] at sfit hpb'
  unfold valueLevelWalk at hsm ⊢
  rw [hn] at hsm ⊢
  simp only [Option.getD_some] at hsm ⊢
  unfold asmLevel
  rw [pk, ps, pc, pp, pf]
  simp only [kindContainer, kindVector, formPlace] at hsm hf hpb' sfit ⊢
  by_cases hf0 : (slotRef m a).form = 0
  · simp only [hf0, ne_eq, not_true_eq_false, if_false, if_true] at hsm hpb' sfit ⊢
    by_cases hs0 : (nodeAt m a.node).sszSize = 0
    · simp only [hs0, if_true, ne_eq, not_true_eq_false, if_false] at hsm hpb' ⊢
      have hk := hf.1 hf0 hs0
      refine Eq.trans (pt_eq F (vlPrologue (levelDepth (nodeAt m a.node).chunks)) (slotRef m a).p (slotB m a.slot) (by simp only [vlPrologue])
        (hpb' trivial trivial)
        (fun k9 k4 k6 => by rw [pk, ps, pf]; unfold usesElem; simp [hf0, hs0, k9, k4, k6])
        (fun k9 k4 k6 => by omega) hsm) ?_
      rfl
    · simp only [hs0, if_false, ne_eq, not_false_eq_true, if_true] at hsm ⊢
      by_cases k9 : (nodeAt m a.node).kind = 9
      · simp only [k9, if_true]; exact flx_eq F (vlPrologue (levelDepth (nodeAt m a.node).chunks)) (slotRef m a).p k9 (by simp only [vlPrologue])
      simp only [k9, if_false] at hsm ⊢
      by_cases k7 : (nodeAt m a.node).kind = 7
      · simp only [k7, if_true] at hsm ⊢
        exact el_eq F _ _ _ (.inl k7) (by rw [pk, ps, pf]; unfold usesElem; simp [hf0, hs0, k7]) hsm
      · simp only [k7, if_false] at hsm ⊢
        have := hsm (by simp [vlPacked, modePacked]); simp only [vlPacked] at this
        exact pk_eq _ _ _ this
  · simp only [hf0, ne_eq, not_false_eq_true, if_true] at hsm sfit ⊢
    by_cases k9 : (nodeAt m a.node).kind = 9
    · simp only [k9, if_true]; exact flx_eq F (vlPrologue (levelDepth (nodeAt m a.node).chunks)) (slotRef m a).p k9 (by simp only [vlPrologue])
    simp only [k9, if_false] at hsm ⊢
    obtain ⟨hz, hvf, hrest⟩ := hf.2 hf0
    obtain ⟨hoff, hk⟩ := hrest k9
    have h24 := vf24 F.all hn hz k9
    have hsmall := nested_small ent adm F (by simpa [formPlace] using hf0) (by omega) sfit.1
    refine Eq.trans (pt_eq F (vlPrologue (levelDepth (nodeAt m a.node).chunks)) ((slotRef m a).p + 8) (slotRef m a).p (by simp only [vlPrologue])
      (by unfold partOffset at hoff; omega)
      (fun _ k4 k6 => by rw [pk, ps, pf]; unfold usesElem; simp [hf0, k9, k4, k6])
      (fun _ k4 k6 => by omega) hsm) ?_
    rfl

end Ssz.RISCV64.ssz_value_level
