import SszProofs.X86_64.ssz_progressive_root.PubFold

/-! `ProgPubStep`: the two-run induction step of `ssz_progressive_root`.

Both runs are cut into the same parts with the same access lists and the same lengths: ENTER and the
head (21 instructions), the first loop (a function of the leaf count, `lo` and the first depth), the
store into the frame (2), then per turn of the second loop the argument block, the `ssz_subtree_root`
call, the hash argument block, the `ssz_hash_pair` call, the depth test and the step up, then the
end and `ret`. The local parts are `AP`s (exact access lists that depend only on RSP, the range, `out`
and `level`). The `ssz_subtree_root` call follows by the induction hypothesis (`PubS`: `call_sameLv`,
agreement `sub_agree`, which asks that the 80 `level` bytes of the two states agree: `LvE`; `PubS`
gives it back for the next turn), the `ssz_hash_pair` call by `ssz_hash_pair.publicTrace_ctx`
(agreement `hash_agree`). The step takes the equality joint induction `J` (the callees run under their
`EqualAt`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem headAcc_same (P : P2 e₁ e₂ m₁ m₂ a) : headAcc e₂ a = headAcc e₁ a := by
  unfold headAcc
  rw [enter_access e₁.cpu P.h₁.adm.live, enter_access e₂.cpu P.h₂.adm.live, P.rsp, P.fs2]

theorem slotAcc_same (P : P2 e₁ e₂ m₁ m₂ a) : slotAcc e₂ = slotAcc e₁ := by
  unfold slotAcc; rw [P.sp]

/-- The two whole runs of `ssz_progressive_root` up to and with `ret`. -/
theorem pair (J : ∀ n, Joint n) (n : Nat) (ih : QP n) (P : P2 e₁ e₂ m₁ m₂ a)
    (hμ₁ : measure4 (D m₁ a) a.node .progressive < n + 1) : Seg a e₁ e₂ e₁.cpu e₂.cpu := by
  have hμ₂ := P.mu n hμ₁
  by_cases hlt : lo0 m₁ a < cnt m₁ a
  · have hlt₂ : lo0 m₂ a < cnt m₂ a := by rw [P.lo_eq, P.cnt_eq]; exact hlt
    obtain ⟨t0₁, u₁, t1₁, f₁, t2₁, g₁, k₁, mm₁, k0₁, p0₁, p1₁, p2₁, hk₁, hsl₁, hd₁, hkm₁, hm32₁, hlt'₁, cg₁, lvm₁⟩ :=
      P.h₁.pre_ap hlt
    obtain ⟨t0₂, u₂, t1₂, f₂, t2₂, g₂, k₂, mm₂, k0₂, p0₂, p1₂, p2₂, hk₂, hsl₂, hd₂, hkm₂, hm32₂, hlt'₂, cg₂, lvm₂⟩ :=
      P.h₂.pre_ap hlt₂
    rw [P.cnt_eq, P.lo_eq, P.d0_eq] at hk₂ hsl₂
    rw [P.d0_eq] at hd₂
    have hmm : mm₂ = mm₁ := by
      have := hsl₁.symm.trans hsl₂
      simp only [Prod.mk.injEq] at this
      omega
    subst hmm
    have hk0 : k0₂ = k0₁ := by omega
    subst hk0
    have hkk : k₂ = k₁ := by rw [hk₂, hk₁]
    subst hkk
    refine Seg.consA p0₁ p0₂ (headAcc_same P).symm P.E (Seg.consA p1₁ p1₂ rfl P.E
      (Seg.consA p2₁ p2₂ (slotAcc_same P).symm P.E ?_))
    exact fold_two J n ih P hμ₁ (k := k0₂) hd₁ (mm₂ - k0₂) mm₂ (spineLo mm₂) (2 * mm₂) zeroNode zeroNode g₁ g₂ rfl hkm₁
      hm32₁ rfl rfl hlt'₁ cg₁ cg₂ (fun i hi => by rw [lvm₁ i hi, lvm₂ i hi]; exact (P.level80 i hi).symm)
  · have hle : cnt m₁ a ≤ lo0 m₁ a := by omega
    obtain ⟨t0₁, u₁, p0₁, c₁, br₁⟩ := P.h₁.head
    obtain ⟨t0₂, u₂, p0₂, c₂, br₂⟩ := P.h₂.head
    have lvu : LvE a u₁.mem u₂.mem := fun i hi => by
      rw [P.h₁.atC_level c₁ i hi, P.h₂.atC_level c₂ i hi]; exact (P.level80 i hi).symm
    rcases br₁ with ⟨hlt', _⟩ | ⟨_, rip₁⟩
    · omega
    rcases br₂ with ⟨hlt', _⟩ | ⟨_, rip₂⟩
    · rw [P.lo_eq, P.cnt_eq] at hlt'; omega
    refine Seg.consA p0₁ p0₂ (headAcc_same P).symm P.E ?_
    exact seg_exit P.h₁ P.h₂ P.E ⟨c₁.live, P.h₁.text_off2 c₁.off, c₁.df, rip₁, c₁.rsp, c₁.saved⟩
      ⟨c₂.live, P.h₂.text_off2 c₂.off, c₂.df, rip₂, c₂.rsp, c₂.saved⟩ lvu

end

end Ssz.X86_64.ssz_progressive_root

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.MeasureP

/-- **The two-run induction step of `ssz_progressive_root`**, from the equality joint induction. -/
theorem prog_pub (J : ∀ n, Joint n) : ProgPubStep := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have big : ∀ m, ProgressiveRoot.entry m a → 704 ≤ bProg m a := fun m ent => by
    have hl : 1 ≤ progLv m a := (prog_stackT ent).1
    unfold bProg tP; omega
  have P : ssz_progressive_root.P2 e₁ e₂ m₁ m₂ a :=
    ⟨⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩, ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩, E, ag⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L, Lv⟩ := ssz_progressive_root.pair J n ih P hμ
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  refine ⟨sameRun_of_obs S L, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := ssz_progressive_root.within_eq_addr (c := a.level) (n := 80) (hp : Ssz.Layout.Within a.level 80 p) (by have := P.h₁.levelFits; omega)
  exact Lv i hi

end Ssz.X86_64.MerkleRec
