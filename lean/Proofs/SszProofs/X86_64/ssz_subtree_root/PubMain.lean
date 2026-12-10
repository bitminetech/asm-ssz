import SszProofs.X86_64.ssz_subtree_root.PubF3
import SszProofs.X86_64.ssz_subtree_root.PubHead

/-! `SubPubStep`: the two-run induction step of `ssz_subtree_root`.

Both runs decompose as head (19), then either the zero path (13) or count, work, leaf loop,
closing start, closing loop and end part; then the post part (8) and `ret`. Every branch is
taken the same way in both runs: `lo`, `count`, `depth`, the level mode (`Level` fields and
`Range` words, equal by agreement on `RdS`), the leaf counter `k`, the bit index `j`, and the
pending flag. Local parts have equal exact access lists (`XP`, `Two.of_xp`); the leaf calls
come from the induction hypothesis (`leaf_two`), the hash calls from
`ssz_hash_pair.publicTrace_ctx` (`hash_two`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

section
variable {n : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (X : Pair n e₁ e₂ m₁ m₂ a)
include X

/-- Two states whose memories are the entry memories off the stack and off the work area have
equal first 80 `level` bytes. -/
theorem Pair.lvEq_entry {v₁ v₂ : Cpu}
    (o₁ : ∀ p, ¬stack e₁ p → ¬Within a.work (workSize m₁ a.work) p → v₁.mem.read p = m₁ p)
    (o₂ : ∀ p, ¬stack e₂ p → ¬Within a.work (workSize m₂ a.work) p → v₂.mem.read p = m₂ p) : LvEq a v₁ v₂ := by
  intro i hi
  have lf := X.h₁.levelFits
  have w : Within a.level 80 (addr (a.level + i)) := by
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  have nw : ∀ {m : Bytes} {e : Env} {N : Nat}, Setup e m a N → ¬Within a.work (workSize m a.work) (addr (a.level + i)) :=
    fun {m} {e} {N} h => by
      have wf := h.workFits
      have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Apart levelSize at wl
      unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [o₁ _ (X.h₁.readable_not_stack (X.h₁.within_level i (by omega))) (nw X.h₁),
    o₂ _ (X.h₂.readable_not_stack (X.h₂.within_level i (by omega))) (nw X.h₂)]
  exact X.ag _ (Or.inr (Or.inl w))

/-- From two whole-run prefixes to label 90: the tail and the two whole runs. -/
theorem Pair.finish {g₁ g₂ : Cpu} (T : T2 e₁ e₂ m₁ m₂ a e₁.cpu g₁ e₂.cpu g₂) (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂)
    (lv : LvEq a g₁ g₂) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length ∧ LvEq a F₁ F₂ := by
  obtain ⟨tr₁, tr₂, k, P₁, P₂, S⟩ := T
  obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly, mF₁, mF₂⟩ := tail_two X.h₁ X.h₂ X.E x₁ x₂
  exact ⟨tr₁ ++ y₁, F₁, tr₂ ++ y₂, F₂, P₁.run.append Ry₁, by rw [P₁.closes]; exact Cy₁,
    P₂.run.append Ry₂, by rw [P₂.closes]; exact Cy₂, SameObs.run_app P₁.run P₂.run S Sy,
    by simp [P₁.len, P₂.len, Ly], fun i hi => by rw [mF₁, mF₂]; exact lv i hi⟩

/-- The two whole runs of `ssz_subtree_root` up to and with `ret`. -/
theorem Pair.pair :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length ∧ LvEq a F₁ F₂ := by
  have PN := X.PN
  have CZ := X.ctxZero_eq
  obtain ⟨u₁, u₂, T0, A₁, A₂, b₁, b₂⟩ := head_two X.h₁ X.h₂ X.E
  have hcnt := PN.cnt_eq
  have hlo := PN.lo
  rcases b₁ with ⟨hc₁, rip₁⟩ | ⟨hc₁, rip₁⟩ <;> rcases b₂ with ⟨hc₂, rip₂⟩ | ⟨hc₂, rip₂⟩
  · -- the main path
    obtain ⟨w₁, P1, W1⟩ := X.h₁.count_x A₁ rip₁ hc₁
    obtain ⟨w₂, P2, W2⟩ := X.h₂.count_x A₂ rip₂ hc₂
    rw [PN.dp] at P2
    have T1 : T2 e₁ e₂ m₁ m₂ a u₁ w₁ u₂ w₂ := Two.of_xp X.E P1 P2 (by rw [fs_same X.E])
    obtain ⟨v₁, Q1, cv₁, rv₁, bp₁, wz₁, o₁⟩ := X.h₁.work_x W1 hc₁
    obtain ⟨v₂, Q2, cv₂, rv₂, bp₂, wz₂, o₂⟩ := X.h₂.work_x W2 hc₂
    rw [PN.L] at Q2
    have T1' : T2 e₁ e₂ m₁ m₂ a w₁ v₁ w₂ v₂ := Two.of_xp X.E Q1 Q2 (by
      unfold Setup.workAcc; rw [PN.L, PN.lw_eq]; simp only [fs_same X.E])
    have s₁ : LSt e₁ m₁ a v₁ 0 (fun j => rootAt v₁.mem.read (subtreeSlotAt a.work j))
        (rootAt v₁.mem.read (hN m₁ a)) := ⟨cv₁, bp₁, fun j _ => rfl, rfl, wz₁⟩
    have s₂ : LSt e₂ m₂ a v₂ 0 (fun j => rootAt v₂.mem.read (subtreeSlotAt a.work j))
        (rootAt v₂.mem.read (hN m₂ a)) := ⟨cv₂, bp₂, fun j _ => rfl, rfl, wz₂⟩
    have lv0 := X.lvEq_entry o₁ o₂
    obtain ⟨x₁, x₂, G₁, G₂, g₁, g₂, TL, L1, L2, rx1, rx2, lvx⟩ :=
      leaf_loop_two X (mm m₁ a) (k := 0) (by omega) s₁ s₂ rv₁ rv₂ lv0
    obtain ⟨y₁, C1, Y1, ry1, oy1⟩ := X.h₁.close_start_x L1 rx1
    obtain ⟨y₂, C2, Y2, ry2, oy2⟩ := X.h₂.close_start_x L2 rx2
    have T3 : T2 e₁ e₂ m₁ m₂ a x₁ y₁ x₂ y₂ := Two.of_xp X.E C1 C2 (by rw [fs_same X.E])
    have lvy := lvx.keep (X.h₁.lvKeep_off oy1) (X.h₂.lvKeep_off oy2)
    obtain ⟨z₁, z₂, p', H₁, H₂, i₁, i₂, TC, Z1, Z2, rz1, rz2, lvz⟩ :=
      close_loop_two X (dp m₁ a) (j := 0) (by omega) Y1 Y2 ry1 ry2 lvy
    obtain ⟨f₁, F1, xf₁, lk₁⟩ := X.h₁.fin_x Z1 rz1
    obtain ⟨f₂, F2, xf₂, lk₂⟩ := X.h₂.fin_x Z2 rz2
    have T5 : T2 e₁ e₂ m₁ m₂ a z₁ f₁ z₂ f₂ := Two.of_xp X.E F1 F2 (by
      simp only [fs_same X.E]; rw [PN.hN_eq, PN.dp])
    exact X.finish (T0.append (T1.append (T1'.append (TL.append (T3.append (TC.append T5)))))) xf₁ xf₂
      (lvz.keep lk₁ lk₂)
  · exfalso; rw [hcnt, hlo] at hc₂; omega
  · exfalso; rw [hcnt, hlo] at hc₂; omega
  · -- the zero path
    obtain ⟨g₁, Z1, x₁, lk₁⟩ := X.h₁.zero_x A₁ rip₁
    obtain ⟨g₂, Z2, x₂, lk₂⟩ := X.h₂.zero_x A₂ rip₂
    have lv0 := X.lvEq_entry (v₁ := u₁) (v₂ := u₂) (fun p ns _ => A₁.off p ns) (fun p ns _ => A₂.off p ns)
    exact X.finish (T0.append (Two.of_xp X.E Z1 Z2 (by simp only [fs_same X.E]; rw [CZ, PN.dp]))) x₁ x₂
      (lv0.keep lk₁ lk₂)

end

end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference Ssz.Layout

/-- **The two-run induction step of `ssz_subtree_root`.** It takes the equality joint induction
`J` (the `ssz_level_leaf` callees run under their `EqualAt`). -/
theorem sub_pub (J : ∀ n, Joint n) : SubPubStep := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hμ₂ : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (SubtreeRoot.D m₂ a) a.node .subtree < n + 1 := by
    unfold SubtreeRoot.D; rw [measure4_same hD]; exact hμ
  have big : ∀ m, SubtreeRoot.entry m a → 704 ≤ bSub m a := fun m ent => by
    have := (sub_stackT ent).1
    have hl : 1 ≤ subLv m a := this
    unfold bSub tS; omega
  have h₁ : ssz_subtree_root.Setup e₁ m₁ a (bSub m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_subtree_root.Setup e₂ m₂ a (bSub m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L, lv⟩ :=
    (⟨J, ih, h₁, h₂, hμ, hμ₂, E, ag⟩ : ssz_subtree_root.Pair n e₁ e₂ m₁ m₂ a).pair
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  refine ⟨sameRun_of_obs S L, fun p hp => ?_⟩
  have lf := h₁.levelFits
  have hp1 : a.level ≤ p.toNat := hp.1
  have hp2 : p.toNat < a.level + 80 := hp.2
  have lf' : a.level + 96 ≤ 2 ^ 64 := lf
  have pl := p.isLt
  have pe : p = addr (a.level + (p.toNat - a.level)) := by
    apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pe]
  exact lv _ (by omega)

end Ssz.X86_64.MerkleRec
