import SszProofs.RISCV64.ssz_progressive_root.PubE

/-! `ssz_progressive_root` public trace step of the joint induction: `MerkleRec.prog_pub : ProgPubStep`.
Two runs from the same base and `sp` at memories that agree on `RdP` take the same branches (the
count, `lo` and depth are equal), run the same fixed code between the calls, their `ssz_subtree_root`
calls have the same trace (the callee's public step, the call memories agree on `RdS`; the walk
fields of `level` stay equal), and their `ssz_hash_pair` calls have the same trace. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (SearchInv spineLast spineLo spineFold spineWith zeroNode spineFold_correct spineLast_spec fold_init)
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem atFin_of_X {acc : ByteArray} {x : CPU} (hX : AtX b e m a acc x)
    (h : acc = spineWith (leafF m a) (cnt m a) (lo m a) (dp m a)) : AtFin b e m a x :=
  ⟨hX.pc, hX.regs.sp, hX.regs.r8, hX.regs.r27, hX.mem.slots, hX.mem.auth, hX.mem.chg,
    ⟨rfl, by rw [hX.out, h], hX.mem.walk, hX.mem.wsize⟩⟩

theorem foldEq (ent : entry m a) (adm : Adm b e m a) {k : Nat} (hi : SearchInv (cnt m a) (lo m a) (dp m a) k) :
    ∃ m', spineLast (cnt m a) (lo m a) (dp m a) = (spineLo m', 2 * m') ∧ k ≤ m' ∧
      spineFold (leafF m a) (cnt m a) (dp m a) (spineLo m') (2 * m') zeroNode =
        spineWith (leafF m a) (cnt m a) (lo m a) (dp m a) := by
  have F := facts ent adm
  obtain ⟨m', hkm, hm32, hsl, hlt', hle'⟩ := spineLast_spec (cnt m a) F.cntLt (cnt m a - lo m a) (lo m a) (dp m a) k
    (Nat.le_refl _) hi
  have hdk := hi.1
  have hlok := hi.2.1
  refine ⟨m', hsl, by omega, ?_⟩
  rw [hdk, hlok]
  exact spineFold_correct (leafF m a) (cnt m a) k (m' - k) m' _ _ _ (by omega) (fold_init _ hlt' hle')

theorem lvBase (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∀ p, Within a.level 80 p → (writes e.cpu.mem (enterWrites e.cpu)).read8 p = m p := by
  intro p hp
  have hlev : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlv : Within a.level levelSize p := by
    unfold Within at hp ⊢
    have : levelSize = 96 := rfl
    omega
  rw [writes_keep_stack (enter_stack adm hb) (rd_notStack adm (Or.inr (Or.inl hlv)))]
  exact adm.memory p

/-- After the loop-1 states, the first 80 bytes of `level` are those of the entry memory. -/
theorem lvChain (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {s v w : CPU}
    (hs : s.mem = writes e.cpu.mem (enterWrites e.cpu)) (hv : v.mem = s.mem)
    (hw : ∀ p, ¬Within a.out 32 p → w.mem.read8 p = v.mem.read8 p) :
    ∀ p, Within a.level 80 p → w.mem.read8 p = m p := by
  intro p hp
  have hlev : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlv : Within a.level levelSize p := by
    unfold Within at hp ⊢
    have : levelSize = 96 := rfl
    omega
  rw [hw p (fun h2 => nw hlev h2 hlv), hv, hs,
    writes_keep_stack (enter_stack adm hb) (rd_notStack adm (Or.inr (Or.inl hlv)))]
  exact adm.memory p

end

/-- The traces of two runs that finish with the same access list. -/
theorem same_of_pr {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {b : Nat} (hB : e₁.base = e₂.base)
    (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) (adm₁ : Adm b e₁ m₁ a) (adm₂ : Adm b e₂ m₂ a) (hb1 : 144 ≤ b)
    {u₁ u₂ : CPU} {n : Nat} {cs : List String} (P : Pr e₁ e₂ e₁.cpu e₂.cpu u₁ u₂ n cs)
    (f₁ : AtFin b e₁ m₁ a u₁) (f₂ : AtFin b e₂ m₂ a u₂)
    (hLv : ∀ p, Within a.level 80 p → u₁.mem.read8 p = u₂.mem.read8 p)
    {n₁ n₂ : Nat} {o₁ o₂ : CPU} {t₁ t₂ : List Event}
    (run₁ : runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁)) (run₂ : runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    SameT e₁.base t₁ t₂ ∧ ∀ p, Within a.level 80 p → o₁.mem.read8 p = o₂.mem.read8 p := by
  obtain ⟨A, g₁, g₂⟩ := P
  obtain ⟨x₁, d₁, -, -, -, hm₁⟩ := finish adm₁ hb1 f₁
  obtain ⟨x₂, d₂, -, -, -, hm₂⟩ := finish adm₂ hb1 f₂
  obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := g₁.done d₁
  obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := g₂.done d₂
  have u₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨ho₁, rfl⟩ := u₁
  obtain ⟨ho₂, rfl⟩ := u₂
  refine ⟨⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
  · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
    rw [da₁, da₂]
    simp only [finAcc, hB, hSP]
  · rw [dc₁, hB, dc₂]
  · rw [dl₁, dl₂]
  · rw [ho₁, ho₂, hm₁, hm₂]; exact hLv p hp

/-- **The two-run step of `ssz_progressive_root`.** -/
theorem _root_.Ssz.RISCV64.MerkleRec.prog_pub : ProgPubStep := by
  intro b m₁ a ent₁ hb _hbs eqS pubS m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  have T : Two b e₁ e₂ m₁ m₂ a := ⟨ent₁, ent₂, adm₁', adm₂', hB, hSP, ag⟩
  obtain ⟨hl1, -⟩ := prog_stackT ent₁
  have hb1' : tP (lvP m₁ a) ≤ b := hb
  have hbb : 144 + 576 ≤ b := by unfold tP at hb1'; omega
  have hb1 : 144 ≤ b := by omega
  have hbS : b - 144 + 144 ≤ b := by omega
  have hbh : ssz_hash_pair.bound + 144 ≤ b := by unfold ssz_hash_pair.bound; omega
  have hdesc := T.shared.1
  have eqS₂ : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) →
      AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (stArgs a r t) := by
    intro mc r t he hag
    refine eqS mc r t he (fun p hp => ?_)
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl (Or.inl hp))).symm
  have F := facts ent₁ adm₁'
  by_cases hz : cnt m₁ a ≤ lo m₁ a
  · have hz₂ : cnt m₂ a ≤ lo m₂ a := by rw [T.cnt, T.lo]; exact hz
    obtain ⟨s₁, g₁, -, -, f₁, k₁⟩ := zeroPath_x ent₁ adm₁' hb1 hz
    obtain ⟨s₂, g₂, -, -, f₂, k₂⟩ := zeroPath_x ent₂ adm₂' hb1 hz₂
    exact same_of_pr hB hSP adm₁' adm₂' hb1
      (Pr.mk' g₁ g₂ (by simp only [zeroPath_x_A, hB, hSP]) rfl rfl) f₁ f₂
      (fun p hp => by
        rw [k₁ p (fun h2 => nw (ent₁.2.2.2.2.2.2.2.2.2.2.2.2.1) h2 (by unfold Within at hp ⊢; have : levelSize = 96 := rfl; omega)),
          k₂ p (fun h2 => nw (ent₂.2.2.2.2.2.2.2.2.2.2.2.2.1) h2 (by unfold Within at hp ⊢; have : levelSize = 96 := rfl; omega)),
          lvBase ent₁ adm₁' hb1 p hp, lvBase ent₂ adm₂' hb1 p hp]
        exact ag p (Or.inr (Or.inl hp))) run₁ run₂
  · have hlt : lo m₁ a < cnt m₁ a := by omega
    have hlt₂ : lo m₂ a < cnt m₂ a := by rw [T.cnt, T.lo]; exact hlt
    obtain ⟨s₁, k₁, g₁, -, hs₁, hsm₁⟩ := enterS_x ent₁ adm₁' hb1 hlt
    obtain ⟨s₂, k₂, g₂, -, hs₂o, hsm₂⟩ := enterS_x ent₂ adm₂' hb1 hlt₂
    have hs₂ := hs₂o
    rw [T.lo, T.dp] at hs₂
    have hk : k₂ = k₁ := by
      have h1 := hs₁.inv.1
      have h2 := hs₂.inv.1
      omega
    subst hk
    have PA : Pr e₁ e₂ e₁.cpu e₂.cpu s₁ s₂ 21 [] :=
      Pr.mk' g₁ g₂ (by simp only [enterS_x_A, hB, hSP]) rfl rfl
    obtain ⟨v₁, v₂, k', n', PS, hE₁, hE₂, sm₁, sm₂⟩ := search2 T 32 (lo m₁ a) (dp m₁ a) k₂ s₁ s₂ (by omega) hs₁ hs₂
    obtain ⟨mm₁, hsl₁, hkm₁, hf₁⟩ := foldEq ent₁ adm₁' hs₁.inv
    obtain ⟨mm₂, hsl₂, hkm₂, hf₂⟩ := foldEq ent₂ adm₂' hs₂o.inv
    have hsl₂' := hsl₂
    rw [T.cnt, T.lo, T.dp, hsl₁] at hsl₂'
    simp only [Prod.mk.injEq] at hsl₂'
    have hmm : mm₁ = mm₂ := by omega
    subst hmm
    rw [hsl₁] at hE₁ hE₂
    have hdk := hs₁.inv.1
    obtain ⟨w₁, g₃, -, hF₁, kw₁⟩ := entryF_x ent₁ adm₁' hb1 hE₁ (by omega)
    obtain ⟨w₂, g₄, -, hF₂, kw₂⟩ := entryF_x ent₂ adm₂' hb1 hE₂ (by rw [T.dp]; omega)
    have PE : Pr e₁ e₂ v₁ v₂ w₁ w₂ 4 [] := Pr.mk' g₃ g₄ (by simp only [entryF_x_A, hB, hSP]) rfl rfl
    have lv₁ := lvChain ent₁ adm₁' hb1 hsm₁ sm₁ kw₁
    have lv₂ := lvChain ent₂ adm₂' hb1 hsm₂ sm₂ kw₂
    have hLv : ∀ p, Within a.level 80 p → w₁.mem.read8 p = w₂.mem.read8 p := fun p hp => by
      rw [lv₁ p hp, lv₂ p hp]; exact ag p (Or.inr (Or.inl hp))
    obtain ⟨x₁, x₂, n'', cs, PF, X₁, X₂, lvF⟩ := fold2 T hb1 hbS hbh eqS eqS₂ pubS (mm₁ - k₂) (spineLo mm₁) (2 * mm₁) k'
      zeroNode zeroNode w₁ w₂ (by omega) hF₁ hF₂ hLv
    exact same_of_pr hB hSP adm₁' adm₂' hb1 (((PA.trans PS).trans PE).trans PF)
      (atFin_of_X X₁ hf₁.symm.symm) (atFin_of_X X₂ hf₂) lvF run₁ run₂

end Ssz.RISCV64.ssz_progressive_root
