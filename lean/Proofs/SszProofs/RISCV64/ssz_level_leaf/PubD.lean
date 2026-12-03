import SszProofs.RISCV64.ssz_level_leaf.PubC

/-! Agreement of the two runs of `ssz_level_leaf` (for `Pub.lean`).

- `L_same`, `idx_same`, `childOf_same`, `rootArgs_same`, `childLevel_same'`, `rdL_eq`: memories that
  agree on `RdL` have the same `Level`, index, child, `ssz_level_root` arguments, child `Level`
  and `RdL`.
- `holdsLevel_bytes`: two memories that hold one `Level` at `x` have the same 80 bytes there.
- `rdC_agree`: the two `ssz_child_level` call memories agree on `RdC`.
- `rdR_agree`: the two `ssz_level_root` call memories agree on `RdR`. -/

set_option linter.constructorNameAsVariable false

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Contract.L0 (slotSpan)
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize childLevel)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf RootSetup)

/-- Equal little-endian numbers: equal bytes. -/
theorem readLE_bytes_eq (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
    ∀ i < w, M (addr (A + i)) = M' (addr (A + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, A, h, i, hi => by
    simp only [readLE] at h
    have b1 : (byteAt M A).toNat < 256 := UInt8.toNat_lt _
    have b2 : (byteAt M' A).toNat < 256 := UInt8.toNat_lt _
    have hb : (byteAt M A).toNat = (byteAt M' A).toNat := by omega
    have hr : readLE M (A + 1) w = readLE M' (A + 1) w := by omega
    rcases i with _ | i
    · have := UInt8.toNat_inj.mp hb
      simp only [byteAt] at this
      simpa using this
    · have := readLE_bytes_eq M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

/-- Two memories that hold one `Level` at `A` have the same 80 bytes there. -/
theorem holdsLevel_bytes {M M' : Crypto.Baseline.Memory} {A : Nat} {l : Level} (h : HoldsLevel M A l)
    (h' : HoldsLevel M' A l) : ∀ i < 80, M (addr (A + i)) = M' (addr (A + i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h'
  intro i hi
  have g : ∀ d, u64At M (A + d) = u64At M' (A + d) → d ≤ i → i < d + 8 → M (addr (A + i)) = M' (addr (A + i)) :=
    fun d hd h1 h2 => by
      have := readLE_bytes_eq M M' 8 (A + d) hd (i - d) (by omega)
      rwa [show A + d + (i - d) = A + i by omega] at this
  by_cases c0 : i < 8
  · exact g 0 (by rw [Nat.add_zero]; exact h0.2.trans k0.2.symm) (by omega) (by omega)
  by_cases c1 : i < 16
  · exact g 8 (h1.2.trans k1.2.symm) (by omega) (by omega)
  by_cases c2 : i < 24
  · exact g 16 (h2.2.trans k2.2.symm) (by omega) (by omega)
  by_cases c3 : i < 32
  · exact g 24 (h3.2.trans k3.2.symm) (by omega) (by omega)
  by_cases c4 : i < 40
  · exact g 32 (h4.2.trans k4.2.symm) (by omega) (by omega)
  by_cases c5 : i < 48
  · exact g 40 (h5.2.trans k5.2.symm) (by omega) (by omega)
  by_cases c6 : i < 56
  · exact g 48 (h6.2.trans k6.2.symm) (by omega) (by omega)
  by_cases c7 : i < 64
  · exact g 56 (h7.2.trans k7.2.symm) (by omega) (by omega)
  by_cases c8 : i < 72
  · exact g 64 (h8.2.trans k8.2.symm) (by omega) (by omega)
  · exact g 72 (h9.2.trans k9.2.symm) (by omega) (by omega)

/-- A byte of `[x, x + n)` is `addr (x + i)` for some `i < n`. -/
theorem within_eq {x n : Nat} {p : Address} (h : Within x n p) : ∃ i, i < n ∧ p = addr (x + i) := by
  unfold Within at h
  refine ⟨p.toNat - x, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show x + (p.toNat - x) = p.toNat by omega]
  simp [addr]

section
variable {a : Args}

/-- The slot agreement of two memories that agree on `RdL`. -/
theorem slotAgreeL {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    SlotAgree m₁ m₂ a.desc a.node a.slot :=
  ⟨ent.1.1, ent.2.1.1, fun p hp => (ag p (Or.inl hp)).symm,
    fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))).symm⟩

theorem L_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : L m₂ a = L m₁ a := by
  have lf : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  exact Ssz.Proofs.Reference.Frame.levelAt_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega))

theorem idx_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : idx m₂ a = idx m₁ a :=
  Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))).symm) ent.2.2.2.2.2.1)

/-- The child's node and slot are the same. -/
theorem childOf_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    childOf m₂ a = childOf m₁ a := by
  unfold childOf
  rw [L_same ent ag, idx_same ent ag]
  exact Ssz.Proofs.Reference.Frame.childSlot_frame (slotAgreeL ent ag) ent.2.1 ent.2.2.2.2.2.2.1

theorem rootArgs_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    rootArgs m₂ a = rootArgs m₁ a := by
  unfold rootArgs; rw [childOf_same ent ag]

/-- The child `Level` is the same. -/
theorem childLevel_same' {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p)
    (hm : (L m₁ a).mode ≠ modePacked) :
    childLevel (D m₂ a) m₂ (L m₂ a) (idx m₂ a) = childLevel (D m₁ a) m₁ (L m₁ a) (idx m₁ a) := by
  rw [L_same ent ag, idx_same ent ag]
  exact Ssz.Proofs.Reference.Frame.childLevel_frame (slotAgreeL ent ag) ent.2.1 hm ent.2.2.2.2.2.2.1

/-- `RdL` is the same set for two memories that agree on it. -/
theorem rdL_eq {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : RdL m₂ a = RdL m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl hp))
    (fun p hp => ag p (Or.inr (Or.inl hp))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))
  funext p
  unfold RdL
  rw [h1, h2, h3]

/-- The two `ssz_child_level` call memories agree on `RdC`. -/
theorem rdC_agree {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} (ent₁ : entry m₁ a) (adm₁ : Adm b e₁ m₁ a)
    (adm₂ : Adm b e₂ m₂ a) (hb : 96 ≤ b) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) {s₁ s₂ : CPU}
    (hs₁ : s₁.mem = writes e₁.cpu.mem (enterWrites e₁.cpu)) (hs₂ : s₂.mem = writes e₂.cpu.mem (enterWrites e₂.cpu)) :
    ∀ p, ssz_child_level.RdC (mcOf s₁) (clArgs a) p → mcOf s₁ p = mcOf s₂ p := by
  have hRd : RdL m₂ a = RdL m₁ a := rdL_eq ent₁ ag
  have ag1 : ∀ p, RdL m₁ a p → m₁ p = mcOf s₁ p := fun p hp =>
    (keepR adm₁ hb hs₁ (rdL_readable m₁ a p hp)).symm
  have off : ∀ p, RdL m₁ a p → mcOf s₁ p = mcOf s₂ p := by
    intro p hp
    have r₂ : readable m₂ a p := rdL_readable m₂ a p (by rw [hRd]; exact hp)
    rw [← ag1 p hp, ag p hp]
    exact (keepR adm₂ hb hs₂ r₂).symm
  have cF := ent₁.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, -, h3⟩ := shared_same (ctx := a.ctx) ent₁.1.1 ent₁.2.1.1 cF (fun p hp => ag1 p (Or.inl hp))
    (fun p hp => ag1 p (Or.inr (Or.inl hp))) (fun p hp => ag1 p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))
  intro p hp
  rcases hp with hp | hp | hp | hp | hp
  · exact off p (Or.inl (by rw [← h1]; exact hp))
  · exact off p (Or.inr (Or.inl hp))
  · exact off p (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · exact off p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
  · have hp' : slotSpan (descriptorAt (mcOf s₁) a.desc) (mcOf s₁) a.node a.slot p := hp
    rw [h3] at hp'
    exact off p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp')))))

/-- The two `ssz_level_root` call memories agree on `RdR`. -/
theorem rdR_agree {m₁ m₂ mc₁ mc₂ : Bytes} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) (hm : (L m₁ a).mode ≠ modePacked)
    (rs₁ : RootSetup m₁ mc₁ a) (rs₂ : RootSetup m₂ mc₂ a) :
    ∀ p, RdR mc₁ (rootArgs m₁ a) p → mc₁ p = mc₂ p := by
  have hv : DescriptorValid m₁ a.desc := ent₁.1.1
  have cF : a.ctx + 64 ≤ 2 ^ 64 := ent₁.1.2.2.1
  have hk : idx m₁ a < (L m₁ a).count := ent₁.2.2.2.2.2.2.1
  have hSA := slotAgreeL ent₁ ag
  have hA₁ : SlotAgree m₁ mc₁ a.desc a.node a.slot := ⟨hv, ent₁.2.1.1, rs₁.agree.desc, rs₁.span⟩
  have hA₂ : SlotAgree m₂ mc₂ a.desc a.node a.slot := ⟨ent₂.1.1, ent₂.2.1.1, rs₂.agree.desc, rs₂.span⟩
  have dB : ∀ {x y : Bytes}, SlotAgree x y a.desc a.node a.slot → descriptorBytes y a.desc = descriptorBytes x a.desc := by
    intro x y hS
    funext p
    unfold descriptorBytes
    rw [hS.same.size]
  -- the descriptor
  have desc : ∀ p, descriptorBytes mc₁ a.desc p → mc₁ p = mc₂ p := by
    intro p hp
    rw [dB hA₁] at hp
    have hp₂ : descriptorBytes m₂ a.desc p := by rw [dB hSA]; exact hp
    rw [rs₁.agree.desc p hp, ag p (Or.inl hp), rs₂.agree.desc p hp₂]
  -- the `Ctx`
  have ctx : ∀ p, Within a.ctx 64 p → mc₁ p = mc₂ p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := within_eq hp
    rw [rs₁.agree.ctx i hi, ag _ (Or.inr (Or.inl hp)), rs₂.agree.ctx i hi]
  -- the zero roots
  have z₁ : Ssz.Layout.ctxZero mc₁ a.ctx = Ssz.Layout.ctxZero m₁ a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame rs₁.agree.ctx).2.2.2.2.2
  have z₂ : Ssz.Layout.ctxZero m₂ a.ctx = Ssz.Layout.ctxZero m₁ a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
      (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) cF)).2.2.2.2.2
  have zero : ∀ p, Within (Ssz.Layout.ctxZero mc₁ a.ctx) (65 * 32) p → mc₁ p = mc₂ p := by
    intro p hp
    rw [z₁] at hp
    have hp₂ : Within (Ssz.Layout.ctxZero m₂ a.ctx) (65 * 32) p := by rw [z₂]; exact hp
    rw [rs₁.agree.zero p hp, ag p (Or.inr (Or.inr (Or.inl hp))), rs₂.agree.zero p hp₂]
  -- the parent's slot span
  have span : ∀ p, slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p → mc₁ p = mc₂ p := by
    intro p hp
    have hp₂ : slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p := by rw [hSA.slotSame.span]; exact hp
    rw [rs₁.span p hp, ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))), rs₂.span p hp₂]
  -- the child level
  have hold₁ := rs₁.child
  have hold₂ := rs₂.child
  have hl : childLevel (D m₂ a) m₂ (L m₂ a) (idx m₂ a) = childLevel (D m₁ a) m₁ (L m₁ a) (idx m₁ a) :=
    childLevel_same' ent₁ ag hm
  rw [hl] at hold₂
  have lvb := holdsLevel_bytes hold₁ hold₂
  -- the child's slot span lies in the parent's
  obtain ⟨_, hcv, hcs⟩ := Ssz.Proofs.Reference.ChildMain.child_slot m₁ a.desc a.node a.slot (L m₁ a) (idx m₁ a)
    hv ent₁.2.1 hm hk
  generalize hcj : Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a) = cj
    at hcv hcs
  have hC := hA₁.sub cj.1 cj.2 hcv hcs
  intro p hp
  unfold RdR at hp
  rcases hp with hp | hp | hp | hp | hp
  · exact desc p hp
  · exact ctx p hp
  · exact zero p hp
  · have lv' : Within (leafChildLevelAt a.work) 80 p := hp
    obtain ⟨i, hi, rfl⟩ := within_eq lv'
    exact lvb i hi
  · have hn : (rootArgs m₁ a).node = (childOf m₁ a).1 := by simp only [rootArgs, lrArgs]
    have hs : (rootArgs m₁ a).slot = (childOf m₁ a).2 := by simp only [rootArgs, lrArgs]
    have hd : (rootArgs m₁ a).desc = a.desc := by simp only [rootArgs, lrArgs]
    have hco : childOf m₁ a = Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a)
        (idx m₁ a) := by unfold childOf; rfl
    rw [hd, hn, hs, hco, hcj, hC.slotSame.span] at hp
    exact span p (hcs p hp)

end

end Ssz.RISCV64.ssz_level_leaf
