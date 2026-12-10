import SszProofs.ARM64.ssz_level_leaf.PubPacked
import SszProofs.ARM64.ssz_level_leaf.PubChildA
import SszProofs.ARM64.ssz_level_leaf.PubChildB
import SszProofs.ARM64.ssz_level_leaf.PubChildC
import SszProofs.ARM64.ssz_child_level.PubNarrow
import SszProofs.ARM64.ssz_level_root.PubAgree

/-!
Two runs of `ssz_level_leaf` from entries that agree on `RdL`: the same level, index,
child slot and child `Level` (`L_sameL`, `idx_sameL`, `childOf_same`, `cl_same`); the
call memories of `ssz_child_level` agree on its `RdC` (`rdC_call`); the call memories of
`ssz_level_root` agree on its `RdR` (`rdR_call`).
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- Two memories that agree on the narrow `Ctx` bytes hold the same `sha` and `zero` pointers. -/
theorem sz_frame {m mc : Bytes} {ctx : Nat} (hcf : ctx + 64 ≤ 2 ^ 64) (h : AgreeOn (ctxRd ctx) m mc) :
    ctxSha mc ctx = ctxSha m ctx ∧ ctxZero mc ctx = ctxZero m ctx := by
  have hs : SameBytes m mc (ctx + 32) 16 :=
    sameBytes_of_agree (h.mono fun p hp => ⟨by
      unfold Ssz.Layout.Within at hp ⊢; omega, by unfold Ssz.Layout.Within at hp ⊢; omega⟩)
      (by omega)
  have h1 := u64_in hs 0 (by omega)
  have h2 := u64_in hs 8 (by omega)
  exact ⟨by unfold ctxSha; simpa using h1, by unfold ctxZero; rw [show ctx + 40 = ctx + 32 + 8 by omega]; exact h2⟩

/-- `pubShared` depends only on the descriptor and the narrow `Ctx`. -/
theorem pubShared_frame {m mc : Bytes} {ctx d : Nat} (hv : DescriptorValid m d) (hcf : ctx + 64 ≤ 2 ^ 64)
    (hd : AgreeOn (descriptorBytes m d) m mc) (hc : AgreeOn (ctxRd ctx) m mc) :
    pubShared mc ctx d = pubShared m ctx d := by
  have hs := sz_frame hcf hc
  unfold pubShared
  rw [descriptorBytes_frame hv hd, hs.1, hs.2]

/-- A buffer apart from the shared bytes holds no `pubShared` byte. -/
theorem afs_pub {m : Bytes} {ctx d w n : Nat} {p : Address} (h : ApartFromShared m ctx d w n)
    (hp : pubShared m ctx d p) : ¬Ssz.Layout.Within w n p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro hw
  unfold Ssz.Layout.Within at hw
  unfold Ssz.Layout.Apart at h1 h2 h3 h4
  rcases hp with hp | hp | hp | hp
  · unfold descriptorBytes Ssz.Layout.Within at hp; omega
  · have := hp.1; unfold Ssz.Layout.Within at this; omega
  · unfold Ssz.Layout.Within at hp; omega
  · unfold Ssz.Layout.Within at hp; omega

/-- One u64 word of two memories that hold the same value. -/
theorem word_byte {m₁ m₂ : Bytes} {N k q : Nat} (hu : u64At m₁ (N + k) = u64At m₂ (N + k)) (hq : k ≤ q ∧ q < k + 8) :
    m₁ (addr (N + q)) = m₂ (addr (N + q)) := by
  have := byte_of_u64 hu (i := q - k) (by omega)
  rwa [Nat.add_assoc, Nat.add_sub_cancel' hq.1] at this

/-- Two memories that hold the same `Level` at `N` agree on its 80 bytes. -/
theorem holds_bytes {m₁ m₂ : Bytes} {N : Nat} {l : Level} (H₁ : HoldsLevel m₁ N l) (H₂ : HoldsLevel m₂ N l) :
    ∀ q, q < 80 → m₁ (addr (N + q)) = m₂ (addr (N + q)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H₁
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := H₂
  intro q hq
  rcases (show q < 8 ∨ (8 ≤ q ∧ q < 16) ∨ (16 ≤ q ∧ q < 24) ∨ (24 ≤ q ∧ q < 32) ∨ (32 ≤ q ∧ q < 40) ∨
      (40 ≤ q ∧ q < 48) ∨ (48 ≤ q ∧ q < 56) ∨ (56 ≤ q ∧ q < 64) ∨ (64 ≤ q ∧ q < 72) ∨ (72 ≤ q ∧ q < 80) by omega)
    with h | h | h | h | h | h | h | h | h | h
  · exact word_byte (k := 0) (by rw [Nat.add_zero, a0.2, b0.2]) ⟨by omega, by omega⟩
  · exact word_byte (by rw [a1.2, b1.2]) h
  · exact word_byte (by rw [a2.2, b2.2]) h
  · exact word_byte (by rw [a3.2, b3.2]) h
  · exact word_byte (by rw [a4.2, b4.2]) h
  · exact word_byte (by rw [a5.2, b5.2]) h
  · exact word_byte (by rw [a6.2, b6.2]) h
  · exact word_byte (by rw [a7.2, b7.2]) h
  · exact word_byte (by rw [a8.2, b8.2]) h
  · exact word_byte (by rw [a9.2, b9.2]) h

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

/-- After the child call and the work stores, the `pubShared` bytes are the entry's. -/
theorem kept_pub (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    {t : State} (mo : MidOut e m a t) {p : Address} (hp : pubShared m a.ctx a.desc p) : t.mem.read8 p = m p := by
  obtain ⟨_, _, _, _, _, _, _, hW, _, _, _, _, hSL, _⟩ := id he
  obtain ⟨_, _, _, _, hSW, _⟩ := hW hmode
  refine mo.kept p (afs_pub hSW hp) (fun hw => afs_pub hSL hp ?_) (notStack A (Or.inl (Or.inl (pubShared_shared hp))))
  unfold walkBytes Ssz.Layout.Within at hw; unfold Ssz.Layout.Within levelSize; omega

/-- After the child call and the work stores, the slot's value bytes are the entry's. -/
theorem kept_span (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    {t : State} (mo : MidOut e m a t) {p : Address} (hp : slotSpan (LevelLeaf.D m a) m a.node a.slot p) :
    t.mem.read8 p = m p := by
  obtain ⟨_, _, _, _, _, _, _, hW, _, _, _, _, _, _, hVL, _⟩ := id he
  obtain ⟨_, _, _, _, _, hVW⟩ := hW hmode
  refine mo.kept p (hVW p hp) (fun hw => hVL p hp ?_) (notStack A (Or.inl (Or.inr (Or.inr (Or.inr hp)))))
  unfold walkBytes Ssz.Layout.Within at hw; unfold Ssz.Layout.Within levelSize; omega

/-- A byte of the child slot's value, in a memory that agrees on the parent's, is a
byte of the parent slot's value. -/
theorem span_case (he : LevelLeaf.entry m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false) {mk : Bytes}
    (hA : SlotAgree m mk a.desc a.node a.slot) {p : Address}
    (h : slotSpan (descriptorAt mk a.desc) mk (LeafCall.childOf m a).1 (LeafCall.childOf m a).2 p) :
    slotSpan (descriptorAt m a.desc) m a.node a.slot p := by
  have eD : LevelLeaf.D m a = descriptorAt m a.desc := rfl
  have hL := he.2.1
  rw [eD] at hL
  obtain ⟨_, hcv, hcs⟩ := Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.desc a.node a.slot (LevelLeaf.L m a)
    (LevelLeaf.idx m a) he.1.1 hL hmode he.2.2.2.2.2.2.1 hg
  have hC := hA.sub _ _ hcv hcs
  have hco : LeafCall.childOf m a = Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m
      (LevelLeaf.L m a) (LevelLeaf.idx m a) := rfl
  rw [hco, hC.slotSame.span] at h
  exact hcs p h

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : LevelLeaf.Args}

theorem agL (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : AgreeOn (RdL m₁ a) m₁ m₂ :=
  fun p hp => (agree p hp).symm

theorem L_sameL (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    LevelLeaf.L m₂ a = LevelLeaf.L m₁ a :=
  levelAt_same (sameBytes_of_agree ((agL agree).mono fun _ hp => Or.inr (Or.inl hp))
    (by have := he.2.2.2.1; unfold Fits levelSize at this; omega))

theorem idx_sameL (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    LevelLeaf.idx m₂ a = LevelLeaf.idx m₁ a :=
  u64At_same (sameBytes_of_agree ((agL agree).mono fun _ hp => Or.inr (Or.inr (Or.inl hp))) he.2.2.2.2.2.1)

theorem slot12 (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    SlotAgree m₁ m₂ a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, (agL agree).mono fun _ hp => Or.inl (Or.inl hp),
    (agL agree).mono fun _ hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem childOf_same (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    LeafCall.childOf m₂ a = LeafCall.childOf m₁ a := by
  show Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m₂ a.desc) m₂ (LevelLeaf.L m₂ a) (LevelLeaf.idx m₂ a) =
    Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a)
  rw [L_sameL he agree, idx_sameL he agree]
  exact childSlot_frame (slot12 he agree) he.2.1 he.2.2.2.2.2.2.1

theorem cl_same (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p)
    (hmode : (LevelLeaf.L m₁ a).mode ≠ modePacked) :
    childLevel (LevelLeaf.D m₂ a) m₂ (LevelLeaf.L m₂ a) (LevelLeaf.idx m₂ a) =
      childLevel (LevelLeaf.D m₁ a) m₁ (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a) := by
  rw [L_sameL he agree, idx_sameL he agree]
  exact childLevel_frame (slot12 he agree) he.2.1 hmode he.2.2.2.2.2.2.1

theorem bnd_sameL (he : LevelLeaf.entry m₁ a) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : Bnd m₂ a = Bnd m₁ a := by
  have h : leafLv m₂ a = leafLv m₁ a :=
    levelsOf_agree he.1.1 ((agL agree).mono fun _ hp => Or.inl (Or.inl hp)) a.node
  unfold Bnd; rw [h]

theorem stack_sameL (he : LevelLeaf.entry m₁ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) (p : Address) :
    stack e₂ p ↔ stack e₁ p := by
  rw [stack_iff A₂ p, stack_iff A₁ p, bnd_sameL he agree, hsp]

/-- The two call memories of `ssz_child_level` agree on the callee's `RdC`. -/
theorem rdC_call (he₁ : LevelLeaf.entry m₁ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) {t₁ t₂ : State}
    (tm₁ : ∀ p, ¬stack e₁ p → t₁.mem.read8 p = m₁ p) (tm₂ : ∀ p, ¬stack e₂ p → t₂.mem.read8 p = m₂ p) :
    ∀ p, ssz_child_level.RdC (fun p => t₁.mem.read8 p) (LeafCall.clArgs a) p → t₁.mem.read8 p = t₂.mem.read8 p := by
  intro p hp
  have hag : AgreeOn (LevelLeaf.readable m₁ a) m₁ (fun p => t₁.mem.read8 p) := fun q hq =>
    tm₁ q (notStack A₁ (Or.inl hq))
  have hd : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun p => t₁.mem.read8 p) := hag.mono fun _ hq => Or.inl (Or.inl hq)
  have hR : RdL m₁ a p := by
    rcases hp with h | h | h | h
    · have h' : pubShared (fun p => t₁.mem.read8 p) a.ctx a.desc p := h
      rw [pubShared_frame he₁.1.1 he₁.1.2.2.1 hd (hag.mono fun _ hq => Or.inl (pubShared_shared (Or.inr (Or.inl hq))))] at h'
      exact Or.inl h'
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · have hA : SlotAgree m₁ (fun p => t₁.mem.read8 p) a.desc a.node a.slot :=
        ⟨he₁.1.1, he₁.2.1.1, hd, hag.mono fun _ hq => Or.inr (Or.inr (Or.inr hq))⟩
      have h' : slotSpan (descriptorAt (fun p => t₁.mem.read8 p) a.desc) (fun p => t₁.mem.read8 p) a.node a.slot p := h
      rw [hA.slotSame.span] at h'
      exact Or.inr (Or.inr (Or.inr h'))
  have ns₁ : ¬stack e₁ p := notStack A₁ (Or.inl (rdL_readable hR))
  have ns₂ : ¬stack e₂ p := fun h => ns₁ ((stack_sameL he₁ A₁ A₂ hsp agree p).mp h)
  rw [tm₁ p ns₁, tm₂ p ns₂]
  exact agree p hR

set_option maxHeartbeats 4000000 in
/-- The two call memories of `ssz_level_root` agree on the callee's `RdR`. -/
theorem rdR_call (he₁ : LevelLeaf.entry m₁ a) (he₂ : LevelLeaf.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hmode : (LevelLeaf.L m₁ a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m₁ a) (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a) = false) (agree : ∀ p, RdL m₁ a p → m₁ p = m₂ p) {k₁ k₂ : State}
    (mo₁ : MidOut e₁ m₁ a k₁) (mo₂ : MidOut e₂ m₂ a k₂) :
    ∀ p, RdR (fun p => k₁.mem.read8 p) (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2) p →
      k₁.mem.read8 p = k₂.mem.read8 p := by
  have hmode₂ : (LevelLeaf.L m₂ a).mode ≠ modePacked := by rw [L_sameL he₁ agree]; exact hmode
  have hcf : a.ctx + 64 ≤ 2 ^ 64 := he₁.1.2.2.1
  have hd₁ : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun p => k₁.mem.read8 p) := fun q hq =>
    kept_pub he₁ A₁ hmode mo₁ (Or.inl hq)
  have hc₁ : AgreeOn (ctxRd a.ctx) m₁ (fun p => k₁.mem.read8 p) := fun q hq =>
    kept_pub he₁ A₁ hmode mo₁ (Or.inr (Or.inl hq))
  have hd12 : AgreeOn (descriptorBytes m₁ a.desc) m₁ m₂ := (agL agree).mono fun _ hp => Or.inl (Or.inl hp)
  have hc12 : AgreeOn (ctxRd a.ctx) m₁ m₂ := (agL agree).mono fun _ hp => Or.inl (Or.inr (Or.inl hp))
  intro p hp
  rcases hp with h | h | h
  · have h' : pubShared (fun p => k₁.mem.read8 p) a.ctx a.desc p := h
    rw [pubShared_frame he₁.1.1 hcf hd₁ hc₁] at h'
    have h2 : pubShared m₂ a.ctx a.desc p := by rw [pubShared_frame he₁.1.1 hcf hd12 hc12]; exact h'
    rw [kept_pub he₁ A₁ hmode mo₁ h', kept_pub he₂ A₂ hmode₂ mo₂ h2]
    exact agree p (Or.inl h')
  · have h0 : Ssz.Layout.Within (leafChildLevelAt a.work) 80 p := h
    obtain ⟨q, hq, rfl⟩ := within_addr' h0
    have c2 := mo₂.child
    rw [cl_same he₁ agree hmode] at c2
    have := holds_bytes mo₁.child c2 q hq
    exact this
  · have eD₁ : LevelLeaf.D m₁ a = descriptorAt m₁ a.desc := rfl
    have eD₂ : LevelLeaf.D m₂ a = descriptorAt m₂ a.desc := rfl
    have hA₁ : SlotAgree m₁ (fun p => k₁.mem.read8 p) a.desc a.node a.slot :=
      ⟨he₁.1.1, he₁.2.1.1, hd₁, fun q hq => kept_span he₁ A₁ hmode mo₁ (by rw [eD₁]; exact hq)⟩
    have eR : LevelRoot.D (fun p => k₁.mem.read8 p) (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1
        (LeafCall.childOf m₁ a).2) = descriptorAt (fun p => k₁.mem.read8 p) a.desc := rfl
    have eN : (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2).node =
        (LeafCall.childOf m₁ a).1 := rfl
    have eS : (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2).slot =
        (LeafCall.childOf m₁ a).2 := rfl
    have h' := h
    rw [eR, eN, eS] at h'
    have hpar := span_case he₁ hmode hg hA₁ h'
    have hpar2 : slotSpan (LevelLeaf.D m₂ a) m₂ a.node a.slot p := by
      rw [eD₂, (slot12 he₁ agree).slotSame.span]; exact hpar
    rw [← eD₁] at hpar
    rw [kept_span he₁ A₁ hmode mo₁ hpar, kept_span he₂ A₂ hmode₂ mo₂ hpar2]
    exact agree p (Or.inr (Or.inr (Or.inr hpar)))

end

end Ssz.ARM64.ssz_level_leaf
