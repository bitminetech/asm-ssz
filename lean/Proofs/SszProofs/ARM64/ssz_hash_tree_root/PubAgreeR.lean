import SszProofs.ARM64.ssz_hash_tree_root.PubAgreeV
import SszProofs.ARM64.ssz_hash_tree_root.CallRX
import SszProofs.ARM64.ssz_hash_tree_root.PubTDef

/-!
The agreement of the two `ssz_level_root` call memories of `ssz_hash_tree_root` on `RdRn`
(`callR_agree`): the descriptor and the value keep their entry bytes, the `Ctx` and `sha` header
are the words SETUP_CTX writes, the zero roots are the same text bytes, the `Level` holds the
same reference `Level` (`topLevel_two`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Reference Ssz.Contract.L0
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- Two memories that hold one `Level` at `A` have the same 80 bytes there. -/
theorem holdsLevel_bytes {M M' : Crypto.Baseline.Memory} {A : Nat} {l : Ssz.Layout.Level}
    (h : HoldsLevel M A l) (h' : HoldsLevel M' A l) : ∀ i < 80, M (addr (A + i)) = M' (addr (A + i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h'
  intro i hi
  have hu : u64At M (A + 8 * (i / 8)) = u64At M' (A + 8 * (i / 8)) := by
    have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 ∨
        i / 8 = 8 ∨ i / 8 = 9 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact h0.2.trans k0.2.symm
    · exact h1.2.trans k1.2.symm
    · exact h2.2.trans k2.2.symm
    · exact h3.2.trans k3.2.symm
    · exact h4.2.trans k4.2.symm
    · exact h5.2.trans k5.2.symm
    · exact h6.2.trans k6.2.symm
    · exact h7.2.trans k7.2.symm
    · exact h8.2.trans k8.2.symm
    · exact h9.2.trans k9.2.symm
  have e1 : A + i = A + 8 * (i / 8) + i % 8 := by omega
  rw [e1]
  exact byte_of_u64 hu (by omega)

/-- Two memories holding the linked text at `base` agree on the text. -/
theorem image_two {base sha : BitVec 64} {M₁ M₂ : Arm64.Memory} (l₁ : (program base sha).CodeLoaded M₁)
    (l₂ : (program base sha).CodeLoaded M₂) {k : Nat} (hk : k < 10480) :
    M₁.read8 (base + BitVec.ofNat 64 k) = M₂.read8 (base + BitVec.ofNat 64 k) := by
  rw [codeLoaded_iff] at l₁ l₂
  have tb : textBytes = 10480 := rfl
  have hlen : k < (program base sha).code.length := by rw [lib_length, tb]; omega
  exact ((l₁.2.2 k hlen).1).trans ((l₂.2.2 k hlen).1).symm

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem la_two (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    HashTreeRootCall.lrArgs m₂ a = HashTreeRootCall.lrArgs m₁ a := by
  have hD := descSame_two he ag
  unfold HashTreeRootCall.lrArgs
  rw [hD.root, Ssz.Proofs.Reference.Frame.topSlot_frame he.1.1 (fun p hp => (ag p (Or.inl hp)).symm)]

theorem topLevel_two (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    HashTreeRootCall.topLevel m₂ a = HashTreeRootCall.topLevel m₁ a := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := he
  have hda : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ :=
    fun p hp => (ag p (Or.inl hp)).symm
  have hva : Ssz.Proofs.Reference.Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ :=
    fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  show Ssz.Reference.valueLevel (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
    (Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value) = _
  rw [Ssz.Proofs.Reference.Frame.topSlot_frame hv hda, hA.same.root]
  exact Ssz.Proofs.Reference.Frame.valueLevel_frame hA

variable {t₁ f₁ u₁ t₂ f₂ u₂ : State} {evs₁ evs₂ : List Event}
variable (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
  (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
  (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (V : Vals e₁ e₂)
  (hfo₁ : a.type + (DD m₁ a).fieldsOffset < 2 ^ 64) (hfo₂ : a.type + (DD m₂ a).fieldsOffset < 2 ^ 64)
  (hb₀ : e₁.base = e₂.base) (hs : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
  (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)
  (R₁ : AtR e₁ m₁ a t₁ f₁ u₁ evs₁) (R₂ : AtR e₂ m₂ a t₂ f₂ u₂ evs₂)
include he₁ he₂ A₁ A₂ big₁ big₂ V hfo₁ hfo₂ hb₀ hs hsp ag R₁ R₂

/-- The two `ssz_level_root` call memories agree on `RdRn`. -/
theorem callR_agree :
    ∀ p, RdRn (fun q => u₁.mem.read8 q) (HashTreeRootCall.lrArgs m₁ a) p → u₁.mem.read8 p = u₂.mem.read8 p := by
  have st : ∀ p, stack e₂ p ↔ stack e₁ p := fun p => by rw [stack_iff A₂, stack_iff A₁, hsp]
  have S₁ := setup_r he₁ A₁ big₁ R₁ hfo₁
  have F₁ := HashTreeRootCall.facts he₁ S₁
  have z₁ : ctxZero (fun p => u₁.mem.read8 p) (HashTreeRootCall.ctxOf a) = e₁.base.toNat + 8400 := by
    rw [zero_frame (setup_b he₁ A₁ big₁ hfo₁) (agree_r he₁ A₁ big₁ R₁), show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl,
      ctxZero_b he₁ A₁ big₁]
  have ua₁ : ∀ p, (readable m₁ a p ∨ Ssz.Contract.L0.sharedReads (mB e₁) (HashTreeRootCall.ctxOf a) a.type p) →
      u₁.mem.read8 p = mB e₁ p := fun p h => agree_r he₁ A₁ big₁ R₁ p h
  have ua₂ : ∀ p, (readable m₂ a p ∨ Ssz.Contract.L0.sharedReads (mB e₂) (HashTreeRootCall.ctxOf a) a.type p) →
      u₂.mem.read8 p = mB e₂ p := fun p h => agree_r he₂ A₂ big₂ R₂ p h
  have uc₁ : ∀ p, Ssz.Layout.Within (a.scratch + 96) 48 p ∨ Ssz.Layout.Within (a.scratch + 8) 24 p →
      u₁.mem.read8 p = mB e₁ p := fun p h => by
    have hsh : pubSh (mB e₁) (HashTreeRootCall.ctxOf a) a.type p := by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by
          rw [show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl, ctxSha_b he₁ A₁ big₁]; exact h)))
    exact ua₁ p (Or.inr (pubSh_shared hsh))
  have uc₂ : ∀ p, Ssz.Layout.Within (a.scratch + 96) 48 p ∨ Ssz.Layout.Within (a.scratch + 8) 24 p →
      u₂.mem.read8 p = mB e₂ p := fun p h => by
    have hsh : pubSh (mB e₂) (HashTreeRootCall.ctxOf a) a.type p := by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by
          rw [show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl, ctxSha_b he₂ A₂ big₂]; exact h)))
    exact ua₂ p (Or.inr (pubSh_shared hsh))
  have hrd : ∀ p, readable m₁ a p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp => by
    rw [ua₁ p (Or.inl hp), ua₂ p (Or.inl (readable_two he₁ he₂ ag hp))]
    exact mB_readable_same he₁ he₂ A₁ A₂ big₁ big₂ V ag hp
  intro p hp
  rcases hp with (hd | hc | hsh | hz) | hl | hsl
  · -- the descriptor
    have hd' : descriptorBytes (fun q => u₁.mem.read8 q) a.type p := hd
    rw [F₁.descBytes] at hd'
    exact hrd p (Or.inl hd')
  · -- the `Ctx`
    have hc' : Ssz.Layout.Within (a.scratch + 96) 48 p := hc
    rw [uc₁ p (Or.inl hc'), uc₂ p (Or.inl hc')]
    exact mB_region_same he₁ he₂ A₁ A₂ big₁ big₂ V (Or.inl hc')
  · -- the `sha` header
    have hsh' : Ssz.Layout.Within (a.scratch + 8) 24 p := by
      have h1 : ctxSha (fun q => u₁.mem.read8 q) (HashTreeRootCall.ctxOf a) = a.scratch + scrSha := S₁.sha
      have h2 : (HashTreeRootCall.lrArgs m₁ a).ctx = HashTreeRootCall.ctxOf a := rfl
      have h3 : Ssz.Layout.Within (ctxSha (fun q => u₁.mem.read8 q) (HashTreeRootCall.ctxOf a)) 24 p := hsh
      rw [h1] at h3
      have hs8 : scrSha = 8 := rfl
      unfold Ssz.Layout.Within at h3 ⊢; omega
    rw [uc₁ p (Or.inr hsh'), uc₂ p (Or.inr hsh')]
    exact mB_region_same he₁ he₂ A₁ A₂ big₁ big₂ V (Or.inr hsh')
  · -- the zero roots
    have hz' : Ssz.Layout.Within (e₁.base.toNat + 8400) (65 * 32) p := by
      have h3 : Ssz.Layout.Within (ctxZero (fun q => u₁.mem.read8 q) (HashTreeRootCall.ctxOf a)) (65 * 32) p := hz
      rw [z₁] at h3; exact h3
    have pl := A₁.placed.1
    have tb : textBytes = 10480 := rfl
    have him₁ : image e₁ p := Or.inl (by unfold Ssz.Layout.Within at *; rw [tb]; omega)
    have him₂ : image e₂ p := by
      have : Ssz.Layout.Within e₂.base.toNat textBytes p := by
        rw [← hb₀]; unfold Ssz.Layout.Within at *; rw [tb]; omega
      exact Or.inl this
    have z₂ : ctxZero (fun p => u₂.mem.read8 p) (HashTreeRootCall.ctxOf a) = e₂.base.toNat + 8400 := by
      rw [zero_frame (setup_b he₂ A₂ big₂ hfo₂) (agree_r he₂ A₂ big₂ R₂), show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl,
        ctxZero_b he₂ A₂ big₂]
    have hzz₁ : Ssz.Layout.Within (ctxZero (mB e₁) (a.scratch + 96)) (65 * 32) p := by
      rw [ctxZero_b he₁ A₁ big₁]; exact hz'
    have hzz₂ : Ssz.Layout.Within (ctxZero (mB e₂) (a.scratch + 96)) (65 * 32) p := by
      rw [ctxZero_b he₂ A₂ big₂, ← hb₀]; exact hz'
    rw [ua₁ p (Or.inr (pubSh_shared (m := mB e₁) (Or.inr (Or.inr (Or.inr hzz₁))))),
      ua₂ p (Or.inr (pubSh_shared (m := mB e₂) (Or.inr (Or.inr (Or.inr hzz₂))))),
      mB_image he₁ A₁ big₁ him₁, mB_image he₂ A₂ big₂ him₂]
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10480 ∧ p = e₁.base + BitVec.ofNat 64 k := by
      refine ⟨p.toNat - e₁.base.toNat, by unfold Ssz.Layout.Within at *; omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ssz.Layout.Within at *; omega)]
      have := p.isLt
      unfold Ssz.Layout.Within at *; omega
    have l₂ : (program e₁.base e₁.sha).CodeLoaded e₂.state.mem := by
      rw [hb₀, hs]; exact A₂.linked.library
    exact image_two A₁.linked.library l₂ hk
  · -- the `Level`
    have hl' : Ssz.Layout.Within (Ssz.Reference.scrLevelAt a.scratch) 80 p := hl
    have L₁ := hlev_r he₁ A₁ big₁ R₁
    have L₂ := hlev_r he₂ A₂ big₂ R₂
    rw [topLevel_two he₁ ag] at L₂
    obtain ⟨i, hi, rfl⟩ := within_addr' hl'
    exact holdsLevel_bytes L₁ L₂ i hi
  · -- the slot span: the value bytes
    have e3 : slotSpan (Ssz.Contract.LevelRoot.D (fun q => u₁.mem.read8 q) (HashTreeRootCall.lrArgs m₁ a))
        (fun q => u₁.mem.read8 q) (HashTreeRootCall.lrArgs m₁ a).node (HashTreeRootCall.lrArgs m₁ a).slot =
        slotSpan (descriptorAt (fun q => u₁.mem.read8 q) a.type) (fun q => u₁.mem.read8 q)
          (descriptorAt m₁ a.type).root (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) := rfl
    rw [e3, F₁.span] at hsl
    exact hrd p (Or.inr (Or.inl hsl))

end

end Ssz.ARM64.ssz_hash_tree_root
