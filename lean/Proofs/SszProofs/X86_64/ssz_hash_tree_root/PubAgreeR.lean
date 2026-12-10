import SszProofs.X86_64.ssz_hash_tree_root.PubAgree
import SszProofs.X86_64.ssz_hash_tree_root.PubCallR
import SszProofs.X86_64.MerkleRecPub2

/-! The agreement of the two `ssz_level_root` call memories of `ssz_hash_tree_root` on
`RdR` (`callR_agree`): the descriptor and the slot span (the value bytes) keep their entry
values; the `Ctx` fields hold the same words (`CtxWords`, the same descriptor and link); the
zero roots are the same text bytes; the `Level` holds the same reference `Level`
(`topLevel_same`). Also `la_same`: the call arguments are the same. -/
set_option linter.constructorNameAsVariable false

namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)

variable {a : Args}

theorem la_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    la m₂ a = la m₁ a := by
  have hD := descSame h₁ ag
  show CallSite.HashTreeRootCall.lrArgs m₂ a = CallSite.HashTreeRootCall.lrArgs m₁ a
  unfold CallSite.HashTreeRootCall.lrArgs
  rw [hD.root, Frame.topSlot_frame h₁.desc_valid (fun p hp => (ag p (Or.inl hp)).symm)]

theorem topLevel_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    CallSite.HashTreeRootCall.topLevel m₂ a = CallSite.HashTreeRootCall.topLevel m₁ a := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := h₁.entry
  have hda : Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (ag p (Or.inl hp)).symm
  have hva : Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := Frame.topAgree hv hx hda hva
  show valueLevel (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root (MerkleLinks.topSlot m₂ a.type a.value) = _
  rw [Frame.topSlot_frame hv hda, hA.same.root]
  exact Frame.valueLevel_frame hA

namespace Setup
variable {e : Env} {m : Bytes} (h : Setup e m a)
include h

theorem readable_not_pre (hb : Big m a) (p : Val) (hp : readable m a p) : ¬PreBytes a p := fun q => by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  rcases q with q | q | q
  · exact h.readable_not_ctx hb p hp q
  · have apS := h.entry.2.2.2.2.2.1
    rcases hp with hp | hp | hp
    · have a1 := apS.1; unfold Apart at a1; unfold descriptorBytes Within at hp; unfold Within at q; omega
    · exact apS.2 p hp (by unfold Within at q ⊢; omega)
    · unfold Within at hp q; omega
  · have apS := h.entry.2.2.2.2.2.1
    rcases hp with hp | hp | hp
    · have a1 := apS.1; unfold Apart at a1; unfold descriptorBytes Within at hp; unfold Within at q; omega
    · exact apS.2 p hp (by unfold Within at q ⊢; omega)
    · unfold Within at hp q; omega

theorem mcR_readable (hb : Big m a) (x : Cpu) (c : AtR e m a x) (p : Val) (hp : readable m a p) : mcR x p = m p := by
  have ns := h.readable_not_stack hp
  rw [h.mcR_off x c p ns, c.keep p ns (h.readable_not_pre hb p hp)]

theorem mcR_ctx (hb : Big m a) (x : Cpu) (c : AtR e m a x) : CtxWords e m a (X86.step callR x).mem := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  exact c.ctx.transfer (by omega) (fun p cb =>
    h.mcR_off x c p (fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'))

/-- A byte of the zero hash table at the call. -/
theorem mcR_zero (hb : Big m a) (x : Cpu) (c : AtR e m a x) (j : Nat) (hj : j < 2080) :
    mcR x (e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j)) = zeroHashes[j]!.toBitVec := by
  have t := h.adm.valid.text
  have ze := zero_end
  have hc : code e.link (e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j)) := by
    left
    rw [show e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) - e.link.base =
      BitVec.ofNat 64 (zeroHashesOffset + j) by bv_omega, toNat_ofNat_lt (by omega)]
    omega
  have ns := h.code_not_stack hc
  have np : ¬PreBytes a _ := fun q => h.adm.dataApart _ (h.pre_writable hb _ q) hc
  rw [h.mcR_off x c _ ns, c.keep _ ns np, ← h.adm.memory]
  exact h.adm.loaded.zero j (by rw [zero_size]; exact hj)

theorem mcR_level (hb : Big m a) (x : Cpu) (c : AtR e m a x) :
    HoldsLevel (mcR x) (scrLevelAt a.scratch) (CallSite.HashTreeRootCall.topLevel m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  refine ssz_level_leaf.holdsLevel_same c.hold (fun i hi => ?_)
  have ns : ¬stack e (addr (scrLevelAt a.scratch + i)) := fun s' =>
    h.writable_not_stack (h.scr_w (scrLevelAt a.scratch + i) (by unfold scrLevelAt scrLevel; omega)
      (by unfold scrLevelAt scrLevel; omega)) s'
  exact h.mcR_off x c _ ns

end Setup

/-- Equal little-endian numbers: equal bytes. -/
theorem htrReadLE_bytes_eq (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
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
    · have := htrReadLE_bytes_eq M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

/-- Two memories that hold one `Level` at `A` have the same 80 bytes there. -/
theorem holdsLevel_bytesH {M M' : Crypto.Baseline.Memory} {A : Nat} {l : Level} (h : HoldsLevel M A l)
    (h' : HoldsLevel M' A l) : ∀ i < 80, M (addr (A + i)) = M' (addr (A + i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h'
  intro i hi
  have g : ∀ d, u64At M (A + d) = u64At M' (A + d) → d ≤ i → i < d + 8 → M (addr (A + i)) = M' (addr (A + i)) :=
    fun d hd h1 h2 => by
      have := htrReadLE_bytes_eq M M' 8 (A + d) hd (i - d) (by omega)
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

variable {a : Args}

/-- The two `ssz_level_root` call memories agree on `RdR`. -/
theorem callR_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    {x₁ x₂ : Cpu} (c₁ : AtR e₁ m₁ a x₁) (c₂ : AtR e₂ m₂ a x₂) (F₁ : CallSite.HashTreeRootCall.Facts m₁ (mcR x₁) a)
    (z₁ : ctxZero (mcR x₁) (CallSite.HashTreeRootCall.ctxOf a) = e₁.link.base.toNat + zeroHashesOffset) :
    ∀ p, RdR (mcR x₁) (la m₁ a) p → mcR x₁ p = mcR x₂ p := by
  obtain ⟨s256, sfit, s8⟩ := h₁.scr_big hb₁
  have hD := descSame h₁ ag
  have off : ∀ p, readable m₁ a p → mcR x₁ p = mcR x₂ p := fun p hp => by
    have ns₂ : ¬stack e₂ p := fun s => h₁.readable_not_stack hp ((E.stack p).mpr s)
    rw [h₁.mcR_readable hb₁ x₁ c₁ p hp, h₂.mcR_off x₂ c₂ p ns₂, c₂.keep p ns₂ (h₁.readable_not_pre hb₁ p hp)]
    exact ag p hp
  intro p hp
  rcases hp with (hd | hc | hz) | hl | hs
  · -- the descriptor
    have hd' : descriptorBytes (mcR x₁) a.type p := hd
    rw [F₁.descBytes] at hd'
    exact off p (Or.inl hd')
  · -- the `Ctx` fields
    obtain ⟨hw, hn⟩ := hc
    have hc' : (la m₁ a).ctx = a.scratch + 96 := rfl
    rw [hc'] at hw hn
    unfold Within at hw hn
    have cw₁ := h₁.mcR_ctx hb₁ x₁ c₁
    have cw₂ := h₂.mcR_ctx hb₂ x₂ c₂
    have W : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 40) →
        (X86.step callR x₁).mem.readSize .q (nv (a.scratch + 96 + k)) =
          (X86.step callR x₂).mem.readSize .q (nv (a.scratch + 96 + k)) := by
      intro k hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [Nat.add_zero, cw₁.nodes, cw₂.nodes, hD.nodesOffset]
      · rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, cw₁.fields, cw₂.fields, hD.fieldsOffset]
      · rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, cw₁.write, cw₂.write]
      · rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, cw₁.sha, cw₂.sha]
      · rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, cw₁.zero, cw₂.zero, E.link]
    have hk : (p.toNat - (a.scratch + 96)) / 8 * 8 = 0 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 8 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 16 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 32 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 40 := by omega
    have pe : p = nv (a.scratch + 96 + (p.toNat - (a.scratch + 96)) / 8 * 8) +
        BitVec.ofNat 64 ((p.toNat - (a.scratch + 96)) % 8) := by
      rw [nv_add]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; have := p.isLt
      rw [Nat.mod_eq_of_lt (show (p.toNat - (a.scratch + 96)) % 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [pe]
    exact read_of_load (W _ hk) _ (by omega)
  · -- the zero roots
    have t := h₁.adm.valid.text
    have ze := zero_end
    have hz' : Within (e₁.link.base.toNat + zeroHashesOffset) (65 * 32) p := by rw [← z₁]; exact hz
    unfold Within at hz'
    have pe : p = e₁.link.base + BitVec.ofNat 64 (zeroHashesOffset + (p.toNat - (e₁.link.base.toNat + zeroHashesOffset))) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hj : p.toNat - (e₁.link.base.toNat + zeroHashesOffset) < 2080 := by omega
    have z₂ := h₂.mcR_zero hb₂ x₂ c₂ _ hj
    rw [← E.link] at z₂
    rw [pe, h₁.mcR_zero hb₁ x₁ c₁ _ hj, z₂]
  · -- the `Level`
    have hl' : Within (scrLevelAt a.scratch) 80 p := hl
    have L₁ := h₁.mcR_level hb₁ x₁ c₁
    have L₂ := h₂.mcR_level hb₂ x₂ c₂
    rw [topLevel_same h₁ ag] at L₂
    have lf : scrLevelAt a.scratch + 80 ≤ 2 ^ 64 := by unfold scrLevelAt scrLevel; omega
    unfold Within at hl'
    have pe : p = addr (scrLevelAt a.scratch + (p.toNat - scrLevelAt a.scratch)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    rw [pe]
    exact holdsLevel_bytesH L₁ L₂ _ (by omega)
  · -- the slot span: the value bytes
    have e1 : (la m₁ a).slot = MerkleLinks.topSlot m₁ a.type a.value := rfl
    have e2 : (la m₁ a).node = (descriptorAt m₁ a.type).root := rfl
    have e3 : Ssz.Contract.LevelRoot.D (mcR x₁) (la m₁ a) = descriptorAt (mcR x₁) a.type := rfl
    rw [e1, e2, e3, F₁.span] at hs
    exact off p (Or.inr (Or.inl hs))

end Ssz.X86_64.ssz_hash_tree_root
