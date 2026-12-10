import SszProofs.RISCV64.ssz_hash_tree_root.PubE

/-! `ssz_hash_tree_root`: the two `ssz_level_root` call memories of two runs agree on `RdR`
(`callR_pub`): the descriptor and the value bytes keep their entry values; the `Ctx` fields
(bytes 0 to 47) hold the same words; the zero roots are the same image bytes; the `Level` holds
the same reference `Level` (`topLevel_same`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (vlArgs ctxOf lrArgs topLevel)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- Equal little-endian numbers: equal bytes. -/
theorem readLE_bytes_eqH (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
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
    · have := readLE_bytes_eqH M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

/-- Two memories that hold one `Level` at `A` have the same 80 bytes there. -/
theorem holdsLevel_bytesH {M M' : Crypto.Baseline.Memory} {A : Nat} {l : Level} (h : HoldsLevel M A l)
    (h' : HoldsLevel M' A l) : ∀ i < 80, M (addr (A + i)) = M' (addr (A + i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h'
  intro i hi
  have g : ∀ d, u64At M (A + d) = u64At M' (A + d) → d ≤ i → i < d + 8 → M (addr (A + i)) = M' (addr (A + i)) :=
    fun d hd h1 h2 => by
      have := readLE_bytes_eqH M M' 8 (A + d) hd (i - d) (by omega)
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


theorem byte_of_u64eqH {M M' : Bytes} {A : Nat} (h : u64At M A = u64At M' A) (i : Nat) (hi : i < 8) :
    M (addr (A + i)) = M' (addr (A + i)) := by
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact BitVec.eq_of_toNat_eq e1.symm

/-- Two memories that hold the zero table at `z` agree on its bytes. -/
theorem zt_bytes_eq {m m' : Bytes} {z : Nat} (h : ZeroTable m z) (h' : ZeroTable m' z) {p : Address}
    (hp : Within z (65 * 32) p) : m p = m' p := by
  obtain ⟨-, h1⟩ := h
  obtain ⟨-, h2⟩ := h'
  have pl := p.isLt
  unfold Within at hp
  have hd : (p.toNat - z) / 32 ≤ 64 := by omega
  have hj : (p.toNat - z) % 32 < 32 := Nat.mod_lt _ (by omega)
  have e := (h1 _ hd).trans (h2 _ hd).symm
  have q : ∀ (M : Bytes), (bytesAt M (z + 32 * ((p.toNat - z) / 32)) 32)[(p.toNat - z) % 32]? =
      some (byteAt M (z + 32 * ((p.toNat - z) / 32) + (p.toNat - z) % 32)) := fun M => by
    rw [getElem?_pos _ _ (by rw [bytesAt_size]; exact hj), Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]
  have g := congrArg (fun B : ByteArray => B[(p.toNat - z) % 32]?) e
  simp only [q] at g
  have g2 := Option.some.inj g
  have pe : p = addr (z + 32 * ((p.toNat - z) / 32) + (p.toNat - z) % 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [pe]
  have := congrArg UInt8.toBitVec g2
  exact this

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The `end` word of the `Ctx` in the first call memory. -/
theorem word1_end (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64) :
    u64At (mc1 e m a) (a.scratch + 120) = 0 := by
  have hin : ∀ j, 8 ≤ j → j + 8 ≤ 144 → ∀ i < 8, InScr a (ofN (a.scratch + j) + ofN i) :=
    fun j h1 h2 i hi => inScr_of hF h1 h2 rfl hi
  rw [mc1_scr adm hb hs hF 3 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 120)
    (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 120 (by omega) (by omega))
    (by scrAp)]
  rfl

end

section
variable {m₁ m₂ : Bytes} {a : Args}

theorem valueBytes_same (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    valueBytes m₂ a.type a.value = valueBytes m₁ a.type a.value := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := ent
  have hD := descSame' hv ag
  have hda : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (ag p (Or.inl hp)).symm
  have hva : AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  have hv₂ : (descriptorAt m₂ a.type).root < (descriptorAt m₂ a.type).nodesCount := by
    rw [hD.root, hD.nodesCount]; exact hv.2.2.2.2.2.2.2.1
  rw [← Ssz.Proofs.Reference.Frame.topSpan_eq m₂ a.type a.value hv₂,
    ← Ssz.Proofs.Reference.Frame.topSpan_eq m₁ a.type a.value hv.2.2.2.2.2.2.2.1,
    Ssz.Proofs.Reference.Frame.topSlot_frame hv hda, hD.root]
  exact hA.slotSame.span

theorem readable_same (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (p : Address) :
    readable m₂ a p ↔ readable m₁ a p := by
  have hD := descSame' ent.1.1 ag
  have hdb : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type := by
    funext q; unfold descriptorBytes; rw [hD.size]
  unfold readable
  rw [hdb, valueBytes_same ent ag]

theorem topLevel_same (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    topLevel m₂ a = topLevel m₁ a := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := ent
  have hda : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (ag p (Or.inl hp)).symm
  have hva : AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  show Ssz.Reference.valueLevel (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
      (Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value) = _
  rw [Ssz.Proofs.Reference.Frame.topSlot_frame hv hda, hA.same.root]
  exact Ssz.Proofs.Reference.Frame.valueLevel_frame hA

end

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two `ssz_level_root` call memories agree on `RdR`. -/
theorem callR_pub (ent₁ : entry m₁ a) (ent₂ : entry m₂ a) (adm₁ : Adm b e₁ m₁ a) (adm₂ : Adm b e₂ m₂ a)
    (hb : 128 ≤ b) (hbig : ¬scr m₁ a < nScr m₁ a) (hbase : e₁.base = e₂.base)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {s₁ out₁ s₂ out₂ : CPU}
    (h₁ : After1 b e₁ m₁ a s₁ out₁) (h₂ : After1 b e₂ m₂ a s₂ out₂) :
    ∀ p, RdR (mc2 m₁ a out₁) (lrArgs m₁ a) p → mc2 m₁ a out₁ p = mc2 m₂ a out₂ p := by
  have hv := ent₁.1.1
  have hv₂ := ent₂.1.1
  have hD := descSame' hv ag
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [scr_same ent₁ ag, nScr_same hv ag]; exact hbig
  have hs₁ := big_scr hv hbig
  have hs₂ := big_scr hv₂ hbig₂
  have sF₁ := (facts ent₁ adm₁).sF
  have sF₂ := (facts ent₂ adm₂).sF
  unfold scr at sF₁ sF₂ hs₁ hs₂
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have M₁ := mem2 ent₁ adm₁ hb hbig h₁
  have M₂ := mem2 ent₂ adm₂ hb hbig₂ h₂
  have S₁ := setup2 ent₁ adm₁ hb hbig h₁
  have F₁ := Ssz.Proofs.Reference.CallSite.HashTreeRootCall.facts ent₁ S₁
  have W₁ := words1 adm₁ hb (by unfold scr; omega) hF
  have W₂ := words1 adm₂ hb (by unfold scr; omega) hF
  have E₁ := word1_end adm₁ hb (by unfold scr; omega) hF
  have E₂ := word1_end adm₂ hb (by unfold scr; omega) hF
  have off : ∀ p, readable m₁ a p → mc2 m₁ a out₁ p = mc2 m₂ a out₂ p := fun p hp => by
    rw [M₁.readable p hp, M₂.readable p ((readable_same ent₁ ag p).mpr hp)]
    exact ag p hp
  intro p hp
  rcases hp with (hd | hc | hz) | hl | hs
  · have hd' : descriptorBytes (mc2 m₁ a out₁) a.type p := hd
    rw [F₁.descBytes] at hd'
    exact off p (Or.inl hd')
  · have hc' : Within (a.scratch + 96) 48 p := hc.1
    have hin : InScr a p := by unfold InScr Within at *; omega
    rw [M₁.scr p hin, M₂.scr p hin]
    have W : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40) →
        u64At (mc1 e₁ m₁ a) (a.scratch + 96 + k) = u64At (mc1 e₂ m₂ a) (a.scratch + 96 + k) := by
      intro k hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Nat.add_zero, W₁.nodes, W₂.nodes, nOff_same hv ag]
      · rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, W₁.fields, W₂.fields, fOff_same hv ag]
      · rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, W₁.write, W₂.write]
      · rw [show a.scratch + 96 + 24 = a.scratch + 120 by omega, E₁, E₂]
      · rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, W₁.sha, W₂.sha]
      · rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, W₁.zero, W₂.zero, hbase]
    unfold Within at hc'
    have hk : (p.toNat - (a.scratch + 96)) / 8 * 8 = 0 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 8 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 16 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 24 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 32 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 40 := by omega
    have pe : p = addr (a.scratch + 96 + (p.toNat - (a.scratch + 96)) / 8 * 8 + (p.toNat - (a.scratch + 96)) % 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_ofNat]
      have := p.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [pe]
    exact byte_of_u64eqH (W _ hk) _ (by omega)
  · have hz₁ : ctxZero (mc2 m₁ a out₁) (ctxOf a) = (zv e₁.base).toNat := by
      unfold ctxZero ctxOf scrCtx
      rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, word2 M₁ hF (by omega) (by omega)]
      exact W₁.zero
    have hz' : Within (zv e₁.base).toNat (65 * 32) p := by rw [← hz₁]; exact hz
    have Z₁ := zt_holds adm₁ M₁.image
    have Z₂ := zt_holds adm₂ M₂.image
    rw [← hbase] at Z₂
    exact zt_bytes_eq Z₁ Z₂ hz'
  · have hl' : Within (Ssz.Reference.scrLevelAt a.scratch) 80 p := hl
    have L₁ := lev2 ent₁ adm₁ hbig h₁
    have L₂ := lev2 ent₂ adm₂ hbig₂ h₂
    rw [topLevel_same ent₁ ag] at L₂
    have lf : Ssz.Reference.scrLevelAt a.scratch + 80 ≤ 2 ^ 64 := by
      unfold Ssz.Reference.scrLevelAt scrLevel; omega
    unfold Within at hl'
    have pe : p = addr (Ssz.Reference.scrLevelAt a.scratch + (p.toNat - Ssz.Reference.scrLevelAt a.scratch)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]; omega
    rw [pe]
    exact holdsLevel_bytesH L₁ L₂ _ (by omega)
  · have e1 : (lrArgs m₁ a).slot = Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value := rfl
    have e2 : (lrArgs m₁ a).node = (descriptorAt m₁ a.type).root := rfl
    have e3 : (lrArgs m₁ a).desc = a.type := rfl
    rw [e1, e2, e3, F₁.span] at hs
    exact off p (Or.inr (Or.inl hs))

end

end Ssz.RISCV64.ssz_hash_tree_root
