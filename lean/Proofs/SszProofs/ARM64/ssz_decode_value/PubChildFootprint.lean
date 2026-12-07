import SszProofs.ARM64.ssz_decode_value.PubFootprint

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue Ssz.Contract.L0 Ssz.Layout
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs child_nums)
open Ssz.Reference (DState)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Bytes from words -/

theorem readLE_bytes : ∀ (w a : Nat) (m m' : Bytes), readLE m a w = readLE m' a w →
    ∀ i, i < w → m (addr (a + i)) = m' (addr (a + i))
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, a, m, m', h, i, hi => by
    simp only [readLE] at h
    have h1 := UInt8.toNat_lt (byteAt m a)
    have h2 := UInt8.toNat_lt (byteAt m' a)
    have e1 : (byteAt m a).toNat = (byteAt m' a).toNat := by omega
    have e2 : readLE m (a + 1) w = readLE m' (a + 1) w := by omega
    cases i with
    | zero =>
      have := UInt8.toNat_inj.mp e1
      simp only [byteAt] at this
      simpa using congrArg UInt8.toBitVec this
    | succ i =>
      have := readLE_bytes w (a + 1) m m' e2 i (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem sameBytes_of_u64 {m m' : Bytes} {a : Nat} (h : u64At m a = u64At m' a) : SameBytes m' m a 8 := by
  intro i hi
  exact readLE_bytes 8 a m m' h i hi

theorem sameBytes_join {m m' : Bytes} {a : Nat} (h0 : SameBytes m' m a 8) (h1 : SameBytes m' m (a + 8) 8)
    (h2 : SameBytes m' m (a + 16) 8) (h3 : SameBytes m' m (a + 24) 8) : SameBytes m' m a 32 := by
  intro i hi
  by_cases c0 : i < 8
  · exact h0 i c0
  by_cases c1 : i < 16
  · have := h1 (i - 8) (by omega); rwa [show a + 8 + (i - 8) = a + i by omega] at this
  by_cases c2 : i < 24
  · have := h2 (i - 16) (by omega); rwa [show a + 16 + (i - 16) = a + i by omega] at this
  · have := h3 (i - 24) (by omega); rwa [show a + 24 + (i - 24) = a + i by omega] at this

theorem agree_of_sameBytes {m m' : Bytes} {a n : Nat} (h : SameBytes m' m a n) (hf : a + n ≤ 2 ^ 64) :
    Ssz.Proofs.Reference.Frame.AgreeOn (Ssz.Layout.Within a n) m' m := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = BitVec.toNat p - a := ⟨_, rfl⟩
  have := h k (by omega)
  have e : addr (a + k) = p := by
    unfold addr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rwa [e] at this


theorem sameBytes_join2 {m m' : Bytes} {a : Nat} (h0 : SameBytes m' m a 8) (h1 : SameBytes m' m (a + 8) 8) :
    SameBytes m' m a 16 := by
  intro i hi
  by_cases c0 : i < 8
  · exact h0 i c0
  · have := h1 (i - 8) (by omega); rwa [show a + 8 + (i - 8) = a + i by omega] at this

/-- A paired child setup supplies its slot and both cursor words without needing agreement on
additional bytes read by the parent contract. -/
theorem child_agree_narrow {m₁ m₂ mc₁ mc₂ : Bytes} {a : Args} {sl : Nat}
    {t : SlotRef} {sc : Nat} {st : DState} (he : entry m₁ a)
    (ha : AgreeOn (DecRdN m₁ a) m₁ m₂)
    (cs₁ : ChildSetup m₁ mc₁ a sl t sc st) (cs₂ : ChildSetup m₂ mc₂ a sl t sc st)
    (hp : pos m₁ a ≤ st.pos) (hpe : st.pos ≤ endAddr m₁ a) {j room : Nat} :
    AgreeOn (DecRdN mc₁ (childArgs m₁ a j sl room)) mc₁ mc₂ := by
  obtain ⟨_, _, _, _, hmpos, _, hmend, _⟩ := nums_frame_narrow he ha
  obtain ⟨_, _, _, _, hcpos, _, hcend, _⟩ := child_nums (j := j) (room := room) he.1 cs₁
  have hd := descriptorBytes_frame he.1.1 (cs₁.shared.mono fun _ h => Or.inl h)
  have hd₂ := descriptorBytes_frame he.1.1 (ha.mono fun _ h => Or.inl h)
  have s₁ : u64At mc₂ sl = u64At mc₁ sl :=
    (congrArg SlotRef.p cs₂.slot).trans (congrArg SlotRef.p cs₁.slot).symm
  have s₂ : u64At mc₂ (sl + 8) = u64At mc₁ (sl + 8) :=
    (congrArg SlotRef.b cs₂.slot).trans (congrArg SlotRef.b cs₁.slot).symm
  have s₃ : u64At mc₂ (sl + 16) = u64At mc₁ (sl + 16) :=
    (congrArg SlotRef.form cs₂.slot).trans (congrArg SlotRef.form cs₁.slot).symm
  have s₄ : u64At mc₂ (sl + 24) = u64At mc₁ (sl + 24) := cs₂.slotSc.trans cs₁.slotSc.symm
  have hs := sameBytes_join (sameBytes_of_u64 s₁) (sameBytes_of_u64 s₂)
    (sameBytes_of_u64 s₃) (sameBytes_of_u64 s₄)
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro q hq
  rcases hq with hq | hq | hq | hq | ⟨_, hq⟩ | hq
  · change descriptorBytes mc₁ a.desc q at hq
    rw [hd] at hq
    exact (cs₂.shared q (Or.inl (by rw [hd₂]; exact hq))).trans
      ((ha q (Or.inl hq)).trans (cs₁.shared q (Or.inl hq)).symm)
  · change Ssz.Layout.Within a.ctx 48 q at hq
    have h64 : Ssz.Layout.Within a.ctx 64 q := by unfold Ssz.Layout.Within at hq ⊢; omega
    exact (cs₂.shared q (Or.inr (Or.inl h64))).trans
      ((ha q (Or.inr (Or.inl hq))).trans (cs₁.shared q (Or.inr (Or.inl h64))).symm)
  · exact agree_of_sameBytes hs cs₁.slFits q hq
  · exact agree_of_sameBytes (sameBytes_of_u64 (cs₂.cpos.2.trans cs₁.cpos.2.symm)) (by omega) q hq
  · exact agree_of_sameBytes (sameBytes_of_u64 (cs₂.cnext.2.trans cs₁.cnext.2.symm)) (by omega) q hq
  · rw [hcpos, hcend] at hq
    have hq₁ : Ssz.Layout.Within (pos m₁ a) (endAddr m₁ a - pos m₁ a) q := by
      unfold Ssz.Layout.Within at hq ⊢
      omega
    have hq₂ : Ssz.Layout.Within (pos m₂ a) (endAddr m₂ a - pos m₂ a) q := by
      rwa [hmpos, hmend]
    exact (cs₂.enc q hq₂).trans
      ((ha q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq₁)))))).trans (cs₁.enc q hq₁).symm)

/-- The child entry transfers when its call setup gives the second context and the full saved cursor. -/
theorem child_entry_frame_narrow {m m' : Bytes} {a : Args} (he : entry m a)
    (ha : AgreeOn (DecRdN m a) m m') (hctx : Context m' a.ctx a.desc)
    (hn : next m' a = next m a) : entry m' a := by
  obtain ⟨hS, hi, hr, hsc, hp, _, hend, hw⟩ := nums_frame_narrow he ha
  have hfit : Fits a.ctx 64 := he.1.2.2.1
  have hx := sameBytes_of_agree (ha.mono fun _ h => Or.inr (Or.inl h))
    (show Fits a.ctx 48 by unfold Fits at hfit ⊢; omega)
  have hsha : ctxSha m' a.ctx = ctxSha m a.ctx := u64_in hx 32 (by omega)
  have hz : ctxZero m' a.ctx = ctxZero m a.ctx := u64_in hx 40 (by omega)
  have hd := descriptorBytes_frame he.1.1 (ha.mono fun _ h => Or.inl h)
  have hshp (p : Address) : sharedReads m' a.ctx a.desc p = sharedReads m a.ctx a.desc p := by
    unfold sharedReads
    rw [hd, hsha, hz]
  have hS' : DescSame (descriptorAt m a.desc) (descriptorAt m' a.desc) := hS
  have hAS (w n : Nat) : ApartFromShared m' a.ctx a.desc w n ↔ ApartFromShared m a.ctx a.desc w n := by
    unfold ApartFromShared
    rw [hS'.size, hsha, hz]
  have hin : inPlace m' a = inPlace m a := by unfold inPlace; rw [hS.node, hi]
  have hvr (p : Address) : valueRegion m' a p = valueRegion m a p := by
    unfold valueRegion
    rw [hr, hin, hn]
  have href : reference m' a = reference m a := by
    have hb := sameBytes_of_agree (ha.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      he.2.2.2.2.2.2.2.1
    unfold reference
    rw [hi, hr, hsc, hp, hn, hend]
    exact decodeValue_frame hS _ _ _ _ _ _ hb
  -- The four named parts move to `m` one by one; the entry never unfolds them.
  have hWR : WriteRegion m' a ↔ WriteRegion m a := by
    rw [writeRegion_iff, writeRegion_iff]
    simp only [hr, hp, hn, hend, hw, hshp, hin, hvr, href]
  have hWO : WriteOk m' a ↔ WriteOk m a := by
    rw [writeOk_iff, writeOk_iff]
    simp only [hr, hn, hw, href]
  have hMO : MeasureOk m' a ↔ MeasureOk m a := by
    rw [measureOk_iff, measureOk_iff]
    unfold nodeOf
    simp only [hi, hr, hp, hn, hend, hw, hS.node]
  have hWA : WriteAligned m' a ↔ WriteAligned m a := by
    rw [writeAligned_iff, writeAligned_iff]
    unfold nodeOf
    simp only [hi, hr, hn, hw, hS.node]
  -- Conjunct by conjunct: a `simp` over the whole entry leaves the two sides different
  -- enough that matching them puts `if`s on memory values in `whnf`.
  have hnr : ((D m' a).node? (nodeIndex m' a)).getD default = ((D m a).node? (nodeIndex m a)).getD default := by
    rw [hS.node, hi]
  obtain ⟨_, hnode, h1, h2, h3, h4, hpe, hpf, hform, hASc, hap1, hap2, hpart, hwr, hwf, hendBound, hwo,
    hmo, hlv, hwa, hpb, hde⟩ := he
  unfold entry
  refine ⟨hctx, (isNodeAddr_same hS _).mpr hnode, h1, h2, h3, h4, ?_, ?_, ?_, (hAS _ _).mpr hASc, hap1, ?_, ?_,
    hWR.mpr hwr, ?_, ?_, hWO.mpr hwo, hMO.mpr hmo, ?_, hWA.mpr hwa, ?_, ?_⟩
  · rw [hp, hend]; exact hpe
  · rw [hp, hend]; exact hpf
  · rw [hr, hnr]; exact hform
  · rw [hp, hend]; exact hap2
  · rw [hr, hn, hnr]; exact hpart
  · rw [descOf_same hS, hi]; exact hwf
  · rw [hend]; exact hendBound
  · show ((Builder.info (D m' a) (D m' a).fuel (nodeIndex m' a)).map (·.levels)).getD 0 ≤ Builder.maxLevels
    rw [hi, fuel_same hS, info_same hS]; exact hlv
  · unfold nodeOf at hpb ⊢
    rw [hr, hnr]; exact hpb
  · show a.desc + (D m' a).size < 2 ^ 64
    rw [hS.size]; exact hde

end Ssz.ARM64.ssz_decode_value.Pub
