import SszProofs.ARM64.ssz_value_level.OkOf
import SszProofs.ARM64.ssz_value_level.Cover

/-!
The `Level` fields that `ssz_value_level` writes agree with the branch-level
reference `valueLevelWalk` on the contract entry (`agreeV`), and the contract
result follows when every field of the reference `Level` is below 2^64
(Equal.lean, `holds_of`). The fields `a` and `b` of the reference can be 2^64
(a part of zero entries that starts at 2^64).
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Descriptor DescriptorValid descriptorAt CtxFor TypeNode slotAt SlotRef nodeAt
  formPlace kindContainer kindVector kindList kindByteList kindBitList readPart partOffset partCount Level
  HoldsLevel HoldsU64 modePacked depthSpine chunksSpine)
open Ssz.Reference (valueLevel valueLevelWalk vlPrologue levelDepth vlFields vlPart vlElements vlPacked)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

/-- The reference `Level` of the call. -/
abbrev W (m : Crypto.Baseline.Memory) (a : Args) : Level := valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a)

theorem rdv2 (adm : Adm e m a) (A c d : Nat) :
    e.state.mem.read64 (BitVec.ofNat 64 A + BitVec.ofNat 64 c + BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (u64At m (A + c + d)) := by
  rw [off_ofNat, rdv adm]

theorem agreeV (he : entry m a) (adm : Adm e m a) : Agree (GV e.state) (W m a) := by
  have hN : Reader.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := he.1.1; exact hN
  have hbf : (D m a).BitLengthFits := he.1.1.2.2.2.2.2.2.2.2.2.2.2.2
  have hkz := ValueLevelWalk.kind_ne_zero m a.desc he.1.1
  have hW : valueLevel (D m a) m (nodeIndex m a) (slotRef m a) = W m a :=
    (ValueLevelWalk.valueLevelWalk_eq _ hkz (ValueLevelWalk.spineOk m a.desc he.1.1) _ _ _).symm
  have HP : (W m a).mode = modePacked → (W m a).b + 31 < 2 ^ 64 := fun h =>
    (Cover.packed_nowrap m a he _ hW h).2.2.1
  obtain ⟨n, hn, hpl, hpp⟩ := slot_cases (D m a) m hN _ _ he.2.2.2.2.1
  rw [nd_some he] at hn
  cases hn
  have hget := nd_get he
  have hN1 : aN e.state = BitVec.ofNat 64 ((D m a).nodeAddr (nodeIndex m a)) := by
    rw [aN, reg1 adm, ← (node_of he).2.1]
  have kl := u64_lt (m := m) a.node
  have fl := u64_lt (m := m) (a.slot + 16)
  have pkind : ∀ c : Nat, c < 2 ^ 64 → (vKind e.state = BitVec.ofNat 64 c ↔ (nd m a).kind = c) := by
    intro c hc; rw [v_kind adm]; exact ofNat_eq_lit kl hc
  have hel : (nd m a).kind ≠ kindContainer → (nd m a).kind ≠ kindByteList → (nd m a).kind ≠ kindBitList →
      (∃ r A cap cnt y, readPart (D m a) m r (nodeIndex m a) A cap cnt = some y) →
      ElemOk (D m a) (nd m a).element (EA e.state) (vEsz e.state) (vEkd e.state) (vEms e.state) := by
    intro k9 k4 k6 ⟨r, A, cap, cnt, y, h⟩
    obtain ⟨hk, -⟩ := part_kind _ _ _ _ _ _ _ _ _ (nd_some he) h
    apply elem_ok he adm
    apply elem_lt he
    rcases hk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h k9
  have hbl : ∀ r A cap cnt y, readPart (D m a) m r (nodeIndex m a) A cap cnt = some y →
      (nd m a).kind = kindBitList → cnt + 7 < 2 ^ 64 := by
    intro r A cap cnt y h h6
    obtain ⟨-, hc⟩ := part_kind _ _ _ _ _ _ _ _ _ (nd_some he) h
    have := hbf _ _ (nd_some he) (Or.inr h6)
    have := hc h6
    omega
  have hpro : Agree4 (Gp e.state) (vlPrologue (levelDepth (nd m a).chunks)) := by
    rw [Gp, v_ch adm]; exact aPro _ _ (u64_lt _)
  have hS : vCh e.state = spineCh ↔ (vlPrologue (levelDepth (nd m a).chunks)).depth = depthSpine := by
    show vCh e.state = spineCh ↔ levelDepth (nd m a).chunks = depthSpine
    rw [v_ch adm, ValueLevelWalk.levelDepth_eq,
      (ValueLevelWalk.spineOk m a.desc he.1.1) _ _ (nd_some he)]
    have esp : spineCh = BitVec.ofNat 64 chunksSpine := by first | rfl | decide
    rw [esp]
    exact ofNat_eq_lit (u64_lt (m := m) (a.node + 56)) (by decide)
  have hfl : (((D m a).node? (nodeIndex m a)).getD default).kind = kindContainer → vCh e.state = spineCh →
      (vFl e.state >>> 8) + (1#12).zeroExtend 64 =
        BitVec.ofNat 64 ((D m a).lastPosition (((D m a).node? (nodeIndex m a)).getD default) + 1) :=
    fun hk _ => fl_last he adm (by rw [hget] at hk; exact hk)
  unfold GV
  unfold W valueLevelWalk at HP ⊢
  rw [hget] at HP ⊢
  dsimp only at HP ⊢
  by_cases hf : (slotRef m a).form = formPlace
  · rw [if_neg (by rw [v_form adm]; exact (form_ne fl).not.mpr (not_not.mpr hf)), if_neg (not_not.mpr hf)]
    rw [if_neg (not_not.mpr hf)] at HP
    by_cases hz : (nd m a).sszSize = 0
    · rw [if_pos (by rw [v_ssz adm, hz]), if_pos hz]
      rw [if_pos hz] at HP
      obtain ⟨hfit, r, cap, y, hr⟩ := hpp hf hz
      refine a20 (D m a) _ _ _ hpro hN1 (by rw [v_len adm, hget]) ?_ ?_ (by rw [v_kind adm, hget]) (by rw [hget]; exact kl)
        (by rw [hget]; exact fun k9 k4 k6 => hel k9 k4 k6 ⟨r, _, cap, _, y, hr⟩)
        (by rw [hget]; exact hbl r _ cap _ y hr) HP hS hfl
      · rw [v_b adm, v_p adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, rdv adm, off_ofNat]; rfl
      · rw [v_p adm, rdv adm]; rfl
    · rw [if_neg (by rw [v_ssz adm]; exact (ofNat_eq_zero (u64_lt _)).not.mpr hz), if_neg hz]
      by_cases k9 : (nd m a).kind = kindContainer
      · rw [if_pos ((pkind 9 (by decide)).mpr k9), if_pos k9]
        exact a40 (D m a) _ _ hpro (v_p adm) hN1 (by rw [hget]; exact v_len adm) hS (fun _ => fl_last he adm k9)
      rw [if_neg (fun h => k9 ((pkind 9 (by decide)).mp h)), if_neg k9]
      rw [if_neg hz, if_neg k9] at HP
      by_cases k7 : (nd m a).kind = kindVector
      · rw [if_pos ((pkind 7 (by decide)).mpr k7), if_pos k7]
        rw [if_pos k7] at HP
        exact a30 (D m a) _ _ _ hpro (v_p adm) (v_len adm) (elem_ok he adm (elem_lt he (Or.inl k7))) HP
      rw [if_neg (fun h => k7 ((pkind 7 (by decide)).mp h)), if_neg k7]
      rw [if_neg k7] at HP
      exact a50 hpro (v_p adm) (v_ssz adm) (HP rfl)
  · rw [if_pos (by rw [v_form adm]; exact (form_ne fl).mpr hf), if_pos hf]
    rw [if_pos hf] at HP
    by_cases k9 : (nd m a).kind = kindContainer
    · rw [if_pos ((pkind 9 (by decide)).mpr k9), if_pos k9]
      exact a40 (D m a) _ _ hpro (v_p adm) hN1 (by rw [hget]; exact v_len adm) hS (fun _ => fl_last he adm k9)
    rw [if_neg (fun h => k9 ((pkind 9 (by decide)).mp h)), if_neg k9]
    rw [if_neg k9] at HP
    obtain ⟨-, hfit, h24⟩ := hpl hf
    obtain ⟨-, r, cap, y, hr⟩ := h24 k9
    refine a20 (D m a) _ _ _ hpro hN1 (by rw [v_len adm, hget]) ?_ ?_ (by rw [v_kind adm, hget]) (by rw [hget]; exact kl)
      (by rw [hget]; exact fun k9 k4 k6 => hel k9 k4 k6 ⟨r, _, cap, _, y, hr⟩)
      (by rw [hget]; exact hbl r _ cap _ y hr) HP hS hfl
    · rw [v_p adm, rdv2 adm, off_ofNat]; rfl
    · rw [v_p adm, rdv2 adm]; rfl

end

end Ssz.ARM64.ssz_value_level
