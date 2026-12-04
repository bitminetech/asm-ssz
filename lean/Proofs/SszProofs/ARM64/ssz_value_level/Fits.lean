import SszProofs.ARM64.ssz_value_level.Result

/-!
Every field of the reference `Level` of `ssz_value_level` is below 2^64 on the contract entry
(`level_fits`), so each is a u64 that `HoldsLevel` can hold. The proof follows the blocks of
`valueLevelWalk` (as `Result.agreeV` does) with the bounds of a valid descriptor and slot.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Descriptor DescriptorValid descriptorAt CtxFor TypeNode slotAt SlotRef nodeAt
  formPlace kindContainer kindVector kindList kindByteList kindBitList kindBoolean readPart partOffset partCount
  Level HoldsLevel HoldsU64 modePacked modeFixed modeVariable modeFields modePositions mixinActiveFields depthSpine
  valueFuel readVar)
open Ssz.Reference (valueLevel valueLevelWalk vlPrologue levelDepth vlFields vlPositions vlContainer vlPart
  vlElements vlPacked)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Every field of a `Level` is below 2^64. -/
def Below (L : Level) : Prop := ∀ k, k < 10 → lvN L k < 2 ^ 64

theorem below_pro (d : Nat) (hd : d < 2 ^ 64) : Below (vlPrologue d) := by
  intro k hk
  interval_cases k <;> simp only [vlPrologue, lvN] <;> omega

theorem below_lm {L : Level} (hL : Below L) (c : Nat) (hc : c < 2 ^ 64) :
    Below { L with length := c, mixin := 1 } := by
  intro k hk
  have h := hL k hk
  interval_cases k <;> simp only [lvN] at h ⊢ <;> omega

theorem below_packed {L : Level} (hL : Below L) (addr len : Nat) (ha : addr < 2 ^ 64) (hl : len + 31 < 2 ^ 64) :
    Below (vlPacked L addr len) := by
  intro k hk
  have h := hL k hk
  interval_cases k <;> simp only [vlPacked, lvN, modePacked] at h ⊢ <;> omega

theorem below_fields {L : Level} (hL : Below L) (nodeAddr count addr : Nat) (h1 : nodeAddr < 2 ^ 64)
    (h2 : count < 2 ^ 64) (h3 : addr < 2 ^ 64) : Below (vlFields L nodeAddr count addr) := by
  intro k hk
  have h := hL k hk
  interval_cases k <;> simp only [vlFields, lvN, modeFields] at h ⊢ <;> omega

theorem below_positions {L : Level} (hL : Below L) (nodeAddr last addr : Nat) (h1 : nodeAddr < 2 ^ 64)
    (h2 : last + 1 < 2 ^ 64) (h3 : addr < 2 ^ 64) : Below (vlPositions L nodeAddr last addr) := by
  intro k hk
  have h := hL k hk
  interval_cases k <;> simp only [vlPositions, lvN, modePositions, mixinActiveFields] at h ⊢ <;> omega

theorem below_container (D : Descriptor) {L : Level} (hL : Below L) (i addr : Nat)
    (h1 : D.nodeAddr i < 2 ^ 64) (h2 : ((D.node? i).getD default).length < 2 ^ 64)
    (h3 : D.lastPosition ((D.node? i).getD default) + 1 < 2 ^ 64) (h4 : addr < 2 ^ 64) :
    Below (vlContainer D L i addr) := by
  unfold vlContainer
  dsimp only
  split
  · exact below_positions hL _ _ _ h1 h3 h4
  · exact below_fields hL _ _ _ h1 h2 h4

theorem below_elements (D : Descriptor) {L : Level} (hL : Below L) (e start count : Nat)
    (hA : D.nodeAddr e < 2 ^ 64) (hm : ((D.node? e).getD default).memSize < 2 ^ 64) (hs : start < 2 ^ 64)
    (hc : count < 2 ^ 64)
    (hp : (vlElements D L e start count).mode = modePacked → (vlElements D L e start count).b + 31 < 2 ^ 64) :
    Below (vlElements D L e start count) := by
  unfold vlElements at hp ⊢
  dsimp only at hp ⊢
  generalize (D.node? e).getD default = en at hm hp
  by_cases h0 : en.sszSize = 0
  · rw [if_pos h0]
    intro k hk
    have h := hL k hk
    interval_cases k <;> simp only [lvN, modeVariable] at h ⊢ <;> omega
  · rw [if_neg h0]
    by_cases hb : en.kind ≤ kindBoolean
    · rw [if_pos hb]
      rw [if_neg h0, if_pos hb] at hp
      exact below_packed hL _ _ hs (hp rfl)
    · rw [if_neg hb]
      intro k hk
      have h := hL k hk
      interval_cases k <;> simp only [lvN, modeFixed] at h ⊢ <;> omega

theorem below_part (D : Descriptor) {L : Level} (hL : Below L) (i part count : Nat)
    (hpart : part < 2 ^ 64) (hc : count < 2 ^ 64) (hA : D.nodeAddr i < 2 ^ 64)
    (hl : ((D.node? i).getD default).length < 2 ^ 64)
    (hlp : D.lastPosition ((D.node? i).getD default) + 1 < 2 ^ 64)
    (hkk : ((D.node? i).getD default).kind = kindByteList ∨ ((D.node? i).getD default).kind = kindBitList ∨
      ((D.node? i).getD default).kind = kindList ∨ ((D.node? i).getD default).kind = kindVector ∨
      ((D.node? i).getD default).kind = kindContainer)
    (hel : (((D.node? i).getD default).kind = kindList ∨ ((D.node? i).getD default).kind = kindVector) →
      D.nodeAddr ((D.node? i).getD default).element < 2 ^ 64 ∧
        ((D.node? ((D.node? i).getD default).element).getD default).memSize < 2 ^ 64)
    (hp : (vlPart D L i part count).mode = modePacked → (vlPart D L i part count).b + 31 < 2 ^ 64) :
    Below (vlPart D L i part count) := by
  unfold vlPart at hp ⊢
  generalize hg : (D.node? i).getD default = n at hl hlp hkk hel hp
  dsimp only at hp ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9]
    rw [if_pos k9] at hp
    rw [← hg] at hl hlp
    exact below_container D hL i part hA hl hlp hpart
  rw [if_neg k9]
  rw [if_neg k9] at hp
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4]
    rw [if_pos k4] at hp
    exact below_packed (below_lm hL count hc) _ _ hpart (hp rfl)
  rw [if_neg k4]
  rw [if_neg k4] at hp
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6]
    rw [if_pos k6] at hp
    exact below_packed (below_lm hL count hc) _ _ hpart (hp rfl)
  rw [if_neg k6]
  rw [if_neg k6] at hp
  have hk78 : n.kind = kindList ∨ n.kind = kindVector := by
    rcases hkk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k9
  obtain ⟨hA2, hm2⟩ := hel hk78
  by_cases k8 : n.kind = kindList
  · rw [if_pos k8]
    rw [if_pos k8] at hp
    exact below_elements D (below_lm hL count hc) _ _ _ hA2 hm2 hpart hc hp
  · rw [if_neg k8]
    rw [if_neg k8] at hp
    exact below_elements D hL _ _ _ hA2 hm2 hpart hc hp

/-! ## The numbers of a valid descriptor and slot -/

theorem node_below (D : Descriptor) (i : Nat) :
    ((D.node? i).getD default).length < 2 ^ 64 ∧ ((D.node? i).getD default).memSize < 2 ^ 64 := by
  by_cases h : i < D.nodesCount
  · simp only [Descriptor.node?, if_pos h, Option.getD_some]
    exact ⟨Reader.u64At_lt _ _, Reader.u64At_lt _ _⟩
  · simp only [Descriptor.node?, if_neg h, Option.getD_none]
    exact ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩

theorem lastPosition_below (D : Descriptor) (n : TypeNode) : D.lastPosition n + 1 < 2 ^ 64 := by
  unfold Descriptor.lastPosition Descriptor.field?
  by_cases h : n.element + n.length - 1 < D.fieldsCount
  · rw [if_pos h]
    have := Reader.u64At_lt D.mem (D.fieldAddr (n.element + n.length - 1) + 24)
    show u64At D.mem (D.fieldAddr (n.element + n.length - 1) + 24) / 2 ^ 8 + 1 < 2 ^ 64
    omega
  · rw [if_neg h]
    show 0 / 2 ^ 8 + 1 < 2 ^ 64
    decide

theorem addrBelow (m : Crypto.Baseline.Memory) (d : Nat) (hv : DescriptorValid m d) :
    ∀ j, j < (descriptorAt m d).nodesCount → (descriptorAt m d).nodeAddr j < 2 ^ 64 := by
  intro j hj
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := hv
  have hb : (descriptorAt m d).base = d := rfl
  unfold Descriptor.nodeAddr
  unfold Fits at hfit
  unfold Ssz.Layout.nodeStride at h1 ⊢
  unfold Ssz.Layout.fieldStride at h2
  rw [hb]
  have : 72 * j + 72 ≤ 72 * (descriptorAt m d).nodesCount := by omega
  omega

/-- The part addresses of a valid slot are below 2^64 (`SlotFits` ends each value strictly below 2^64). -/
theorem slot_part_lt (D : Descriptor) (m : Crypto.Baseline.Memory) (i : Nat) (s : SlotRef) (n : TypeNode)
    (hn : D.node? i = some n) (hs : SlotValid D m i s) :
    (s.form ≠ formPlace → n.kind ≠ kindContainer → s.p + partOffset m (s.p + 8) < 2 ^ 64) ∧
    (s.form = formPlace → n.sszSize = 0 → s.b + partOffset m s.p < 2 ^ 64) := by
  obtain ⟨hi, hsome, _, hfits⟩ := hs
  unfold slotValue at hsome
  unfold SlotFits at hfits
  rw [hn] at hsome
  dsimp only at hsome
  simp only [Option.getD_some, hn] at hfits
  constructor
  · intro hf hk
    rw [if_neg hf] at hsome hfits
    split at hsome
    rotate_left; · simp at hsome
    rename_i hv
    split at hsome
    rotate_left; · simp at hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg hk] at hx
    split at hx
    rotate_left; · cases hx
    rename_i hoff
    have ho := hoff.2.2
    have hfit := hfits.2
    unfold partOffset at ho ⊢
    omega
  · intro hf hs0
    rw [if_pos hf] at hsome hfits
    rw [if_neg (by omega)] at hsome hfits
    omega

section

variable {m : Crypto.Baseline.Memory} {a : Args}

theorem below_W (he : entry m a) : Below (W m a) := by
  have hN : Reader.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := he.1.1; exact hN
  have hkz := ValueLevelWalk.kind_ne_zero m a.desc he.1.1
  have hW : valueLevel (D m a) m (nodeIndex m a) (slotRef m a) = W m a :=
    (ValueLevelWalk.valueLevelWalk_eq _ hkz (ValueLevelWalk.spineOk m a.desc he.1.1) _ _ _).symm
  have HP : (W m a).mode = modePacked → (W m a).b + 31 < 2 ^ 64 := fun h =>
    (Cover.packed_nowrap m a he _ hW h).2.2.1
  have hAd := addrBelow m a.desc he.1.1
  obtain ⟨n, hn, hpl, hpp⟩ := slot_cases (D m a) m hN _ _ he.2.2.2.2.1
  rw [nd_some he] at hn
  cases hn
  have hget := nd_get he
  obtain ⟨hpn, hpp2⟩ := slot_part_lt (D m a) m _ _ (nd m a) (nd_some he) he.2.2.2.2.1
  have hnode : (D m a).nodeAddr (nodeIndex m a) < 2 ^ 64 := hAd _ (node_of he).1
  have hnb := node_below (D m a) (nodeIndex m a)
  have hlast := lastPosition_below (D m a) (((D m a).node? (nodeIndex m a)).getD default)
  have hch : (nd m a).chunks < 2 ^ 64 := u64_lt (m := m) (a.node + 56)
  have hpro : Below (vlPrologue (levelDepth (nd m a).chunks)) := by
    apply below_pro
    have := Reader.bitLength_le ((nd m a).chunks - 1) (by omega)
    unfold levelDepth
    omega
  have hel : (((D m a).node? (nodeIndex m a)).getD default).kind = kindList ∨
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindVector →
      (D m a).nodeAddr (((D m a).node? (nodeIndex m a)).getD default).element < 2 ^ 64 ∧
        ((((D m a).node? (((D m a).node? (nodeIndex m a)).getD default).element).getD default).memSize < 2 ^ 64) := by
    intro hk
    rw [hget] at hk ⊢
    have hlt := elem_lt he hk.symm
    exact ⟨hAd _ hlt, (node_below (D m a) _).2⟩
  have hkk : ∀ r A cap cnt y, readPart (D m a) m r (nodeIndex m a) A cap cnt = some y →
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindByteList ∨
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindBitList ∨
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindList ∨
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindVector ∨
      (((D m a).node? (nodeIndex m a)).getD default).kind = kindContainer := by
    intro r A cap cnt y h
    rw [hget]
    exact (part_kind _ _ _ _ _ _ _ _ _ (nd_some he) h).1
  unfold W valueLevelWalk at HP ⊢
  rw [hget] at HP ⊢
  dsimp only at HP ⊢
  by_cases hf : (slotRef m a).form = formPlace
  · rw [if_neg (not_not.mpr hf)]
    rw [if_neg (not_not.mpr hf)] at HP
    by_cases hz : (nd m a).sszSize = 0
    · rw [if_pos hz]
      rw [if_pos hz] at HP
      obtain ⟨hfit, r, cap, y, hr⟩ := hpp hf hz
      exact below_part (D m a) hpro _ _ _ (hpp2 hf hz) (Reader.u64At_lt _ _) hnode hnb.1 hlast (hkk r _ cap _ y hr)
        hel HP
    · rw [if_neg hz]
      rw [if_neg hz] at HP
      by_cases k9 : (nd m a).kind = kindContainer
      · rw [if_pos k9]
        exact below_container (D m a) hpro _ _ hnode hnb.1 hlast (Reader.u64At_lt m a.slot)
      rw [if_neg k9]
      rw [if_neg k9] at HP
      by_cases k7 : (nd m a).kind = kindVector
      · rw [if_pos k7]
        rw [if_pos k7] at HP
        have hlt := elem_lt he (Or.inl k7)
        exact below_elements (D m a) hpro _ _ _ (hAd _ hlt) (node_below (D m a) _).2 (Reader.u64At_lt m a.slot)
          (by have := hnb.1; rw [hget] at this; exact this) HP
      · rw [if_neg k7]
        rw [if_neg k7] at HP
        exact below_packed hpro _ _ (Reader.u64At_lt m a.slot) (HP rfl)
  · rw [if_pos hf]
    rw [if_pos hf] at HP
    by_cases k9 : (nd m a).kind = kindContainer
    · rw [if_pos k9]
      exact below_container (D m a) hpro _ _ hnode hnb.1 hlast (Reader.u64At_lt m a.slot)
    rw [if_neg k9]
    rw [if_neg k9] at HP
    obtain ⟨-, hfit, h24⟩ := hpl hf
    obtain ⟨-, r, cap, y, hr⟩ := h24 k9
    exact below_part (D m a) hpro _ _ _ (hpn hf k9) (Reader.u64At_lt _ _) hnode hnb.1 hlast (hkk r _ cap _ y hr)
      hel HP

theorem level_fits (he : entry m a) : ∀ k, k < 10 → lvN (W m a) k < 2 ^ 64 := below_W he

end

end Ssz.ARM64.ssz_value_level
