import SszProofs.ARM64.ssz_value_level.Entry

/-!
The values `ssz_value_level` reads, as contract values (`vals`), and the read
conditions `Ok` of `vrun` from the contract entry (`ok_of`).
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Descriptor DescriptorValid descriptorAt CtxFor TypeNode slotAt SlotRef nodeAt
  formPlace kindContainer kindVector kindList kindByteList kindBitList readPart)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem rdv (adm : Adm e m a) (A c : Nat) :
    e.state.mem.read64 (BitVec.ofNat 64 A + BitVec.ofNat 64 c) = BitVec.ofNat 64 (u64At m (A + c)) := by
  rw [off_ofNat, rd64 adm]

/-- The node of the call. -/
abbrev nd (m : Crypto.Baseline.Memory) (a : Args) : TypeNode := nodeAt m a.node

theorem v_p (adm : Adm e m a) : vP e.state = BitVec.ofNat 64 (slotRef m a).p := by
  simp only [vP, aS, reg2 adm]; rw [rdv adm]; rfl
theorem v_b (adm : Adm e m a) : vB e.state = BitVec.ofNat 64 (slotRef m a).b := by
  simp only [vB, aS, reg2 adm]; rw [rdv adm]; rfl
theorem v_form (adm : Adm e m a) : vForm e.state = BitVec.ofNat 64 (slotRef m a).form := by
  simp only [vForm, aS, reg2 adm]; rw [rdv adm]; rfl
theorem v_kind (adm : Adm e m a) : vKind e.state = BitVec.ofNat 64 (nd m a).kind := by
  simp only [vKind, aN, reg1 adm]; rw [rdv adm]; rfl
theorem v_len (adm : Adm e m a) : vLen e.state = BitVec.ofNat 64 (nd m a).length := by
  simp only [vLen, aN, reg1 adm]; rw [rdv adm]; rfl
theorem v_ssz (adm : Adm e m a) : vSsz e.state = BitVec.ofNat 64 (nd m a).sszSize := by
  simp only [vSsz, aN, reg1 adm]; rw [rdv adm]; rfl
theorem v_ch (adm : Adm e m a) : vCh e.state = BitVec.ofNat 64 (nd m a).chunks := by
  simp only [vCh, aN, reg1 adm]; rw [rdv adm]; rfl

theorem v_ea (he : entry m a) (adm : Adm e m a) :
    EA e.state = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
  unfold EA
  rw [reg0 adm, reg1 adm, rdv adm, rdv adm]
  have hc : u64At m (a.ctx + 0) = a.desc + (D m a).nodesOffset := by
    rw [Nat.add_zero]; exact he.1.2.2.2.1
  rw [hc, show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold Descriptor.nodeAddr Ssz.Layout.nodeStride
  have : (D m a).base = a.desc := rfl
  rw [this, Nat.mul_comm 72]; rfl

theorem nd_some (he : entry m a) : (D m a).node? (nodeIndex m a) = some (nd m a) := (node_of he).2.2

theorem nd_get (he : entry m a) : ((D m a).node? (nodeIndex m a)).getD default = nd m a := by
  rw [nd_some he]; rfl

/-- The element of a vector or list node is a node. -/
theorem elem_lt (he : entry m a) (hk : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) :
    (nd m a).element < (D m a).nodesCount := by
  obtain ⟨n, _, hn, _, _, _, _, _, _, _, hvl, _⟩ := he.1.1.2.2.2.2.2.2.2.2.1 _ (node_of he).1
  have hn' : (D m a).node? (nodeIndex m a) = some n := hn
  rw [nd_some he] at hn'
  cases hn'
  exact (hvl hk).2

theorem elem_some (he : entry m a) (hlt : (nd m a).element < (D m a).nodesCount) :
    (D m a).node? (nd m a).element = some (nodeAt m ((D m a).nodeAddr (nd m a).element)) := by
  unfold Descriptor.node?; rw [if_pos hlt]; rfl

theorem elem_ok (he : entry m a) (adm : Adm e m a) (hlt : (nd m a).element < (D m a).nodesCount) :
    ElemOk (D m a) (nd m a).element (EA e.state) (vEsz e.state) (vEkd e.state) (vEms e.state) := by
  have hea := v_ea he adm
  have hs := elem_some he hlt
  refine ⟨hea, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; simp only [vEsz]; rw [hea, rdv adm]; rfl
  · rw [hs]; simp only [vEkd]; rw [hea, rdv adm]; rfl
  · rw [hs]; simp only [vEms]; rw [hea, rdv adm]; rfl
  · rw [hs]; exact u64_lt _
  · rw [hs]; exact u64_lt _

theorem ok30_of (he : entry m a) (adm : Adm e m a) (hlt : (nd m a).element < (D m a).nodesCount) :
    Ok30 e.state (EA e.state) := by
  rw [v_ea he adm]
  have r := fun c (hc : c + 8 ≤ 72) =>
    rdok he adm _ c (node_fits he rfl _ hlt c hc) (node_read he rfl _ hlt c hc)
  exact ⟨r 24 (by decide), fun _ => r 0 (by decide), fun _ _ => r 32 (by decide)⟩

/-! ## The last field record of a progressive container (label 40) -/

theorem shl5_ofNat (k : Nat) (hk : 32 * k < 2 ^ 64) : BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  first | omega | (norm_num; omega) | (simp; omega)

theorem spineFA_eq (fb el len : Nat) (h1 : 0 < len) (hb : fb + 32 * (el + len - 1) + 24 < 2 ^ 64) :
    spineFA (BitVec.ofNat 64 fb) (BitVec.ofNat 64 el) (BitVec.ofNat 64 len) =
      BitVec.ofNat 64 (fb + 32 * (el + len - 1) + 24) := by
  have h : el + len = (el + len - 1) + 1 := by omega
  have e1 : BitVec.ofNat 64 el + BitVec.ofNat 64 len =
      BitVec.ofNat 64 (el + len - 1) + BitVec.ofNat 64 1 := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← h]
  have z : (1#12).zeroExtend 64 = BitVec.ofNat 64 1 := rfl
  unfold spineFA
  rw [z, e1, BitVec.add_sub_cancel, shl5_ofNat _ (by omega), ← BitVec.ofNat_add,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]

theorem shr8_ofNat (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 8 = BitVec.ofNat 64 (x / 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- A container node has a last field record, and its `flags` word lies in the descriptor. -/
theorem fa_facts (he : entry m a) (hk : (nd m a).kind = kindContainer) :
    0 < (nd m a).length ∧
    (D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24 + 8 ≤ 2 ^ 64 ∧
    (D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24 + 8 ≤ a.desc + (D m a).size ∧
    a.desc ≤ (D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24 := by
  have hv := he.1.1
  have hN : Reader.AllValid (D m a) := hv.2.2.2.2.2.2.2.2.1
  have cf := Descriptor.NodeValid.container_fields (hN _ (node_of he).1) (nd_some he) hk
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := hv
  have h2' : (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size := h2
  have hfit' : a.desc + (D m a).size ≤ 2 ^ 64 := hfit
  have hb : (D m a).base = a.desc := rfl
  have fs : Ssz.Layout.fieldStride = 32 := rfl
  have c1 := cf.1
  have c2 := cf.2
  refine ⟨c1, ?_, ?_, ?_⟩ <;> (unfold Descriptor.fieldAddr; rw [hb, fs]; omega)

theorem fa_eq (he : entry m a) (adm : Adm e m a) (hk : (nd m a).kind = kindContainer) :
    spineFA (e.state.mem.read64 (e.state.readReg64 (.gpr 0#5) + 8#64))
      (e.state.mem.read64 (e.state.readReg64 (.gpr 1#5) + 16#64))
      (e.state.mem.read64 (e.state.readReg64 (.gpr 1#5) + 8#64)) =
    BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24) := by
  obtain ⟨hpos, hfit, -, -⟩ := fa_facts he hk
  have hb : (D m a).base = a.desc := rfl
  have fs : Ssz.Layout.fieldStride = 32 := rfl
  have hfit2 : a.desc + (D m a).fieldsOffset + 32 * ((nd m a).element + (nd m a).length - 1) + 24 < 2 ^ 64 := by
    unfold Descriptor.fieldAddr at hfit
    rw [hb, fs] at hfit
    omega
  rw [reg0 adm, reg1 adm, rdv adm a.ctx 8, rdv adm a.node 16, rdv adm a.node 8]
  have hc : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := he.1.2.2.2.2.1
  have e16 : u64At m (a.node + 16) = (nd m a).element := rfl
  have e8 : u64At m (a.node + 8) = (nd m a).length := rfl
  rw [hc, e16, e8, spineFA_eq (a.desc + (D m a).fieldsOffset) (nd m a).element (nd m a).length hpos hfit2]
  unfold Descriptor.fieldAddr
  rw [hb, fs]

theorem fl_read (he : entry m a) (hk : (nd m a).kind = kindContainer) (p : Crypto.Baseline.Address)
    (hp : Ssz.Layout.Within ((D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24) 8 p) :
    Ssz.Layout.descriptorBytes m a.desc p := by
  obtain ⟨-, -, h3, h4⟩ := fa_facts he hk
  show Ssz.Layout.Within a.desc (D m a).size p
  unfold Ssz.Layout.Within at *
  omega

theorem rdok_at (he : entry m a) (adm : Adm e m a) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (hr : ∀ p, Ssz.Layout.Within A 8 p → readable m a p) :
    RdOk e.state (WL (Lv e.state)) (BitVec.ofNat 64 A) := by
  refine ⟨fun i hi => adm.readPerm _ (hr _ (within_offset_nat hA hi)), fun p hp hw => ?_⟩
  rw [within_nat_iff hA] at hp
  unfold WL at hw
  rw [Lv, reg3 adm, within_nat_iff (by have := lvl_fits he; omega)] at hw
  apply not_lv he (hr p hp)
  unfold Ssz.Layout.Within at hw ⊢; omega

theorem v_fl (he : entry m a) (adm : Adm e m a) (hk : (nd m a).kind = kindContainer) :
    vFl e.state = BitVec.ofNat 64 (u64At m ((D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24)) := by
  unfold vFl vFA
  rw [fa_eq he adm hk, rd64 adm]

/-- The count the machine writes for a progressive container is the reference's `lastPosition + 1`. -/
theorem fl_last (he : entry m a) (adm : Adm e m a) (hk : (nd m a).kind = kindContainer) :
    (vFl e.state >>> 8) + (1#12).zeroExtend 64 =
      BitVec.ofNat 64 ((D m a).lastPosition (((D m a).node? (nodeIndex m a)).getD default) + 1) := by
  have hv := he.1.1
  have hN : Reader.AllValid (D m a) := hv.2.2.2.2.2.2.2.2.1
  have cf := Descriptor.NodeValid.container_fields (hN _ (node_of he).1) (nd_some he) hk
  have hlt : (nd m a).element + (nd m a).length - 1 < (D m a).fieldsCount := by omega
  have hl : (D m a).lastPosition (((D m a).node? (nodeIndex m a)).getD default) =
      u64At m ((D m a).fieldAddr ((nd m a).element + (nd m a).length - 1) + 24) / 2 ^ 8 := by
    rw [nd_get he]
    unfold Descriptor.lastPosition Descriptor.field?
    rw [if_pos hlt]
    rfl
  rw [hl, v_fl he adm hk, shr8_ofNat _ (Reader.u64At_lt _ _), show (1#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
    ← BitVec.ofNat_add]

/-! ## The reads -/

theorem slot_read (he : entry m a) (c : Nat) (hc : c + 8 ≤ 32) (p : Crypto.Baseline.Address)
    (hp : Ssz.Layout.Within (a.slot + c) 8 p) : readable m a p := by
  right; left
  unfold Ssz.Layout.Within at *; omega

theorem node_read' (he : entry m a) (c : Nat) (hc : c + 8 ≤ 72) (p : Crypto.Baseline.Address)
    (hp : Ssz.Layout.Within (a.node + c) 8 p) : readable m a p := by
  have h := node_read he rfl _ (node_of he).1 c hc p
  have e : a.node = (descriptorAt m a.desc).nodeAddr (nodeIndex m a) := (node_of he).2.1
  rw [← e] at h
  exact h hp

theorem node_fits' (he : entry m a) (c : Nat) (hc : c + 8 ≤ 72) : a.node + c + 8 ≤ 2 ^ 64 := by
  have h := node_fits he rfl _ (node_of he).1 c hc
  have e : a.node = (descriptorAt m a.desc).nodeAddr (nodeIndex m a) := (node_of he).2.1
  rw [← e] at h
  exact h

theorem span_read {p : Crypto.Baseline.Address} (h : slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p) :
    readable m a p := Or.inr (Or.inr h)

theorem form_ne {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x ≠ 0#64 ↔ x ≠ formPlace := by
  rw [Ne, ofNat_eq_zero hx]; rfl

theorem ok40_of (he : entry m a) (adm : Adm e m a) (hk : (nd m a).kind = kindContainer) : Ok40 e.state := by
  have no := fun c (hc : c + 8 ≤ 72) => rdok he adm a.node c (node_fits' he c hc) (node_read' he c hc)
  have hcf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have c8 := rdok he adm a.ctx 8 (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; omega))))
  rw [← reg1 adm] at no
  rw [← reg0 adm] at c8
  refine ⟨no 56 (by decide), no 8 (by decide), fun _ => ⟨no 16 (by decide), c8, ?_⟩⟩
  rw [fa_eq he adm hk]
  obtain ⟨-, hfit, -, -⟩ := fa_facts he hk
  exact rdok_at he adm _ hfit (fun p hp => Or.inl (Or.inl (fl_read he hk p hp)))

theorem ok_of (he : entry m a) (adm : Adm e m a) : Ok e.state := by
  have hN : Reader.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := he.1.1; exact hN
  obtain ⟨n, hn, hpl, hpp⟩ := slot_cases (D m a) m hN _ _ he.2.2.2.2.1
  rw [nd_some he] at hn
  cases hn
  have hsf : a.slot + 32 ≤ 2 ^ 64 := he.2.2.2.1
  have sl := fun c (hc : c + 8 ≤ 32) => rdok he adm a.slot c (by omega) (slot_read he c hc)
  have no := fun c (hc : c + 8 ≤ 72) => rdok he adm a.node c (node_fits' he c hc) (node_read' he c hc)
  have hcf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have c0 := rdok he adm a.ctx 0 (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; omega))))
  rw [← reg2 adm] at sl
  rw [← reg1 adm] at no
  rw [← reg0 adm] at c0
  have fl := u64_lt (m := m) (a.slot + 16)
  have kl := u64_lt (m := m) a.node
  have pform : vForm e.state ≠ 0#64 ↔ (slotRef m a).form ≠ formPlace := by rw [v_form adm]; exact form_ne fl
  have pkind : ∀ c : Nat, c < 2 ^ 64 → (vKind e.state = BitVec.ofNat 64 c ↔ (nd m a).kind = c) := by
    intro c hc; rw [v_kind adm]; exact ofNat_eq_lit kl hc
  refine ⟨sl 0 (by decide), sl 8 (by decide), sl 16 (by decide), no 0 (by decide), no 8 (by decide),
    no 16 (by decide), no 24 (by decide), no 56 (by decide), c0, ?_, ?_, ?_, ?_⟩
  · intro hk9
    exact ok40_of he adm ((pkind 9 (by decide)).mp hk9)
  · intro hf hk
    have hf' := pform.mp hf
    have hk' : (nd m a).kind ≠ kindContainer := fun h => hk ((pkind 9 (by decide)).mpr h)
    obtain ⟨_, hfit, h24⟩ := hpl hf'
    have h24' := (h24 hk').1
    rw [v_p adm, off_ofNat]
    have rd := fun c (hc : c + 8 ≤ 16) => rdok he adm ((slotRef m a).p + 8) c (by omega) (fun p hp => span_read (by
      unfold slotSpan; rw [if_neg hf']; unfold Ssz.Layout.Within at *; omega))
    exact ⟨rd 0 (by decide), rd 8 (by decide)⟩
  · intro hf hz
    have hf' : (slotRef m a).form = formPlace := by
      by_contra h; exact (pform.mpr h) hf
    have hz' : (nd m a).sszSize = 0 := by
      rw [v_ssz adm] at hz; exact (ofNat_eq_zero (u64_lt _)).mp hz
    obtain ⟨hfit, -⟩ := hpp hf' hz'
    rw [v_p adm]
    have rd := fun c (hc : c + 8 ≤ 16) => rdok he adm ((slotRef m a).p) c (by omega) (fun p hp => span_read (by
      unfold slotSpan; rw [nd_get he, if_pos hf', if_neg (by omega)]; left; unfold Ssz.Layout.Within at *; omega))
    exact ⟨rd 0 (by decide), rd 8 (by decide)⟩
  · refine ⟨fun _ _ hk => ok30_of he adm (elem_lt he (Or.inl ((pkind 7 (by decide)).mp hk))), fun hpart h9 h4 h6 => ?_⟩
    have k9 : (nd m a).kind ≠ kindContainer := fun h => h9 ((pkind 9 (by decide)).mpr h)
    have k4 : (nd m a).kind ≠ kindByteList := fun h => h4 ((pkind 4 (by decide)).mpr h)
    have k6 : (nd m a).kind ≠ kindBitList := fun h => h6 ((pkind 6 (by decide)).mpr h)
    have hrp : ∃ r A cap cnt y, readPart (D m a) m r (nodeIndex m a) A cap cnt = some y := by
      by_cases hf : (slotRef m a).form = formPlace
      · have hz : (nd m a).sszSize = 0 := by
          have := hpart (by rw [v_form adm, hf]; rfl)
          rw [v_ssz adm] at this; exact (ofNat_eq_zero (u64_lt _)).mp this
        obtain ⟨-, r, cap, y, h⟩ := hpp hf hz
        exact ⟨r, _, cap, _, y, h⟩
      · obtain ⟨-, r, cap, y, h⟩ := (hpl hf).2.2 k9
        exact ⟨r, _, cap, _, y, h⟩
    obtain ⟨r, A, cap, cnt, y, h⟩ := hrp
    obtain ⟨hk, -⟩ := part_kind _ _ _ _ _ _ _ _ _ (nd_some he) h
    apply ok30_of he adm
    apply elem_lt he
    rcases hk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h k9

end

end Ssz.ARM64.ssz_value_level
