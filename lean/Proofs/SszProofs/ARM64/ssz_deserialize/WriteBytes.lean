import SszProofs.Reference.CallSiteDecodeTop2
import SszProofs.Reference.DecodePadding

namespace Ssz.ARM64.ssz_deserialize

open Crypto.Baseline
open Ssz.Contract Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.DecodePadding
open Ssz.Proofs.Reference.DecodeWalk (lastStore)
open Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores
open Ssz.Proofs.Reference.DecodeEntry2 (top_acc inPlaceOf fixed_acc natural_region top_callOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

private theorem fixedTop_ok {go : Prop} [Decidable go] {walk : Except Nat DState}
    {wrong finish memSize size : Nat} {st : DState}
    (h : (if go then Except.error wrong else
      match walk with
      | .error c => Except.error c
      | .ok t => if t.pos ≠ finish then Except.error Status.TRAILING_BYTES else Except.ok (t, memSize)) = .ok (st, size)) :
    walk = .ok st := by
  split at h
  · cases h
  · cases walk with
    | error c => cases h
    | ok t =>
      change (if t.pos ≠ finish then Except.error Status.TRAILING_BYTES else Except.ok (t, memSize)) =
        Except.ok (st, size) at h
      split at h
      · cases h
      · exact congrArg Except.ok (congrArg Prod.fst (Except.ok.inj h))

private theorem variableTop_ok {skip : Prop} [Decidable skip] {walk : Except Nat DState}
    {finish v size : Nat} {st : DState}
    (h : (match walk with
      | .error c => Except.error c
      | .ok t => if skip then Except.ok (t, t.next - v)
        else if t.pos ≠ finish then Except.error Status.TRAILING_BYTES else Except.ok (t, t.next - v)) = .ok (st, size)) :
    walk = .ok st := by
  cases walk with
  | error c => cases h
  | ok t =>
    change (if skip then Except.ok (t, t.next - v)
      else if t.pos ≠ finish then Except.error Status.TRAILING_BYTES else Except.ok (t, t.next - v)) =
      Except.ok (st, size) at h
    split at h
    · exact congrArg Except.ok (congrArg Prod.fst (Except.ok.inj h))
    · split at h
      · cases h
      · exact congrArg Except.ok (congrArg Prod.fst (Except.ok.inj h))

/-- The accepted write pass contains an accepted decoder walk. -/
theorem topWalk_ok {D : Descriptor} {m : Memory} {v start count size : Nat} {st : DState}
    (h : deTopWalk D m v start count = .ok (st, size)) :
    decWalk D m (start + count) (valueFuel D) D.root (deSlot D v) count (deState D v start) = .ok st := by
  unfold deSlot deState deTopWalk at *
  by_cases hfixed : (nodeRec D D.root).sszSize ≠ 0
  · simp only [ite_eq_left hfixed] at h ⊢
    exact fixedTop_ok h
  · simp only [ite_eq_right hfixed] at h ⊢
    exact variableTop_ok h

/-- Every actual store named by the original walk fits in the measured range. -/
theorem topStores_fit {m : Memory} {d v start count size : Nat} {st : DState}
    (hv : DescriptorValid m d) (hc : count < 2 ^ 64) (hend : start + count ≤ 2 ^ 56)
    (htop : deTopWalk (descriptorAt m d) m v start count = .ok (st, size))
    (hsize : v + size < 2 ^ 64) {x : Nat} {y : UInt8} (h : lastStore st.writes x = some y) : x < 2 ^ 64 := by
  have hN := Ssz.Proofs.Reference.DecodeComposes.allValid_of m d hv
  have hE := Ssz.Proofs.Reference.DecodeComposes.noEmpty_of m d hv
  have hwalk := topWalk_ok htop
  have H := top_acc m d v start count hv hc hend st size htop
  change Ssz.Proofs.Reference.DecodeEntry2.AccOk (descriptorAt m d) m (start + count) start v (v + size)
    (valueFuel (descriptorAt m d)) (descriptorAt m d).root (deSlot (descriptorAt m d) v) count
    (deState (descriptorAt m d) v start) at H
  obtain ⟨hco, ⟨st', hwalk', hn⟩, hlo, hin, _⟩ := H
  rw [hwalk] at hwalk'
  cases hwalk'
  obtain ⟨ws, hws, hp⟩ := natural_region hN hE _ _ _ _ _ _ hco hwalk
  simp only [deState, List.nil_append] at hws
  have hr := hp x (by rw [← hws, h]; simp)
  by_cases hfixed : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0
  · have hslot : (deSlot (descriptorAt m d) v).form = formPlace := by
      unfold deSlot
      rw [ite_eq_left hfixed]
    have hv' := (fixed_acc hN hE _ _ _ _ _ _ hco hfixed hwalk).1
    rw [ite_eq_left hslot] at hr
    rcases hr with hpart | hnext
    · have hp' := (deSlot_bp (descriptorAt m d) v).2
      omega
    · omega
  · have hslot : (deSlot (descriptorAt m d) v).form ≠ formPlace := by
      unfold deSlot
      rw [ite_eq_right hfixed]
      exact (by decide : formTop ≠ formPlace)
    rw [ite_eq_right hslot] at hr
    exact Nat.lt_trans hr.2 (Nat.lt_of_le_of_lt (hn.resolve_left hfixed) hsize)

/-- A byte of the write pass follows the original top walk, including padding initialized by the caller. -/
theorem topByteAfter {m before after : Memory} {d ctx sl c start count v nx room : Nat}
    (hs : TopSetup m before d ctx sl c start count v nx)
    (he : DecodeValue.entry before (topArgs m d ctx sl c room))
    (hw : DecodeValue.writes before (topArgs m d ctx sl c room) = true)
    {st : DState}
    (hwalk : decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d))
      (descriptorAt m d).root (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start) = .ok st)
    (hfit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64)
    (hres : resultKeep before (topArgs m d ctx sl c room) 0 after) {x : Nat} (hx : x < 2 ^ 64)
    (hregion : DecodeValue.valueRegion before (topArgs m d ctx sl c room) (addr x))
    : byteAt after x = (lastStore st.writes x).getD (byteAt before x) := by
  have hv := hs.valid
  have hN := Ssz.Proofs.Reference.DecodeComposes.allValid_of m d hv
  have hE := Ssz.Proofs.Reference.DecodeComposes.noEmpty_of m d hv
  have hco := top_callOk' hs
  have hwalk' := (top_walk_eq hs).trans hwalk
  obtain ⟨re, ro⟩ := Ssz.Proofs.Reference.CallSite.DecodeRef.ref_walk (m := m) hN hE hv rfl hco
  cases hr : decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v)
    count start nx (start + count) with
  | error err => rw [(re err).mp hr] at hwalk'; cases hwalk'
  | ok dec =>
    have href := (top_reference (room := room) hs).trans hr
    obtain ⟨⟨⟨hidx, hform, hdesc, _, hpart⟩, hpos⟩, _⟩ := hco
    have hsW := facts_gen m d _ _ _ _ _ _ hv hidx (Nat.le_add_right _ _) hform hdesc hpart dec hr st hwalk'
    have hsK := written_iff_stored_gen m d _ _ _ _ _ _ hv hidx (Nat.le_add_right _ _) hform hdesc hpart dec hr st hwalk' hfit (addr x)
    cases h : lastStore st.writes x with
    | none =>
      have hnone : ¬WrittenAt dec.writes (addr x) := by
        intro hw'
        exact (hsK.mp hw') (by rw [toNat_addr_lt hx, h])
      have hkeep := hres.2 dec href hw (addr x) hregion hnone
      show (⟨after (addr x)⟩ : UInt8) = _
      rw [hkeep]
      rfl
    | some y =>
      have hphys := hres.1
      unfold DecodeValue.result at hphys
      rw [href] at hphys
      exact hsW.2 after (hphys.2.2.2 hw) x y h

theorem topByte {m before after : Memory} {d ctx sl c start count v nx room : Nat}
    (hs : TopSetup m before d ctx sl c start count v nx)
    (he : DecodeValue.entry before (topArgs m d ctx sl c room))
    (hw : DecodeValue.writes before (topArgs m d ctx sl c room) = true)
    {st : DState}
    (hwalk : decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d))
      (descriptorAt m d).root (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start) = .ok st)
    (hfit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64)
    (hres : resultKeep before (topArgs m d ctx sl c room) 0 after) {x : Nat} (hx : x < 2 ^ 64)
    (hregion : DecodeValue.valueRegion before (topArgs m d ctx sl c room) (addr x))
    (hz : byteAt before x = 0) : byteAt after x = (lastStore st.writes x).getD 0 := by
  rw [topByteAfter hs he hw hwalk hfit hres hx hregion, hz]

/-- The accepted variable top walk skips the caller's capacity word. -/
theorem topHeaderNoStore {m : Memory} {d v start count size : Nat} {st : DState}
    (valid : DescriptorValid m d) (hc : count < 2 ^ 64) (he : start + count ≤ 2 ^ 56)
    (hvar : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize = 0)
    (htop : deTopWalk (descriptorAt m d) m v start count = .ok (st, size))
    {x : Nat} (lo : v ≤ x) (hi : x < v + 8) :
    lastStore st.writes x = none := by
  have hw := topWalk_ok htop
  have call := top_callOk m d v start count valid hc he
  have hn := allValid_of m d valid
  have hE := noEmpty_of m d valid
  generalize descriptorAt m d = D at hw call hn hE hvar
  open Ssz.Proofs.Reference.CallSite.DecodeTop in
  unfold deSlot deState at hw
  have hnonfixed : ¬ (nodeRec D D.root).sszSize ≠ 0 := not_not_intro hvar
  simp only [ite_eq_right hnonfixed] at hw call
  obtain ⟨⟨⟨root, form, ⟨desc, hdesc, hWf⟩, _, _⟩, _⟩, hFuel⟩ := call
  have order : start ≤ start + count := Nat.le_add_right start count
  have fromStart : start = start + 0 := (Nat.add_zero _).symm
  have rel : 0 ≤ start + count - start := Nat.zero_le _
  have obtained := walkOk_all (m := m) order hn hE (valueFuel D) D.root ⟨v, v, formTop⟩ count 0 D.fuel
    ⟨start, 0, []⟩ desc root hFuel form hdesc hWf fromStart rel
  rw [hw] at obtained
  cases hdec : V010.deser desc (dat m start (start + count)) 0 count with
  | error c =>
    rw [hdec] at obtained
    cases obtained
  | ok res =>
    rcases res with ⟨val, rel'⟩
    rw [hdec] at obtained
    obtain ⟨st', hst, _, _, after⟩ := obtained
    cases hst
    have nonplace : formTop ≠ formPlace := by decide
    unfold After at after
    simp only [ite_eq_right nonplace] at after
    obtain ⟨img, imgv, _, _⟩ := after
    obtain ⟨ws, hws, sr⟩ := sOk_all (m := m) order hn hE (valueFuel D) D.root ⟨v, v, formTop⟩ count 0 D.fuel
      ⟨start, 0, []⟩ desc root hFuel form hdesc hWf fromStart rel
      (fun h => False.elim (nonplace h)) val rel' st hdec hw
    unfold SRes at sr
    simp only [ite_eq_right nonplace, ite_eq_left rfl] at sr
    have Hr := (sr img imgv).2 x
    rw [hws, List.nil_append, Hr]
    unfold imgT
    rw [ite_eq_left lo]
    change cell (keepHeader img) (x - v) = none
    rw [cell_keepHeader, ite_eq_left (by omega : x - v < 8)]


/-- A successful top walk passes the native trailing-byte test whenever that test is reached. -/
theorem topPosition {D : Descriptor} {m : Memory} {v start count size : Nat} {st : DState}
    (h : deTopWalk D m v start count = .ok (st, size))
    (checked : (nodeRec D D.root).sszSize ≠ 0 ∨
      ((nodeRec D D.root).kind ≠ kindByteList ∧ (nodeRec D D.root).kind ≠ kindBitList)) :
    st.pos = start + count := by
  have wake := topWalk_ok h
  unfold deTopWalk at h
  dsimp only at h
  unfold Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot Ssz.Proofs.Reference.CallSite.DecodeTop.deState at wake
  by_cases hf : (nodeRec D D.root).sszSize ≠ 0
  · simp only [ite_eq_left hf] at h wake
    rw [wake] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i q
        exact not_not.mp q
  · simp only [ite_eq_right hf] at h wake
    rw [wake] at h
    simp only at h
    have ht : ¬((nodeRec D D.root).kind = kindByteList ∨ (nodeRec D D.root).kind = kindBitList) := by
      obtain ⟨x, y⟩ := checked.resolve_left hf
      exact fun q => q.elim x y
    rw [ite_eq_right ht] at h
    split at h
    · cases h
    · rename_i q
      exact not_not.mp q

end Ssz.ARM64.ssz_deserialize
