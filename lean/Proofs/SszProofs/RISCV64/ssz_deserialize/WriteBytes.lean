import SszProofs.RISCV64.ssz_deserialize.WriteReference
import SszProofs.Reference.DecodePadding

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.Baseline
open Ssz.Contract Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.DecodePadding
open Ssz.Proofs.Reference.DecodeWalk (lastStore)
open Ssz.Proofs.Reference.DecodeEntry2 (top_acc inPlaceOf fixed_acc natural_region)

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

end Ssz.RISCV64.ssz_deserialize
