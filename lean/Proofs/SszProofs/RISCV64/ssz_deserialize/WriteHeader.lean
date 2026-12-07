import SszProofs.RISCV64.ssz_deserialize.WriteBytes

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.DecodeComposes
open Ssz.Proofs.Reference.DecodeStores
open Ssz.Proofs.Reference.DecodeEntry2 (top_callOk)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

end Ssz.RISCV64.ssz_deserialize
