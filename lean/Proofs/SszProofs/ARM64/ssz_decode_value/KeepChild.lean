import SszProofs.ARM64.ssz_decode_value.KeepStep
import SszProofs.ARM64.ssz_decode_value.IntFacts

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Layout (SlotRef HoldsWritten)
open Ssz.Reference (DState decWalk decodeValue)
open Ssz.Proofs.Reference.CallSite.DecodeChild
open Ssz.Proofs.Reference.DecodeEntry2 (callOk_of_entry room_clause)
open Ssz.Proofs.Reference.DecodeEntry3 (write_inside_entry)
open Ssz.Proofs.Reference.DecodePadding (child_keep resultKeep)
open Ssz.Proofs.Reference.DecodeStores (lastStore_append)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-- The accepted child call's resulting stores have valid physical addresses. -/
private theorem child_lastStore_fit {m : Bytes} {a : Args} (he : entry m a) (hw : writes m a = true)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState}
    (h : TopCall m a j t sc st') (hok : kid m a j t sc st' = .ok st'') :
    ∀ x y, lastStore st''.writes x = some y → x < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, N, hN64, _, _, hstep⟩ := write_inside_entry m a he hw
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  have hacc := Ssz.Proofs.Reference.CallSite.DecodeRel.call_acc hN hE hstep h
  obtain ⟨_, hreg, st2, hw2, _, ws, hws, hin⟩ := room_clause hN hE _ j t sc st' hacc hN64
  have e2 : st2 = st'' := by
    unfold kid at hok
    rw [hok] at hw2
    exact Except.ok.inj hw2.symm
  subst e2
  intro x y hx
  rw [hws, lastStore_append] at hx
  cases hn : lastStore ws x with
  | none =>
    rw [hn] at hx
    exact (top_storesIn he hw h hw x y hx).1
  | some z =>
    have edge := hreg x (hin x (by rw [hn]; simp))
    omega

/-- A physical child that preserves its unstored bytes preserves the parent's unstored bytes. -/
theorem keepsUnstored_child {m : Bytes} {a : Args} (he : entry m a)
    {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState}
    {u f : State} (hs : ChildSetup m (fun p => u.mem.read8 p) a sl t sc st')
    (h : TopCall m a j t sc st') (hok : kid m a j t sc st' = .ok st'')
    (before : KeepsUnstored m a u st')
    (after : resultKeep (fun p => u.mem.read8 p) (childArgs m a j sl room)
      (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p))
    (outside : ∀ p, valueRegion m a p → ¬valueRegion (fun p => u.mem.read8 p) (childArgs m a j sl room) p →
      f.mem.read8 p = u.mem.read8 p) :
    KeepsUnstored m a f st'' := by
  intro hw p hp absent
  have hco := (top_callOk he h).1
  have result := child_result he hs hco _ _ after.1
  unfold kid at hok
  rw [hok] at result
  obtain ⟨r, hr, _⟩ := result.2.2.2 hw
  have wc := (child_nums (j := j) (room := room) he.1 hs).2.2.2.2.2.2.2
  have href : reference (fun p => u.mem.read8 p) (childArgs m a j sl room) = .ok r := by
    rw [child_reference he hs hco.1.2.1 hco.1.1.2.2.2.1]
    exact hr
  obtain ⟨ws, appended, keeps⟩ := child_keep m a he h hok (child_lastStore_fit he hw h hok) r hr
    (valueRegion m a) (fun p => u.mem.read8 p) (fun p => f.mem.read8 p)
    (fun q hq no => by
      by_cases hv : valueRegion (fun p => u.mem.read8 p) (childArgs m a j sl room) q
      · exact after.2 r href (wc.trans hw) q hv no
      · exact outside q hq hv)
  have noNew : lastStore ws p.toNat = none := by
    rw [appended, lastStore_append] at absent
    cases found : lastStore ws p.toNat with
    | none => rfl
    | some v => rw [found] at absent; cases absent
  rw [appended, lastStore_append, noNew] at absent
  exact (keeps p hp noNew).trans (before hw p hp absent)

end Ssz.ARM64.ssz_decode_value
