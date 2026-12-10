import SszProofs.ARM64.ssz_encode_value.PComp2

/-!
The loop of label 65 (`comp_all`) and its exit to label 90: `comp_jc` proves `JComp`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt kindBoolean)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem comp_all (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {E c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) E).kind ≤ kindBoolean) (hc64 : c < 2 ^ 64)
    {u : State} {evs : List Event} (inv0 : CInv e m a E c v 0 u evs) :
    ∀ n, n ≤ c → ∃ u' evs', CInv e m a E c v n u' evs'
  | 0, _ => ⟨u, evs, inv0⟩
  | n + 1, h => by
    obtain ⟨u', evs', i'⟩ := comp_all he A ih hb hs hbk hc64 inv0 n (by omega)
    exact comp_step he A ih hb hs hbk hc64 i' (by omega)

theorem wb_comp {E c v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) E).kind ≤ kindBoolean) :
    wb m a = ePre m a E v c := by
  show Ssz.Reference.encStep _ _ _ _ _ _ = _
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hb,
    Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hs hbk]
  rfl

theorem comp_jc (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) : JComp e m a := by
  intro E c v u evs h pc x25 x26 x27 hb hs hbk hc64 hm hlen
  have e0 : ePre m a E v 0 = ByteArray.empty := rfl
  have ho := out_fits he.entry
  have inv0 : CInv e m a E c v 0 u evs := by
    refine ⟨h, pc, x25, by rw [Nat.sub_zero]; exact x26, by rw [Nat.zero_mul, Nat.add_zero]; exact x27, ?_, ?_, ?_,
      Nat.zero_le _⟩
    · rw [e0]
      apply holdsU64_of (by simp; omega)
      rw [hm, out_M1 he.entry A]; simp
    · intro _ i; exact absurd i.isLt (Nat.not_lt_zero i.val)
    · rw [e0]; simp; omega
  obtain ⟨u1, evs1, inv⟩ := comp_all he A ih hb hs hbk hc64 inv0 c (Nat.le_refl _)
  obtain ⟨u2, s2, c2, j2⟩ := comp_exit (ret := ret e) inv.at_.ctx inv.pc (by rw [inv.x26, Nat.sub_self])
  have hw := wb_comp hb hs hbk
  have g2 : GoodE e m a [pev e.base 5640 (T0 e).sp] := by
    apply good_of_own; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; exact ok_pev (low0' he A)
  refine ⟨u2, _, ⟨inv.at_.seg.trans s2, c2, j2.pc, inv.at_.good.append g2, ?_, ?_, ?_⟩⟩
  · rw [j2.mem, hw]; exact inv.cur
  · intro hwr; rw [j2.mem, hw]; exact inv.out hwr
  · have hl := inv.len
    have h2 := steps_ge he.entry
    have hL : (ePre m a E v c).size = encodedLength m a := by rw [len_eq he, hw]
    rw [hL] at hl
    unfold stepBound at h2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    have q1 : 256 * encMeasure m a * encodedLength m a = 256 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    have q2 : 2 * encMeasure m a * encodedLength m a = 2 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    omega

end

end Ssz.ARM64.ssz_encode_value
