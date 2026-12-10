import SszProofs.ARM64.ssz_encode_value.PVar4

/-!
Label 70 as a whole: the table head (`var_head`), the loop (`var_all`) and its exit to
label 90: `var_jv` proves `JVar`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt)
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem var_all (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {E c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    {u : State} {evs : List Event} (inv0 : VInv e m a E c v 0 u evs) :
    ∀ n, n ≤ c → ∃ u' evs', VInv e m a E c v n u' evs'
  | 0, _ => ⟨u, evs, inv0⟩
  | n + 1, h => by
    obtain ⟨u', evs', i'⟩ := var_all he A ih hb hs hc64 inv0 n (by omega)
    exact var_step he A ih hb hs hc64 i' (by omega)

theorem var_ready (he : entry m a) (A : Adm e m a) {E c v : Nat}
    {u : State} {evs : List Event} (h : At e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 5700)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (hm : u.mem = M1 e m a) (hlen : evs.length ≤ 50) :
    ∃ t tr, VInv e m a E c v 0 t tr := by
  have ho := out_fits he
  have htab := table_le he hb hs
  have hsz0 : (nB m a E c v 0).size = 4 * c := by
    rw [nB_zero, ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]; simp
  obtain ⟨u1, s1, c1, pc1, m1, x28, x24, r1⟩ := var_head (ret := ret e) (A := Oc m a) h.ctx pc rfl rfl rfl h.x21 (curS he A)
    (by rw [hm]; exact out_M1 he A)
  have l := low0' he A
  have g1 : GoodE e m a [aev e.base 5700 (T0 e).sp false (Kc a + 0#64), pev e.base 5704 (T0 e).sp,
      aev e.base 5708 (T0 e).sp true (Kc a + 0#64), pev e.base 5712 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd l fun p h => Or.inr (cur_w he p h), ok_pev l, ok_wr l (cur_w he), ok_pev l⟩
  have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have inv0 : VInv e m a E c v 0 u1 (evs ++ [aev e.base 5700 (T0 e).sp false (Kc a + 0#64), pev e.base 5704 (T0 e).sp,
      aev e.base 5708 (T0 e).sp true (Kc a + 0#64), pev e.base 5712 (T0 e).sp]) := by
    refine ⟨h1, pc1, x24, by rw [r1 _ (by decide) (by decide) (by decide), x25],
      by rw [r1 _ (by decide) (by decide) (by decide), x26], by rw [r1 _ (by decide) (by decide) (by decide), x27]; rfl,
      x28, ?_, fun _ i hi hh => absurd ⟨Nat.zero_le _, by rw [hsz0] at hi; omega⟩ hh, ?_, Nat.zero_le _, ?_⟩
    · rw [hsz0]
      apply holdsU64_of (by omega)
      rw [m1, read64_write64_same, x26, shl2 c hc64, ofNat_add]
    · rw [hsz0]
      have := lv_pos he
      have q : 256 * encMeasure m a * (4 * c) = 1024 * (encMeasure m a * c) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm, ← Nat.mul_assoc 256 4, Nat.mul_left_comm]
      have q2 : c ≤ encMeasure m a * c := Nat.le_mul_of_pos_left _ this
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [m1, hm]
      exact saved_after_cursor A he saved_at_start _
  exact ⟨u1, _, inv0⟩

theorem var_jv (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) : JVar e m a := by
  intro E c v u evs h pc x25 x26 x27 hb hs hc64 hm hlen
  obtain ⟨u1, tr, inv0⟩ := var_ready he.entry A h pc x25 x26 x27 hb hs hc64 hm hlen
  have l := low0' he A
  obtain ⟨u2, evs2, inv⟩ := var_all he A ih hb hs hc64 inv0 c (Nat.le_refl _)
  obtain ⟨u3, s3, c3, t3⟩ := var_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x24, if_pos (Nat.le_refl _)] at t3
  have hw := wb_var hb hs
  have g3 : GoodE e m a [pev e.base 5716 (T0 e).sp, pev e.base 5720 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_pev l⟩
  refine ⟨u3, _, ⟨inv.at_.seg.trans s3, c3, t3.pc, inv.at_.good.append g3, ?_, ?_, ?_⟩⟩
  · rw [t3.mem, hw]; exact inv.cur
  · intro hwr; rw [t3.mem, hw]
    exact outH_holds (inv.out hwr) (fun i hi hh => by
      have := nB_size (m := m) (a := a) (E := E) (c := c) (v := v) (k := c); omega)
  · have hl := inv.len
    have h2 := steps_ge he.entry
    have hL : (nB m a E c v c).size = encodedLength m a := by rw [len_eq he, hw]
    rw [hL, Nat.sub_self] at hl
    unfold stepBound at h2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    have q1 : 256 * encMeasure m a * encodedLength m a = 256 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    have q2 : 2 * encMeasure m a * encodedLength m a = 2 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    omega

end

end Ssz.ARM64.ssz_encode_value
