import SszProofs.ARM64.ssz_encode_value.Cont6

/-!
Label 40 as a whole: the head (`cont_head`), pass 1, pass 2 and the exit to label 90.
`cont_j40` proves `J40`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt HoldsU64 HoldsBytes)
open Ssz.Reference (nodeRec fieldRecs fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem p2_all (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : State} {evs : List Event} (inv0 : P2 e m a v 0 u evs) :
    ∀ n, n ≤ (fsl m a).length → ∃ u' evs', P2 e m a v n u' evs'
  | 0, _ => ⟨u, evs, inv0⟩
  | n + 1, h => by
    obtain ⟨u', evs', i'⟩ := p2_all he A ih hb inv0 n (by omega)
    exact p2_step he A ih hb i' (by omega)

theorem p2_exit (he : EntryK m a) (A : Adm e m a) {v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : State} {evs : List Event} (inv : P2 e m a v (fsl m a).length u evs) :
    ∃ u' evs', Done e m a u' evs' := by
  have l := low0' he A
  obtain ⟨u1, s1, c1, t1⟩ := p2_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, if_pos (Nat.le_refl _)] at t1
  have hw := wb_fields he.entry hb
  have g : GoodE e m a [pev e.base 5444 (T0 e).sp, pev e.base 5448 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_pev l⟩
  refine ⟨u1, _, ⟨inv.at_.seg.trans s1, c1, t1.pc, inv.at_.good.append g, ?_, ?_, ?_⟩⟩
  · rw [t1.mem, hw]; exact inv.cur
  · intro hwr; rw [t1.mem, hw]
    exact outH_holds (inv.out hwr) (fun i _ hh => by obtain ⟨j, h1, h2, _⟩ := hh; omega)
  · have hl := inv.len
    have h2 := steps_ge he.entry
    have hL : (vB m a v (fsl m a).length).size = encodedLength m a := by rw [len_eq he, hw]
    rw [hL] at hl
    unfold stepBound at h2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    have q1 : 256 * encMeasure m a * encodedLength m a = 256 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    have q2 : 2 * encMeasure m a * encodedLength m a = 2 * (encMeasure m a * encodedLength m a) :=
      Nat.mul_assoc _ _ _
    omega

theorem cont_ready (he : entry m a) (A : Adm e m a) (ih : IHyp m a)
    {v : Nat} {u : State} {evs : List Event} (h : At e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 5308)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hm : u.mem = M1 e m a) (hlen : evs.length ≤ 40) :
    ∃ t tr, P2 e m a v 0 t tr := by
  have l := low0' he A
  have ho := out_fits he
  obtain ⟨hfl, _⟩ := fsl_len he hb
  obtain ⟨okE, vE, fE⟩ := nfld he A 16 (by omega)
  obtain ⟨okL, vL, fL⟩ := nfld he A 8 (by omega)
  obtain ⟨okF, vF, fF⟩ := fields_T0 he A
  obtain ⟨u1, s1, c1, pc1, m1, x25, x26, x27, x28, r1⟩ := cont_head (ret := ret e) (S := Oc m a) h.ctx pc
    rfl rfl rfl rfl rfl rfl h.x20 h.x19 h.x21 okE okF okL (curS he A) (by rw [hm]; exact out_M1 he A)
  have nn : nd m a = Ssz.Layout.nodeAt m a.node := (node_of he).2.2
  have el : u64At m (a.node + 16) = (nd m a).element := by rw [nn]; rfl
  have ln : u64At m (a.node + 8) = (nd m a).length := by rw [nn]; rfl
  have g1 : GoodE e m a [aev e.base 5308 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
      aev e.base 5312 (T0 e).sp false (Xc a + 8#64), pev e.base 5316 (T0 e).sp,
      aev e.base 5320 (T0 e).sp false (BitVec.ofNat 64 a.node + 8#64), aev e.base 5324 (T0 e).sp false (Kc a + 0#64),
      pev e.base 5328 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd l fE, ok_rd l fF, ok_pev l, ok_rd l fL, ok_rd l fun p h => Or.inr (cur_w he p h), ok_pev l⟩
  have rr1 : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 →
      u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => r1 j
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
  have e0 : fP m a v 0 = ByteArray.empty := rfl
  have inv0 : P1 e m a v 0 u1 (evs ++ [aev e.base 5308 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
      aev e.base 5312 (T0 e).sp false (Xc a + 8#64), pev e.base 5316 (T0 e).sp,
      aev e.base 5320 (T0 e).sp false (BitVec.ofNat 64 a.node + 8#64), aev e.base 5324 (T0 e).sp false (Kc a + 0#64),
      pev e.base 5328 (T0 e).sp]) := by
    refine ⟨h.ext s1 c1 g1 (fun j hj => rr1 j (by rcases hj with h | h | h <;> simp [h])), pc1,
      by rw [rr1 _ (by simp)]; exact x22, ?_, ?_, x27, x28, ?_, fun _ i hi _ => absurd hi (Nat.not_lt_zero i), ?_,
      Nat.zero_le _, by rw [m1, hm]; exact saved_at_start⟩
    · rw [x25, vF, vE, el]
    · rw [x26, vL, ln, hfl]
    · rw [e0]
      apply holdsU64_of (by simp; omega)
      rw [m1, hm, out_M1 he A]; simp
    · rw [e0]
      have : Rs (fsl m a) 0 = 0 := by simp [Rs]
      rw [this]; simp; omega
  obtain ⟨u2, evs2, i2⟩ := p1_all he A ih hb inv0 _ (Nat.le_refl _)
  exact p1_done he A i2

theorem cont_j40 (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) : J40 e m a := by
  intro v u evs h pc x22 hb hm hlen
  obtain ⟨u3, evs3, i3⟩ := cont_ready he.entry A ih h pc x22 hb hm hlen
  obtain ⟨u4, evs4, i4884⟩ := p2_all he A ih hb i3 _ (Nat.le_refl _)
  exact p2_exit he A hb i4884

end

end Ssz.ARM64.ssz_encode_value
