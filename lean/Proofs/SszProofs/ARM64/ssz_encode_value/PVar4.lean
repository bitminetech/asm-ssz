import SszProofs.ARM64.ssz_encode_value.PVar3

/-!
`var_step`: one element of label 71, from `VInv k` to `VInv (k + 1)`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt formNested)
open Ssz.Reference (nodeRec patchOffset holeBytes walkFrom u32Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestStep nestSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem var_step_accepted (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {E c v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (inv : VInv e m a E c v k u evs) (hk : k < c) (accepted : ElemAccepted m a E c v k) :
    ∃ u' evs', VInv e m a E c v (k + 1) u' evs' := by
  have l := low0' he A
  have ho := out_fits he
  have hcf := cur_fits he
  have htab := table_le he hb hs
  have nbs := nB_size (m := m) (a := a) (E := E) (c := c) (v := v) (k := k)
  obtain ⟨h8, sp, hw1, hlt⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_var_in he.1.1 (slotValid he) hb hs hk
  obtain ⟨sfP, srP⟩ := span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.inSpan_sub sp h8)
  obtain ⟨okS, vS, fS⟩ := rd3 he A (x := walkFrom m k v) (by omega) srP
  rw [← BitVec.add_zero (BitVec.ofNat 64 (walkFrom m k v))] at okS vS fS
  -- 808, 812
  obtain ⟨u1, s1, c1, t1⟩ := var_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x24, toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have g1 : GoodE e m a [pev e.base 4468 (T0 e).sp, pev e.base 4472 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_pev l⟩
  have h1 := inv.at_.ext s1 c1 g1 (fun j _ => t1.regs j)
  have r1 : ∀ j, u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := t1.regs
  -- 816 to 832
  have T4 : u1.readReg64 (.gpr 28#5) + (u1.readReg64 (.gpr 24#5) <<< 2) = BitVec.ofNat 64 (out m a + 4 * k) := by
    rw [r1, r1, inv.x28, inv.x24, shl2 k (by omega), ofNat_add]
  have hC : u1.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (nB m a E c v k).size) := by
    rw [t1.mem]; exact rd_cur inv.cur
  have dsub : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - u1.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [r1, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨u2, s2, c2, pc2, m2, r2⟩ := var_off (ret := ret e) (wr := wrc m a) c1 t1.pc rfl rfl rfl
    (by rw [r1, inv.at_.x21]) (by rw [r1, inv.at_.x19]) (curS he A) (wr_T0 he A) hC
    (by rw [dsub]; exact shr32_ofNat accepted.1)
    (by
      rw [T4]
      intro hwr
      have hw := (wr_ne he).mp hwr
      refine ⟨fun i hi => ?_, fun p hp => Or.inl (within_out he hw (by omega) hp)⟩
      rw [ofNat_add]
      have := (out_i he A hw (i := 4 * k + i) (by omega)).2.2.2.2
      rwa [← Nat.add_assoc] at this)
  rw [T4] at m2
  rw [dsub] at m2
  have r2' : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a b d => by
    rw [r2 j a b d, r1]
  have gO : GoodE e m a (offTr e.base (T0 e).sp (Xc a) (Kc a) (u1.readReg64 (.gpr 28#5))
      (u1.readReg64 (.gpr 24#5)) (wrc m a)) := by
    apply good_of_own
    intro ev hev
    unfold offTr at hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
    · exact ok_rd l fun p h => Or.inr (cur_w he p h)
    · exact ok_pev l
    · exact ok_pev l
    · exact ok_pev l
    · exact ok_rd l (ctxw_fp he)
    · exact ok_pev l
    · split at hev
      · simp at hev
      · rename_i hwr
        have hw := (wr_ne he).mp hwr
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl
        · refine ok_bev l fun i hi => ⟨fun _ => ?_, fun c => absurd c (by decide)⟩
          rw [show u1.readReg64 (.gpr 28#5) + (u1.readReg64 (.gpr 24#5) <<< 2) = _ from T4, ofNat_add]
          have := (out_i he A hw (i := 4 * k + i) (by omega)).2.1
          rwa [← Nat.add_assoc] at this
  have h2 := h1.ext s2 c2 gO (fun j hj => by
    rw [r2 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide)])
  have hwrc : writes m a = true → wrc m a ≠ 0#64 := fun h => (wr_ne he).mpr h
  have m1u : u1.mem = u.mem := t1.mem
  -- the cursor and the encoding bytes at u2
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size) := by
    apply u64_congr inv.cur
    intro i hi
    show u2.mem.read8 _ = u.mem.read8 _
    rw [m2, ← m1u]
    split
    · rfl
    · rename_i hz
      have hw : writes m a = true := (wr_ne he).mp hz
      apply w32_out
      rw [within_nat_iff (by omega)]
      intro hin
      have := (out_i he A hw (i := 4 * k + ((BitVec.ofNat 64 (a.cursor + i)).toNat - (out m a + 4 * k)))
        (by unfold Ssz.Layout.Within at hin; omega)).2.2.1
      apply this
      unfold Ssz.Layout.Within at hin ⊢
      rw [toNat_ofNat_lt (by omega)] at hin ⊢
      rw [toNat_ofNat_lt (by omega)]
      omega
  have saved2 : SavedOut e m a u2.mem := by
    rw [m2]
    split
    · rw [m1u]; exact inv.saved
    · rename_i hz
      refine saved_after (mem := u1.mem) A he (by rw [m1u]; exact inv.saved) ?_
      intro p hw _
      apply w32_out
      exact fun hp => hw (within_out he ((wr_ne he).mp hz) (by omega) hp)
  have hP64 : walkFrom m k v < 2 ^ 64 := by omega
  obtain ⟨u3, f, evs1, t', sg, ct', Q, at3, tm, vs⟩ := var_call (ret := ret e) c2 pc2 (slotW0 he A)
    rfl rfl rfl rfl rfl rfl rfl rfl (by rw [r2' _ (by decide) (by decide) (by decide), inv.x27])
    (by rw [r2' _ (by decide) (by decide) (by decide), inv.x25]) okS
    (Q := fun u3 f evs1 => ∃ cb : ByteArray, GoodE e m a (mkEvent e.sha (.bl bl904) u3 :: evs1) ∧
      evs1.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧
      nB m a E c v (k + 1) = nP m a E c v k ++ cb ∧
      (nP m a E c v k).size + cb.size ≤ encodedLength m a ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (nP m a E c v k).size + cb.size) ∧
      SavedOut e m a f.mem ∧
      (writes m a = true → OutH (fun p => f.mem.read8 p) (out m a) (nP m a E c v k ++ cb)
        (fun i => 4 * (k + 1) ≤ i ∧ i < 4 * c)))
    (fun u3 c3 at3 => by
      have pc3 : u3.pc = e.base + BitVec.ofNat 64 4536 := at3.pc
      have hsl := slot_ser he A at3.mem
      have hcur3 : HoldsU64 (fun p => u3.mem.read8 p) a.cursor (out m a + (nP m a E c v k).size) := by
        rw [nP_size hk]; exact cur_ser he A at3.mem cur2
      obtain ⟨f, evs1, cb, sg, cf, cr, g, st, _, hw, hroom, cur', bytes', unch⟩ :=
        call_at (o := 4536) (j := E) (t := nestSlot m v k) (pre := nP m a E c v k)
          he A ih c3 pc3 (by decide) i4536 (by rw [pc3]; exact tgt_bl _ 4536 _ (by decide))
          (by rw [at3.x0, r2' _ (by decide) (by decide) (by decide), inv.at_.x19]) at3.x1 at3.x2
          (by rw [at3.x3, r2' _ (by decide) (by decide) (by decide), inv.at_.x21])
          (by rw [hsl, toNat_ofNat_lt hP64]; rfl) hcur3
          (Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemVar (child := cw m a) (out := ByteArray.empty)
            hb hs hk)
          accepted.2
      have hnp := nP_size (m := m) (a := a) (E := E) (v := v) hk
      refine ⟨f, evs1, sg, cf, cr, cb, g, st, by rw [nB_succ, hw], hroom, cur', ?_, fun hwr => ?_⟩
      · refine saved_after A he (saved_after_child saved2 at3.mem) ?_
        intro p hn hs
        exact unch p (fun hp => hn (Or.inl hp))
          (fun hp => hn (Or.inr ⟨hp.1, by unfold Ssz.Layout.Within at hp ⊢; omega⟩)) hs
      apply outH_append _ (bytes' hwr)
      apply outH_call he A hroom hwr unch
      have O1 : OutH (fun p => u1.mem.read8 p) (out m a) (nB m a E c v k) (fun i => 4 * k ≤ i ∧ i < 4 * c) := by
        rw [m1u]; exact inv.out hwr
      have O2 : OutH (fun p => u2.mem.read8 p) (out m a) (nP m a E c v k) (fun i => 4 * (k + 1) ≤ i ∧ i < 4 * c) := by
        rw [nP_eq]
        refine outH_patch O1 (by omega) (fun j hj => ?_) (fun i hi hn => ?_) (fun i h1 h2 => by omega)
        · show u2.mem.read8 _ = _
          rw [m2, if_neg (hwrc hwr), show BitVec.ofNat 64 (out m a + 4 * k + j) =
            BitVec.ofNat 64 (out m a + 4 * k) + BitVec.ofNat 64 j from (ofNat_add _ _).symm]
          exact w32_byte _ _ _ j hj
        · show u2.mem.read8 _ = u1.mem.read8 _
          rw [m2, if_neg (hwrc hwr)]
          apply w32_out
          rw [within_nat_iff (by omega)]
          unfold Ssz.Layout.Within
          rw [toNat_ofNat_lt (by omega)]
          omega
      apply outH_congr O2
      intro i hi _
      exact ser_same he A at3.mem (out_i he A hwr (i := i) (by omega)).2.2.2.1)
  obtain ⟨cb, gQ, stQ, hn1, hroomQ, curQ, savedQ, outQ⟩ := Q
  have hnp := nP_size (m := m) (a := a) (E := E) (v := v) hk
  have gC : GoodE e m a (serTr e.base 4504 (T0 e).sp ++ (mkEvent e.sha (.bl bl904) u3 :: evs1) ++
      [pev e.base 4540 (T0 e).sp, aev e.base 4544 (T0 e).sp false (BitVec.ofNat 64 (walkFrom m k v) + 0#64),
        pev e.base 4548 (T0 e).sp, pev e.base 4552 (T0 e).sp, pev e.base 4556 (T0 e).sp]) := by
    refine ((good_of_own (serTr_ok he A 4504)).append gQ).append ?_
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_rd l fS, ok_pev l, ok_pev l, ok_pev l⟩
  have kp : ∀ j : BitVec 5, KeptR j → j ≠ 24#5 → j ≠ 27#5 → j ≠ 11#5 → j ≠ 12#5 →
      t'.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 h3 h4 h5 => by
    rw [vs.kept j h1 h2 h3, r2' j h4 h5 (by intro h; subst h; simp [KeptR] at h1)]
  refine ⟨t', _, ⟨h2.ext sg ct' gC (fun j hj => by
      rw [vs.kept j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)]),
    vs.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [tm]; exact savedQ⟩⟩
  · rw [vs.x24, r2' _ (by decide) (by decide) (by decide), inv.x24, ← ofNat_add]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x25]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x26]
  · rw [vs.x27, vS, ofNat_add, hw1]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x28]
  · rw [tm, hn1, ByteArray.size_append, ← Nat.add_assoc]; exact curQ
  · intro hwr; rw [tm, hn1]; exact outQ hwr
  · have hL := lv_pos he
    have e1 : (encMeasure m a - 1) * cb.size + cb.size = encMeasure m a * cb.size := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
    have e2 : encMeasure m a * (nP m a E c v k ++ cb).size =
        encMeasure m a * (nB m a E c v k).size + encMeasure m a * cb.size := by
      rw [ByteArray.size_append, hnp, Nat.mul_add]
    have hl0 := inv.len
    have hoff : (offTr e.base (T0 e).sp (Xc a) (Kc a) (u1.readReg64 (.gpr 28#5)) (u1.readReg64 (.gpr 24#5))
        (wrc m a)).length ≤ 7 := by unfold offTr; split <;> simp
    rw [hn1]
    simp only [serTr, List.length_append, List.length_cons, List.length_nil]
    have m1 : 256 * encMeasure m a * (nP m a E c v k ++ cb).size =
        256 * (encMeasure m a * (nP m a E c v k ++ cb).size) := Nat.mul_assoc _ _ _
    have m2' : 256 * encMeasure m a * (nB m a E c v k).size = 256 * (encMeasure m a * (nB m a E c v k).size) :=
      Nat.mul_assoc _ _ _
    have m3 : 2 * (encMeasure m a - 1) * cb.size = 2 * ((encMeasure m a - 1) * cb.size) := Nat.mul_assoc _ _ _
    omega

theorem var_step (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {E c v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (inv : VInv e m a E c v k u evs) (hk : k < c) :
    ∃ u' evs', VInv e m a E c v (k + 1) u' evs' := by
  apply var_step_accepted he.entry A ih hb hs hc64 inv hk
  refine ⟨acc_nest he hb hs hk, ?_⟩
  exact child_accept he.entry
    (Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemVar (child := cw m a) (out := ByteArray.empty) hb hs hk)
    (Or.inr he.ok)


end

end Ssz.ARM64.ssz_encode_value
