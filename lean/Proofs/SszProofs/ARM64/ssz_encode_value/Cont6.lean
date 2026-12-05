import SszProofs.ARM64.ssz_encode_value.Cont5

/-!
One field of pass 2 (`p2_step`): a fixed field is skipped; a variable field gets its
offset patched (write mode) and is encoded by a child call.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes formPlace)
open Ssz.Reference (nodeRec fieldRecs fieldVariable patchOffset)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody varBefore varPre varStep fieldSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem p2_step_accepted (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2 e m a v k u evs) (hk : k < (fsl m a).length) (accepted : FieldAccepted m a v k hk) :
    ∃ u' evs', P2 e m a v (k + 1) u' evs' := by
  have l := low0' he A
  have ho := out_fits he
  have hcf := cur_fits he
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hn64 := (nd_lt he).2.2.1
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨fv0, fv8, fv16, fv24⟩ := fval hk
  have hfix := fixed_le he hb
  have hvb := vB_ge (m := m) (a := a) (v := v) (k := k)
  obtain ⟨okG, vG, fG⟩ := frec he A hj 24 (by omega)
  obtain ⟨u1, s1, c1, t1⟩ := p2_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have hR1 : recAt u1 = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) :=
    recAt_eq (by rw [t1.regs]; exact inv.x25) (by rw [t1.regs]; exact inv.x28)
  obtain ⟨u2, s2, c2, m2, pc2, x24, _, r2⟩ := flag_test (o := 4204) (d := 4312) (ret := ret e) c1 t1.pc (by decide)
    (by decide) (by decide) i4204 i4208 i4212 (by decide) rfl rfl (by rw [hR1]; exact okG)
  rw [hR1, vG, fv24, fvar_lsb hk] at pc2
  rw [hR1] at s2 x24
  have mu2 : u2.mem = u.mem := by rw [m2, t1.mem]
  have ru2 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b => by
    rw [r2 j a b, t1.regs]
  have g12 : GoodE e m a ([pev e.base 4196 (T0 e).sp, pev e.base 4200 (T0 e).sp] ++
      [pev e.base 4204 (T0 e).sp, aev e.base (4204 + 4) (T0 e).sp false
        (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 0x18#64), pev e.base (4204 + 8) (T0 e).sp]) := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ok_pev l
      | exact ok_rd l fG
  have h2 := inv.at_.ext (s1.trans s2) c2 g12 (fun j hj => ru2 j
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (vB m a v k).size) := by
    rw [mu2]; exact inv.cur
  have hL := lv_pos he
  obtain ⟨fk, hfk⟩ : ∃ fk, (fsl m a)[k]'hk = fk := ⟨_, rfl⟩
  have hfe : fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (nodeIndex m a)) = fsl m a := rfl
  simp only [hfk] at pc2
  by_cases hv : fieldVariable fk = true
  · rw [if_pos hv] at pc2
    have acc := accepted (by rw [hfk]; exact hv)
    rw [hfk] at acc
    obtain ⟨fitsOffset, acceptsChild⟩ := acc
    have hpre := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.fieldVar
      (child := cw m a) (out := ByteArray.empty) hb hk (by simp only [hfe, hfk]; exact hv)
    have hoff4 := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry he hb hk (by simp only [hfe, hfk]; exact hv)
    obtain ⟨fits0, sp⟩ := (Ssz.Proofs.Reference.CallSite.EncodeChild.fields_in he.1.1 (slotValid he)
      hb hk).2 (by simp only [hfe, hfk]; exact hv)
    have hfp : (fP m a v (fsl m a).length).size =
        (Ssz.Reference.encFixedPass (cw m a) v (fsl m a) ByteArray.empty).size := by
      unfold fP Ssz.Proofs.Reference.CallSite.EncodeChild.fixedPre; rw [List.take_length]; rfl
    have hoff4' : fk.sszOffset + 4 ≤ (fP m a v (fsl m a).length).size := by
      rw [hfp, ← hfk]; exact hoff4
    have fits' : v + fk.memOffset < 2 ^ 64 := by
      rw [← hfk]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16)) fits0
    have fv0' : u64At m ((D m a).fieldAddr ((nd m a).element + k) + 0) = fk.node := by rw [← hfk]; exact fv0
    have fv8' : u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) = fk.memOffset := by rw [← hfk]; exact fv8
    have fv16' : u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) = fk.sszOffset := by
      rw [← hfk]; exact fv16
    clear hoff4
    simp only [hfe, hfk] at hpre
    have v64 : v < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits'
    clear fits0 sp
    obtain ⟨okO, vO, fO⟩ := frec he A hj 16 (by omega)
    have T5 : u2.readReg64 (.gpr 27#5) + ((T0 e).mem.read64
        (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 16#64) <<< 0) =
        BitVec.ofNat 64 (out m a + fk.sszOffset) := by
      rw [ru2 _ (by decide) (by decide), inv.x27, vO, fv16', BitVec.shiftLeft_zero, ofNat_add]
    have hwrc : writes m a = true → wrc m a ≠ 0#64 := fun h => (wr_ne he).mpr h
    have dsub : BitVec.ofNat 64 (out m a + (vB m a v k).size) - u2.readReg64 (.gpr 27#5) =
        BitVec.ofNat 64 (vB m a v k).size := by
      rw [ru2 _ (by decide) (by decide), inv.x27, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    obtain ⟨u3, s3, c3, pc3, m3, r3⟩ := p2_off (ret := ret e) (wr := wrc m a)
      (C := BitVec.ofNat 64 (out m a + (vB m a v k).size)) c2 pc2 rfl rfl rfl
      (by rw [ru2 _ (by decide) (by decide), inv.at_.x21]) (by rw [ru2 _ (by decide) (by decide), inv.at_.x19])
      x24 (curS he A) (wr_T0 he A) (rd_cur cur2)
      (by rw [dsub]; exact shr32_ofNat fitsOffset) okO
      (by
        rw [T5]
        intro hwr
        have hw := (wr_ne he).mp hwr
        refine ⟨fun i hi => ?_, fun p hp => Or.inl (within_out he hw (by omega) hp)⟩
        rw [ofNat_add]
        have := (out_i he A hw (i := fk.sszOffset + i) (by omega)).2.2.2.2
        rwa [← Nat.add_assoc] at this)
    rw [T5] at m3
    rw [dsub] at m3
    have ru3 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b c d f => by rw [r3 j c d f, ru2 j a b]
    have cur3 : HoldsU64 (fun p => u3.mem.read8 p) a.cursor (out m a + (vB m a v k).size) := by
      apply u64_congr cur2
      intro i hi
      show u3.mem.read8 _ = u2.mem.read8 _
      rw [m3]
      split
      · rfl
      · rename_i hz
        have hw : writes m a = true := (wr_ne he).mp hz
        apply w32_out
        rw [within_nat_iff (by omega)]
        intro hin
        have := (out_i he A hw (i := fk.sszOffset +
          ((BitVec.ofNat 64 (a.cursor + i)).toNat - (out m a + fk.sszOffset)))
          (by unfold Ssz.Layout.Within at hin; omega)).2.2.1
        apply this
        unfold Ssz.Layout.Within at hin ⊢
        rw [toNat_ofNat_lt (by omega)] at hin ⊢
        rw [toNat_ofNat_lt (by omega)]
        omega
    obtain ⟨okM, vM, fM⟩ := frec he A hj 8 (by omega)
    obtain ⟨okN, vN, fN⟩ := frec he A hj 0 (by omega)
    obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
    have hfP : fieldP (T0 e) (BitVec.ofNat 64 v) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) =
        BitVec.ofNat 64 (v + fk.memOffset) := by
      unfold fieldP; rw [show (0x08#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, vM, fv8', ofNat_add]
    have hfN : fieldN (T0 e) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) =
        BitVec.ofNat 64 ((D m a).nodeAddr fk.node) := by
      unfold fieldN
      rw [show (0x00#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, vN, fv0',
        show (0x48#64 : BitVec 64) = 72#64 from rfl, ← naddr]
      rw [show Xc a + BitVec.ofNat 64 0 = Xc a + 0#64 from rfl, vD]
    have hnp : (vP m a v k).size = (vB m a v k).size := by
      rw [vP_eq hk]; simp only [hfk]; exact patch_size' _ _ _ (by omega)
    have saved3 : SavedOut e m a u3.mem := by
      rw [m3]
      split
      · rw [mu2]; exact inv.saved
      · rename_i hz
        refine saved_after (mem := u2.mem) A he (by rw [mu2]; exact inv.saved) ?_
        intro p hw _
        apply w32_out
        exact fun hp => hw (within_out he ((wr_ne he).mp hz) (by omega) hp)
    obtain ⟨u4, f0, evs1, f, sg, cf, Q, atk, fm, fpc, kp⟩ := field_child (ret := ret e) fieldCode596 c3 pc3 (slotW0 he A)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [r3 _ (by decide) (by decide) (by decide), x24])
      (by rw [ru3 _ (by decide) (by decide) (by decide) (by decide) (by decide), inv.at_.x19])
      (by rw [ru3 _ (by decide) (by decide) (by decide) (by decide) (by decide), inv.x22]) okM okN okD
      (Q := fun u4 f evs1 => ∃ cb : ByteArray, GoodE e m a (mkEvent e.sha (.bl bl672) u4 :: evs1) ∧
        evs1.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧
        vB m a v (k + 1) = vP m a v k ++ cb ∧
        (vP m a v k).size + cb.size ≤ encodedLength m a ∧
        HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (vP m a v k).size + cb.size) ∧
        SavedOut e m a f.mem ∧
        (writes m a = true → OutH (fun p => f.mem.read8 p) (out m a) (vP m a v k ++ cb) (H2 (fsl m a) (k + 1))))
      (fun u4 c4 at4 => by
        have pc4 : u4.pc = e.base + BitVec.ofNat 64 4304 := at4.pc
        have hsl := slot_ser he A at4.mem
        rw [hfP] at hsl
        obtain ⟨f, evs1, cb, sg, cf, cr, g, st, _, hw, hroom, cur', bytes', unch⟩ :=
          call_at (o := 4304) (j := fk.node) (t := fieldSlot v fk) (pre := vP m a v k)
            he A ih c4 pc4 (by decide) i4304 (by rw [pc4]; exact tgt_bl _ 4304 _ (by decide))
            (by rw [at4.x0, ru3 _ (by decide) (by decide) (by decide) (by decide) (by decide), inv.at_.x19])
            (by rw [at4.x1, hfN]) at4.x2
            (by rw [at4.x3, ru3 _ (by decide) (by decide) (by decide) (by decide) (by decide), inv.at_.x21])
            (by rw [hsl, toNat_ofNat_lt fits', toNat_ofNat_lt v64]; rfl)
            (by rw [hnp]; exact cur_ser he A at4.mem cur3) hpre
            acceptsChild
        refine ⟨f, evs1, sg, cf, cr, cb, g, st, ?_, hroom, cur', ?_, fun hwr => ?_⟩
        · have hP := vP_eq (m := m) (a := a) (v := v) hk
          simp only [hfk] at hP
          rw [vB_succ hk]; simp only [hfk]; unfold varStep; rw [if_pos hv]
          simp only [Nat.zero_add, Nat.sub_zero]
          rw [← hP]; exact hw
        · refine saved_after A he (saved_after_child saved3 at4.mem) ?_
          intro p hn hs
          exact unch p (fun hp => hn (Or.inl hp))
            (fun hp => hn (Or.inr ⟨hp.1, by unfold Ssz.Layout.Within at hp ⊢; omega⟩)) hs
        apply outH_append _ (bytes' hwr)
        apply outH_call he A hroom hwr unch
        have O1 : OutH (fun p => u2.mem.read8 p) (out m a) (vB m a v k) (H2 (fsl m a) k) := by
          rw [mu2]; exact inv.out hwr
        have O2 : OutH (fun p => u3.mem.read8 p) (out m a) (vP m a v k) (H2 (fsl m a) (k + 1)) := by
          rw [vP_eq hk]; simp only [hfk]
          refine outH_patch O1 (by omega) (fun j hj => ?_) (fun i hi hn => ?_) (fun i q1 q2 hh => ?_)
          · show u3.mem.read8 _ = _
            rw [m3, if_neg (hwrc hwr), show BitVec.ofNat 64 (out m a + fk.sszOffset + j) =
              BitVec.ofNat 64 (out m a + fk.sszOffset) + BitVec.ofNat 64 j from (ofNat_add _ _).symm]
            exact w32_byte _ _ _ j hj
          · show u3.mem.read8 _ = u2.mem.read8 _
            rw [m3, if_neg (hwrc hwr)]
            apply w32_out
            rw [within_nat_iff (by omega)]
            unfold Ssz.Layout.Within
            rw [toNat_ofNat_lt (by omega)]
            omega
          · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hh
            by_cases hjk : j = k
            · subst hjk; simp only [hfk] at hj4; exact q2 hj4
            · exact q1 ⟨j, by omega, hj2, hj3, hj4⟩
        apply outH_congr O2
        intro i hi _
        exact ser_same he A at4.mem (out_i he A hwr (i := i) (by omega)).2.2.2.1)
    obtain ⟨cb, gQ, stQ, hst, hroomQ, curQ, savedQ, outQ⟩ := Q
    obtain ⟨u5, s5, c5, pc5, m5, x28, r5⟩ := next656 (ret := ret e) cf fpc rfl
    have gF : GoodE e m a (off2Tr e.base (T0 e).sp (Xc a) (Kc a) (u2.readReg64 (.gpr 27#5))
        (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (wrc m a)
        ((T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 16#64)) ++
        (nodeTr e.base 4248 (T0 e).sp (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) ++
        serTr e.base (4248 + 24) (T0 e).sp ++ (mkEvent e.sha (.bl bl672) u4 :: evs1) ++
        [pev e.base (4248 + 60) (T0 e).sp]) ++
        [pev e.base 4312 (T0 e).sp, pev e.base 4316 (T0 e).sp]) := by
      refine (Good.append ?_ ((((Good.append ?_ (good_of_own (serTr_ok he A _))).append gQ).append ?_))).append ?_
      · apply good_of_own
        intro ev hev
        unfold off2Tr at hev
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
            rcases hev with rfl | rfl
            · exact ok_rd l fO
            · refine ok_bev l fun i hi => ⟨fun _ => ?_, fun c => absurd c (by decide)⟩
              rw [T5, ofNat_add]
              have := (out_i he A hw (i := fk.sszOffset + i) (by omega)).2.1
              rwa [← Nat.add_assoc] at this
      · apply good_of_own
        intro ev hev
        simp only [nodeTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact ok_pev l
          | exact ok_rd l fM
          | exact ok_rd l fN
          | exact ok_rd l fD
      · apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ok_pev l
      · apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_pev l, ok_pev l⟩
    have ru5 : ∀ j : BitVec 5, KeptR j → j ≠ 24#5 → j ≠ 28#5 → u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j h1 h2 h3 => by
        rw [r5 j h3, kp j h1, ru3 j (not_kept h1 _ (by decide)) h2 (not_kept h1 _ (by decide))
          (not_kept h1 _ (by decide)) (not_kept h1 _ (by decide))]
    refine ⟨u5, _, ⟨h2.ext ((s3.trans sg).trans s5) c5 gF (fun j hj => by
        rw [r5 j (by rcases hj with rfl | rfl | rfl <;> decide),
          kp j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide)),
          r3 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide)]),
      pc5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [m5, fm]; exact savedQ⟩⟩
    · rw [ru5 _ (keptR_of (by decide)) (by decide) (by decide), inv.x22]
    · rw [ru5 _ (keptR_of (by decide)) (by decide) (by decide), inv.x25]
    · rw [ru5 _ (keptR_of (by decide)) (by decide) (by decide), inv.x26]
    · rw [ru5 _ (keptR_of (by decide)) (by decide) (by decide), inv.x27]
    · rw [x28, kp _ (keptR_of (by decide)), r3 _ (by decide) (by decide) (by decide), ru2 _ (by decide) (by decide),
        inv.x28, ← ofNat_add]
    · rw [m5, fm, hst, ByteArray.size_append, ← Nat.add_assoc]; exact curQ
    · intro hw; rw [m5, fm, hst]; exact outQ hw
    · have e1 : (encMeasure m a - 1) * cb.size + cb.size = encMeasure m a * cb.size := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
      have e2 : encMeasure m a * (vP m a v k ++ cb).size =
          encMeasure m a * (vB m a v k).size + encMeasure m a * cb.size := by
        rw [ByteArray.size_append, hnp, Nat.mul_add]
      have hl0 := inv.len
      have hoff : (off2Tr e.base (T0 e).sp (Xc a) (Kc a) (u2.readReg64 (.gpr 27#5))
          (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (wrc m a)
          ((T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 16#64))).length ≤ 8 := by
        unfold off2Tr; split <;> simp
      rw [Rs_succ hk, hst]
      simp only [hfk, rr, hv, if_true]
      simp only [nodeTr, serTr, List.length_append, List.length_cons, List.length_nil]
      have q1 : 256 * encMeasure m a * (vP m a v k ++ cb).size =
          256 * (encMeasure m a * (vP m a v k ++ cb).size) := Nat.mul_assoc _ _ _
      have q2 : 256 * encMeasure m a * (vB m a v k).size = 256 * (encMeasure m a * (vB m a v k).size) :=
        Nat.mul_assoc _ _ _
      have q3 : 2 * (encMeasure m a - 1) * cb.size = 2 * ((encMeasure m a - 1) * cb.size) := Nat.mul_assoc _ _ _
      omega
  · have hv' : fieldVariable fk = false := by simpa using hv
    rw [if_neg hv] at pc2
    obtain ⟨u4, s4, c4, pc4, m4, x28, r4⟩ := next656 (ret := ret e) c2 pc2 rfl
    have hst : vB m a v (k + 1) = vB m a v k := by
      rw [vB_succ hk]; simp only [hfk]; unfold varStep; rw [if_neg hv]
    have g4 : GoodE e m a [pev e.base 4312 (T0 e).sp, pev e.base 4316 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_pev l⟩
    have ru4 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → j ≠ 28#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j a b c => by rw [r4 j c, ru2 j a b]
    refine ⟨u4, _, ⟨h2.ext s4 c4 g4 (fun j hj => r4 j (by rcases hj with rfl | rfl | rfl <;> decide)),
      pc4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [m4, mu2]; exact inv.saved⟩⟩
    · rw [ru4 _ (by decide) (by decide) (by decide), inv.x22]
    · rw [ru4 _ (by decide) (by decide) (by decide), inv.x25]
    · rw [ru4 _ (by decide) (by decide) (by decide), inv.x26]
    · rw [ru4 _ (by decide) (by decide) (by decide), inv.x27]
    · rw [x28, ru2 _ (by decide) (by decide), inv.x28, ← ofNat_add]
    · rw [m4, hst]; exact cur2
    · intro hw; rw [m4, hst, mu2]
      refine outH_mono (inv.out hw) (fun i hn hh => hn ?_)
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hh
      by_cases hjk : j = k
      · subst hjk; simp only [hfk] at hj3; rw [hv'] at hj3; exact absurd hj3 (by decide)
      · exact ⟨j, by omega, hj2, hj3, hj4⟩
    · have hl0 := inv.len
      rw [Rs_succ hk, hst]
      simp only [hfk, rr, hv', Bool.false_eq_true, if_false]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem p2_step (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2 e m a v k u evs) (hk : k < (fsl m a).length) :
    ∃ u' evs', P2 e m a v (k + 1) u' evs' := by
  apply p2_step_accepted he.entry A ih hb inv hk
  intro hv
  refine ⟨acc_var he hb hk hv, ?_⟩
  exact child_accept he.entry (EncCall.fieldVar (child := cw m a) (out := ByteArray.empty) hb hk hv) (Or.inr he.ok)


end

end Ssz.ARM64.ssz_encode_value
