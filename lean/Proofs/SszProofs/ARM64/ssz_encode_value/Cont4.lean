import SszProofs.ARM64.ssz_encode_value.Cont3

/-!
One field of pass 1 (`p1_step`): a variable field leaves a hole of 4 bytes, a fixed
field is encoded by a child call.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes formPlace)
open Ssz.Reference (nodeRec fieldRecs fieldVariable holeBytes patchOffset encFixedPass)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep fieldSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A byte of the encoding at a later state, when only the cursor and the child slot changed. -/
theorem outH_cur (he : entry m a) (A : Adm e m a) {u w : State} {pre : ByteArray} {H : Nat → Prop}
    (hw : writes m a = true) (hle : pre.size ≤ encodedLength m a)
    (hs : ∀ p, ¬Ssz.Layout.Within a.cursor 16 p → ¬Contract.stack e p → w.mem.read8 p = u.mem.read8 p)
    (h : OutH (fun p => u.mem.read8 p) (out m a) pre H) : OutH (fun p => w.mem.read8 p) (out m a) pre H := by
  apply outH_congr h
  intro i hi _
  obtain ⟨_, _, w2, ns, _⟩ := out_i he A hw (i := i) (by omega)
  exact hs _ w2 ns

theorem not_k2 (he : entry m a) {p : Address} (hp : ¬Ssz.Layout.Within a.cursor 16 p) :
    ¬Within (Kc a + 0#64) 8 p := fun hin => by
  have hf := cur_fits he
  rw [k0, within_nat_iff (by omega)] at hin; exact hp (by unfold Ssz.Layout.Within at hin ⊢; omega)

theorem p1_step (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P1 e m a v k u evs) (hk : k < (fsl m a).length) :
    ∃ u' evs', P1 e m a v (k + 1) u' evs' := by
  have l := low0' he A
  have ho := out_fits he
  have hcf := cur_fits he
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hn64 := (nd_lt he).2.2.1
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨fv0, fv8, fv16, fv24⟩ := fval hk
  have hfix := fixed_le he hb
  have hle1 := fP_le (m := m) (a := a) (v := v) (k := k + 1) (by omega)
  have hle0 := fP_le (m := m) (a := a) (v := v) (k := k) (by omega)
  obtain ⟨okG, vG, fG⟩ := frec he A hj 24 (by omega)
  -- 444, 448
  obtain ⟨u1, s1, c1, t1⟩ := p1_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have hR1 : recAt u1 = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) :=
    recAt_eq (by rw [t1.regs]; exact inv.x25) (by rw [t1.regs]; exact inv.x28)
  obtain ⟨u2, s2, c2, m2, pc2, x24, _, r2⟩ := flag_test (o := 5340) (d := 5368) (ret := ret e) c1 t1.pc (by decide)
    (by decide) (by decide) i5340 i5344 i5348 (by decide) rfl rfl (by rw [hR1]; exact okG)
  rw [hR1, vG, fv24, fvar_lsb hk] at pc2
  rw [hR1] at s2 x24
  have mu2 : u2.mem = u.mem := by rw [m2, t1.mem]
  have ru2 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b => by
    rw [r2 j a b, t1.regs]
  have g12 : GoodE e m a ([pev e.base 5332 (T0 e).sp, pev e.base 5336 (T0 e).sp] ++
      [pev e.base 5340 (T0 e).sp, aev e.base (5340 + 4) (T0 e).sp false
        (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 0x18#64), pev e.base (5340 + 8) (T0 e).sp]) := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ok_pev l
      | exact ok_rd l fG
  have h2 := inv.at_.ext (s1.trans s2) c2 g12 (fun j hj => ru2 j
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (fP m a v k).size) := by
    rw [mu2]; exact inv.cur
  have hL := lv_pos he
  obtain ⟨fk, hfk⟩ : ∃ fk, (fsl m a)[k]'hk = fk := ⟨_, rfl⟩
  have hfe : fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (nodeIndex m a)) = fsl m a := rfl
  simp only [hfk] at pc2
  by_cases hv : fieldVariable fk = true
  · rw [if_pos hv] at pc2
    obtain ⟨u3, s3, c3, pc3, m3, r3⟩ := p1_hole (ret := ret e) c2 pc2 rfl
      (by rw [ru2 _ (by decide) (by decide), inv.at_.x21]) (curS he A) (rd_cur cur2)
    obtain ⟨u4, s4, c4, pc4, m4, x28, r4⟩ := next540 (ret := ret e) c3 pc3 rfl
    have hoff := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_offset_entry he hb hk
    simp only [hfe, hfk] at hoff
    have hoff' : (fP m a v k).size = fk.sszOffset := hoff
    have hstep : fP m a v (k + 1) = fP m a v k ++ holeBytes 4 := by
      rw [fP_succ hk]; simp only [hfk]; unfold fixedStep; rw [if_pos hv]
    have hsz : (fP m a v (k + 1)).size = (fP m a v k).size + 4 := by
      rw [hstep, ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
    have g34 : GoodE e m a ([aev e.base 5352 (T0 e).sp false (Kc a + 0#64), pev e.base 5356 (T0 e).sp,
        aev e.base 5360 (T0 e).sp true (Kc a + 0#64), pev e.base 5364 (T0 e).sp] ++
        [pev e.base 5432 (T0 e).sp, pev e.base 5436 (T0 e).sp]) := by
      apply good_of_own
      intro ev hev
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ok_pev l
        | exact ok_rd l fun p h => Or.inr (cur_w he p h)
        | exact ok_wr l (cur_w he)
    have ru4 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → j ≠ 11#5 → j ≠ 28#5 →
        u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b c d => by rw [r4 j d, r3 j c, ru2 j a b]
    have hm4 : ∀ p, ¬Ssz.Layout.Within a.cursor 16 p → u4.mem.read8 p = u.mem.read8 p := fun p hp => by
      rw [m4, m3, read8_write64_out _ _ _ _ (not_k2 he hp), mu2]
    refine ⟨u4, _, ⟨h2.ext (s3.trans s4) c4 g34 (fun j hj => by
        rw [r4 j (by rcases hj with rfl | rfl | rfl <;> decide), r3 j (by rcases hj with rfl | rfl | rfl <;> decide)]),
      pc4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩⟩
    · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x22]
    · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x25]
    · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x26]
    · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x27]
    · rw [x28, r3 _ (by decide), ru2 _ (by decide) (by decide), inv.x28, ← ofNat_add]
    · rw [hsz]
      apply holdsU64_of (by omega)
      rw [m4, m3, read64_write64_same, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat_add,
        Nat.add_assoc]
    · intro hw
      rw [hstep]
      refine outH_ext (H := H1 (fsl m a) k) ?_ (fun i h1 h2 => ⟨k, by omega, hk, by simp only [hfk]; exact hv, ?_, ?_⟩)
        (fun i hn hh => hn (by obtain ⟨j, hj1, hj2⟩ := hh; exact ⟨j, by omega, hj2⟩))
      · exact outH_cur he A hw (by omega) (fun p hp _ => hm4 p hp) (inv.out hw)
      · simp only [hfk]; omega
      · rw [ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size] at h2
        simp only [hfk]; omega
    · have hl0 := inv.len
      rw [Rs_succ hk, hsz]
      simp only [hfk, rr, hv, if_true]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have q : 256 * encMeasure m a * ((fP m a v k).size + 4) =
          256 * encMeasure m a * (fP m a v k).size + 1024 * encMeasure m a := by
        rw [Nat.mul_add]; omega
      omega
    · rw [m4, m3, mu2]
      exact saved_after_cursor A he inv.saved _
  · have hv' : fieldVariable fk = false := by simpa using hv
    rw [if_neg hv] at pc2
    have hpre := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.fieldFixed
      (child := cw m a) (out := ByteArray.empty) hb hk (by simp only [hfe, hfk]; exact hv')
    obtain ⟨fits, sp⟩ := (Ssz.Proofs.Reference.CallSite.EncodeChild.fields_in he.1.1 (slotValid he)
      hb hk).1 (by simp only [hfe, hfk]; exact hv')
    obtain ⟨cn, hcn, hvar⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.field_node (allValid he) (node_of he).1 hb hk
    simp only [hfe, hfk] at fits hpre hcn hvar fv0 fv8
    have hs0 : cn.sszSize ≠ 0 := by
      intro hz
      rw [hv', hz] at hvar
      simp at hvar
    have hchild : (nodeRec (D m a) fk.node).sszSize ≠ 0 := by
      rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hcn]
      exact hs0
    have fits' : v + fk.memOffset < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
    have v64 : v < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits'
    clear fits sp
    obtain ⟨okM, vM, fM⟩ := frec he A hj 8 (by omega)
    obtain ⟨okN, vN, fN⟩ := frec he A hj 0 (by omega)
    obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
    have hfP : fieldP (T0 e) (BitVec.ofNat 64 v) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) =
        BitVec.ofNat 64 (v + fk.memOffset) := by
      unfold fieldP; rw [show (0x08#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, vM, fv8, ofNat_add]
    have hfN : fieldN (T0 e) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) =
        BitVec.ofNat 64 ((D m a).nodeAddr fk.node) := by
      unfold fieldN
      rw [show (0x00#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, vN, fv0,
        show (0x48#64 : BitVec 64) = 72#64 from rfl, ← naddr]
      rw [show Xc a + BitVec.ofNat 64 0 = Xc a + 0#64 from rfl, vD]
    obtain ⟨u3, f0, evs1, f, sg, cf, Q, atk, fm, fpc, kp⟩ := field_child (ret := ret e) fieldCode480 c2 pc2 (slotW0 he A)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl x24 (by rw [ru2 _ (by decide) (by decide), inv.at_.x19])
      (by rw [ru2 _ (by decide) (by decide), inv.x22]) okM okN okD
      (Q := fun u3 f evs1 => ∃ cb : ByteArray, GoodE e m a (mkEvent e.sha (.bl bl544) u3 :: evs1) ∧
        evs1.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧ 1 ≤ cb.size ∧
        fP m a v (k + 1) = fP m a v k ++ cb ∧
        (fP m a v k).size + cb.size ≤ encodedLength m a ∧
        HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (fP m a v k).size + cb.size) ∧
        SavedOut e m a f.mem ∧
        (writes m a = true → OutH (fun p => f.mem.read8 p) (out m a) (fP m a v k ++ cb) (H1 (fsl m a) (k + 1))))
      (fun u3 c3 at3 => by
        have pc3 : u3.pc = e.base + BitVec.ofNat 64 5424 := at3.pc
        have hsl := slot_ser he A at3.mem
        rw [hfP] at hsl
        obtain ⟨f, evs1, cb, sg, cf, cr, g, st, hcb, hw, hroom, cur', bytes', unch⟩ :=
          call_at (o := 5424) (j := fk.node) (t := fieldSlot v fk) (pre := fP m a v k)
            he A ih c3 pc3 (by decide) i5424 (by rw [pc3]; exact tgt_bl _ 5424 _ (by decide))
            (by rw [at3.x0, ru2 _ (by decide) (by decide), inv.at_.x19]) (by rw [at3.x1, hfN]) at3.x2
            (by rw [at3.x3, ru2 _ (by decide) (by decide), inv.at_.x21])
            (by rw [hsl, toNat_ofNat_lt fits', toNat_ofNat_lt v64]; rfl) (cur_ser he A at3.mem cur2) hpre
            (child_accept he hpre (Or.inl hchild))
        have hcs : 1 ≤ cb.size := by
          have := fixed_cb_size he rfl hpre hcb hcn hs0
          omega
        refine ⟨f, evs1, sg, cf, cr, cb, g, st, hcs, by
            rw [fP_succ hk]; simp only [hfk]; unfold fixedStep; rw [if_neg (by simp [hv'])]; exact hw,
          hroom, cur', ?_, fun hwr => ?_⟩
        · refine saved_after A he (saved_after_child (by rw [mu2]; exact inv.saved) at3.mem) ?_
          intro p hn hs
          exact unch p (fun hp => hn (Or.inl hp))
            (fun hp => hn (Or.inr ⟨hp.1, by unfold Ssz.Layout.Within at hp ⊢; omega⟩)) hs
        apply outH_append _ (bytes' hwr)
        apply outH_call he A hroom hwr unch
        have O2 : OutH (fun p => u2.mem.read8 p) (out m a) (fP m a v k) (H1 (fsl m a) (k + 1)) := by
          rw [mu2]; exact outH_mono (inv.out hwr) (fun i hn hh => hn (by obtain ⟨j, h1, h2⟩ := hh; exact ⟨j, by omega, h2⟩))
        apply outH_congr O2
        intro i hi _
        exact ser_same he A at3.mem (out_i he A hwr (i := i) (by omega)).2.2.2.1)
    obtain ⟨cb, gQ, stQ, cb1, hst, hroomQ, curQ, savedQ, outQ⟩ := Q
    obtain ⟨u4, s4, c4, pc4, m4, x28, r4⟩ := next540 (ret := ret e) cf fpc rfl
    have gF : GoodE e m a (nodeTr e.base 5368 (T0 e).sp (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)))
        (Xc a) ++ serTr e.base (5368 + 24) (T0 e).sp ++ (mkEvent e.sha (.bl bl544) u3 :: evs1) ++
        [pev e.base (5368 + 60) (T0 e).sp] ++ [pev e.base 5432 (T0 e).sp, pev e.base 5436 (T0 e).sp]) := by
      refine (((Good.append ?_ (good_of_own (serTr_ok he A _))).append gQ).append ?_).append ?_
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
    have ru4 : ∀ j : BitVec 5, KeptR j → j ≠ 24#5 → j ≠ 28#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j h1 h2 h3 => by rw [r4 j h3, kp j h1, ru2 j (not_kept h1 _ (by decide)) h2]
    refine ⟨u4, _, ⟨h2.ext (sg.trans s4) c4 gF (fun j hj => by
        rw [r4 j (by rcases hj with rfl | rfl | rfl <;> decide),
          kp j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))]),
      pc4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩⟩
    · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x22]
    · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x25]
    · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x26]
    · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x27]
    · rw [x28, kp _ (keptR_of (by decide)), ru2 _ (by decide) (by decide), inv.x28, ← ofNat_add]
    · rw [m4, fm, hst, ByteArray.size_append, ← Nat.add_assoc]; exact curQ
    · intro hw; rw [m4, fm, hst]; exact outQ hw
    · have e1 : (encMeasure m a - 1) * cb.size + cb.size = encMeasure m a * cb.size := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
      have e2 : encMeasure m a * (fP m a v k ++ cb).size =
          encMeasure m a * (fP m a v k).size + encMeasure m a * cb.size := by
        rw [ByteArray.size_append, Nat.mul_add]
      have hl0 := inv.len
      rw [Rs_succ hk, hst]
      simp only [hfk, rr, hv', Bool.false_eq_true, if_false]
      simp only [nodeTr, serTr, List.length_append, List.length_cons, List.length_nil]
      have q1 : 256 * encMeasure m a * (fP m a v k ++ cb).size =
          256 * (encMeasure m a * (fP m a v k ++ cb).size) := Nat.mul_assoc _ _ _
      have q2 : 256 * encMeasure m a * (fP m a v k).size = 256 * (encMeasure m a * (fP m a v k).size) :=
        Nat.mul_assoc _ _ _
      have q3 : 2 * (encMeasure m a - 1) * cb.size = 2 * ((encMeasure m a - 1) * cb.size) := Nat.mul_assoc _ _ _
      omega

    · rw [m4, fm]; exact savedQ

end

end Ssz.ARM64.ssz_encode_value
