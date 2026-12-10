import SszProofs.ARM64.ssz_encode_value.ContOffset
import SszProofs.ARM64.ssz_encode_value.ChildRefusal
import SszProofs.ARM64.ssz_encode_value.CallAny

/-! A nested variable field's refusal skips the remaining fields and returns
through the parent cursor rollback. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (u64At descriptorAt HoldsU64)
open Ssz.Reference (fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fieldSlot EncCall ParentCall child_walk pass1_hole_entry fixedPre)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem p2_child_refusal {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a) (ih : IHyp m a)
    {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2 e m a v k u evs) (hk : k < (fsl m a).length)
    (hv : fieldVariable ((fsl m a)[k]'hk) = true)
    (fitOffset : (vB m a v k).size < 2 ^ 32)
    (badChild : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m ((fsl m a)[k]'hk).node
      (fieldSlot v ((fsl m a)[k]'hk)) = .ok bytes) : ∃ f tr, Refused e m a f tr := by
  obtain ⟨u2, at2, pc2, mu2, x24, r2⟩ := p2_variable_start he A hb inv hk hv
  let fk := (fsl m a)[k]'hk
  have hcall : ParentCall m a fk.node (fieldSlot v fk) (vP m a v k) :=
    EncCall.fieldVar (child := cw m a) (out := ByteArray.empty) hb hk hv
  have noWrite : writes m a ≠ true := by
    intro hw
    obtain ⟨cb, ok, h, _, _, _, _, accepts⟩ := child_walk he hcall
    have eq := accepts hw
    subst ok
    exact badChild ⟨cb, h.1⟩
  have w0 : wrc m a = 0#64 := by
    by_contra h
    exact noWrite ((wr_ne he).mp h)
  have low := low0' he A
  have c22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v := by rw [r2 _ (by decide) (by decide), inv.x22]
  have delta : BitVec.ofNat 64 (out m a + (vB m a v k).size) - u2.readReg64 (.gpr 27#5) =
      BitVec.ofNat 64 (vB m a v k).size := by
    rw [r2 _ (by decide) (by decide), inv.x27, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (vB m a v k).size) := by
    rw [mu2]; exact inv.cur
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨okO, _, _⟩ := frec he A hj 16 (by omega)
  obtain ⟨u3, s3, c3, pc3, m3, r3⟩ := p2_off (ret := ret e) (wr := 0#64)
    (C := BitVec.ofNat 64 (out m a + (vB m a v k).size)) at2.ctx pc2 rfl rfl rfl
    at2.x21 at2.x19 x24 (curS he A) (by rw [← w0]; exact wr_T0 he A) (rd_cur cur2)
    (by rw [delta]; exact shr32_ofNat fitOffset) okO (fun h => False.elim (h rfl))
  rw [if_pos rfl] at m3
  have g3 : GoodE e m a (off2Tr e.base (T0 e).sp (Xc a) (Kc a) (u2.readReg64 (.gpr 27#5))
      (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) 0#64
      ((T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 16#64))) := by
    apply good_of_own
    simp only [off2Tr, if_true, List.append_nil, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd low (fun p hp => Or.inr (cur_w he p hp)), ok_pev low, ok_pev low, ok_pev low,
      ok_rd low (ctxw_fp he), ok_pev low⟩
  have at3 := at2.ext s3 c3 g3 (fun j hj => r3 j
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide))
  obtain ⟨okM, vM, fM⟩ := frec he A hj 8 (by omega)
  obtain ⟨okN, vN, fN⟩ := frec he A hj 0 (by omega)
  obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
  obtain ⟨fv0, fv8, _, _⟩ := fval (m := m) (a := a) hk
  have hfP : fieldP (T0 e) (BitVec.ofNat 64 v) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) =
      BitVec.ofNat 64 (v + fk.memOffset) := by
    unfold fieldP
    rw [show (0x08#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, vM, fv8, ofNat_add]
  have hfN : fieldN (T0 e) (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) =
      BitVec.ofNat 64 ((D m a).nodeAddr fk.node) := by
    unfold fieldN
    rw [show (0x00#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, vN, fv0,
      show (0x48#64 : BitVec 64) = 72#64 from rfl, ← naddr]
    rw [show Xc a + BitVec.ofNat 64 0 = Xc a + 0#64 from rfl, vD]
  obtain ⟨u4, s4, c4, args⟩ := field_child_entry (ret := ret e) fieldCode596 c3 pc3 (slotW0 he A)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [r3 _ (by decide) (by decide) (by decide), x24]) at3.x19
    (by rw [r3 _ (by decide) (by decide) (by decide), c22]) okM okN okD
  have g4 : GoodE e m a (nodeTr e.base 5496 (T0 e).sp
      (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) ++ serTr e.base 5520 (T0 e).sp) := by
    refine Good.append ?_ (good_of_own (serTr_ok he A _))
    apply good_of_own
    intro ev hev
    simp only [nodeTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ok_pev low | exact ok_rd low fM | exact ok_rd low fN | exact ok_rd low fD
  have keep3 (j : BitVec 5) (hj : j = 19#5 ∨ j = 20#5 ∨ j = 21#5) : KeptR j := by
    rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide)
  have at4 := at3.ext s4 c4 g4 (fun j hj => args.kept j (keep3 j hj))
  have pc4 : u4.pc = e.base + BitVec.ofNat 64 5552 := args.pc
  have hsl := slot_ser he A args.mem
  rw [hfP] at hsl
  obtain ⟨fFits, _⟩ := (Ssz.Proofs.Reference.CallSite.EncodeChild.fields_in he.1.1 (slotValid he) hb hk).2 hv
  have fFits' : v + fk.memOffset < 2 ^ 64 := by
    change v + fk.memOffset + 16 ≤ 2 ^ 64 at fFits
    omega
  have vFits : v < 2 ^ 64 := by omega
  have prefix_size : (vP m a v k).size = (vB m a v k).size := by
    have hf := pass1_hole_entry he hb hk hv
    have hge := vB_ge (m := m) (a := a) (v := v) (k := k)
    have hfp : (fP m a v (fsl m a).length).size = (Ssz.Reference.encFixedPass (cw m a) v (fsl m a) .empty).size := by
      unfold fP fixedPre
      rw [List.take_length]
      rfl
    have room : fk.sszOffset + 4 ≤ (vB m a v k).size := by
      apply Nat.le_trans _ hge
      rw [hfp]
      exact hf
    rw [vP_eq hk]
    exact patch_size' _ _ _ room
  have cur4 : HoldsU64 (fun p => u4.mem.read8 p) a.cursor (out m a + (vP m a v k).size) := by
    rw [prefix_size]
    exact cur_ser he A args.mem (by rw [m3]; exact cur2)
  obtain ⟨f, inner, cb, ok, call, cf, cr, callGood, callLen, refChild, _, room, status, _, unch, _⟩ :=
    call_any_x he A ih c4 pc4 (by decide) i5552 (by rw [pc4]; exact tgt_bl _ 5552 _ (by decide))
      (by rw [args.x0, at3.x19]) (by rw [args.x1, hfN]) args.x2 (by rw [args.x3, at3.x21])
      (by rw [hsl, toNat_ofNat_lt fFits', toNat_ofNat_lt vFits]; rfl) cur4 hcall
  cases ok with
  | true => exact False.elim (badChild ⟨cb, refChild.1⟩)
  | false =>
    have atf := at4.ext call cf callGood (fun j hj => cr.kept j (keep3 j hj))
    have saved3 : SavedOut e m a u3.mem := by rw [m3, mu2]; exact inv.saved
    have savedf : SavedOut e m a f.mem := by
      refine saved_after A he (saved_after_child saved3 args.mem) ?_
      intro p hn hs
      exact unch p (fun hp => hn (Or.inl hp)) (fun hp => noWrite hp.1) hs
    apply child_refusal he A atf cr.pc (by decide) i5556 (by decide) status
    · rw [← sp_T0]; exact savedf
    · have bound := inv.len
      have rs := Rs_le (fs := fsl m a) (k := k + 1)
      have extra : Rs (fsl m a) (k + 1) = Rs (fsl m a) k + 200 := by
        rw [Rs_succ hk]
        simp only [rr, hv, if_true]
      rw [extra] at rs
      have scale := Nat.mul_le_mul_left (256 * encMeasure m a) room
      rw [prefix_size] at scale
      have mul := Nat.mul_le_mul_right cb.size (Nat.sub_le (encMeasure m a) 1)
      simp only [fieldOffsetTrace, off2Tr, if_true, nodeTr, serTr,
        List.length_append, List.length_cons, List.length_nil, List.append_nil]
      unfold stepBound
      have e1 : 128 * (2 * encMeasure m a * encodedLength m a + 1) =
          128 + 256 * (encMeasure m a * encodedLength m a) := by ring
      have e2 : 128 * (2 * (encMeasure m a - 1) * cb.size + 1) =
          128 + 256 * ((encMeasure m a - 1) * cb.size) := by ring
      rw [e1]
      rw [e2] at callLen
      have accum : 256 * (encMeasure m a * (vB m a v k).size) + 256 * (encMeasure m a * cb.size) ≤
          256 * (encMeasure m a * encodedLength m a) := by
        simpa only [Nat.mul_assoc, Nat.mul_add] using scale
      rw [Nat.mul_assoc] at bound
      clear e1 e2 scale room
      omega

end Ssz.ARM64.ssz_encode_value
