import SszProofs.ARM64.ssz_encode_value.PubRefusalCall

/-! A refused variable field exits after the child call. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev aev)
open Ssz.Layout (u64At descriptorAt HoldsU64 SlotRef slotAt)
open Ssz.Reference (fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fieldSlot EncCall ParentCall child_walk pass1_hole_entry fixedPre)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem p2_child_refusalW {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a) (ih : IHyp m a)
    {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2W e m a v k u evs) (hk : k < (fsl m a).length)
    (hv : fieldVariable ((fsl m a)[k]'hk) = true)
    (fitOffset : (vB m a v k).size < 2 ^ 32)
    (badChild : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m ((fsl m a)[k]'hk).node
      (fieldSlot v ((fsl m a)[k]'hk)) = .ok bytes) :
    ∃ u4 f finish inner, RefusedW e m a finish
      ((((evs ++ fieldOffsetTrace e m a k) ++
        off2Tr e.base (T0 e).sp (Xc a) (Kc a) (Oc m a)
          (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) 0#64
          (BitVec.ofNat 64 ((fsl m a)[k]'hk).sszOffset)) ++
        (nodeTr e.base 5496 (T0 e).sp
          (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a) ++ serTr e.base 5520 (T0 e).sp)) ++
        (mkEvent e.sha (.bl bl672) u4 :: inner) ++ [pev e.base 5556 (T0 e).sp]) ∧
      u4.pc = e.base + BitVec.ofNat 64 5552 ∧ u4.sp = (T0 e).sp ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u4 ∧
      slotAt (cm u4) (slA e).toNat = fieldSlot v ((fsl m a)[k]'hk) ∧
      HoldsU64 (cm u4) a.cursor (out m a + (vB m a v k).size) ∧
      DWalk e.base e.sha 0 (cE e bl672 u4 ((fsl m a)[k]'hk).node m a).state f inner ∧
      entry (cm u4) (cA m a e ((fsl m a)[k]'hk).node) ∧
      Adm (cE e bl672 u4 ((fsl m a)[k]'hk).node m a) (cm u4) (cA m a e ((fsl m a)[k]'hk).node) ∧
      encMeasure (cm u4) (cA m a e ((fsl m a)[k]'hk).node) < encMeasure m a := by
  obtain ⟨u2, H⟩ := p2_head_x he A hb inv hk rfl
  have pc2 : u2.pc = e.base + BitVec.ofNat 64 5464 := by rw [H.pc, if_pos hv]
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
  have c22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v := by rw [H.regs _ (by decide) (by decide), inv.x22]
  have delta : BitVec.ofNat 64 (out m a + (vB m a v k).size) - u2.readReg64 (.gpr 27#5) =
      BitVec.ofNat 64 (vB m a v k).size := by
    rw [H.regs _ (by decide) (by decide), inv.x27, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (vB m a v k).size) := by
    rw [H.mem]; exact inv.cur
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨okO, vO, _⟩ := frec he A hj 16 (by omega)
  obtain ⟨u3, s3, c3, pc3, m3, r3⟩ := p2_off (ret := ret e) (wr := 0#64)
    (C := BitVec.ofNat 64 (out m a + (vB m a v k).size)) H.at_.ctx pc2 rfl rfl rfl
    H.at_.x21 H.at_.x19 H.x24 (curS he A) (by rw [← w0]; exact wr_T0 he A) (rd_cur cur2)
    (by rw [delta]; exact shr32_ofNat fitOffset) okO (fun h => False.elim (h rfl))
  rw [if_pos rfl] at m3
  obtain ⟨_, _, fv16, _⟩ := fval (m := m) (a := a) hk
  have c27 : u2.readReg64 (.gpr 27#5) = Oc m a := (H.regs _ (by decide) (by decide)).trans inv.x27
  rw [c27, vO, fv16] at s3
  have at3 := H.at_.ext s3 c3 (fun j hj => r3 j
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
    (by rw [r3 _ (by decide) (by decide) (by decide), H.x24]) at3.x19
    (by rw [r3 _ (by decide) (by decide) (by decide), c22]) okM okN okD
  have keep3 (j : BitVec 5) (hj : j = 19#5 ∨ j = 20#5 ∨ j = 21#5) : KeptR j := by
    rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide)
  have at4 := at3.ext s4 c4 (fun j hj => args.kept j (keep3 j hj))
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
  have slot4 : slotAt (cm u4) (slA e).toNat = fieldSlot v fk := by
    unfold cm
    rw [hsl, toNat_ofNat_lt fFits', toNat_ofNat_lt vFits]
    rfl
  obtain ⟨f, finish, inner, run, walk, en, adm, lt⟩ :=
    one_child_refusedW he A ih at4 pc4 (by decide) i5552 (by rw [pc4]; exact tgt_bl _ 5552 _ (by decide))
      (by decide) i5556 (by decide) (by rw [args.x0, at3.x19]) (by rw [args.x1, hfN])
      args.x2 (by rw [args.x3, at3.x21]) slot4 cur4 hcall badChild
  exact ⟨u4, f, finish, inner, run, pc4, c4.sp, c4, slot4,
    by rw [prefix_size] at cur4; exact cur4, walk, en, adm, lt⟩

end Ssz.ARM64.ssz_encode_value
