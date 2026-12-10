import SszProofs.ARM64.ssz_encode_value.PubRefusalCall

/-! A refused variable element exits after the child call. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev aev)
open Ssz.Layout (HoldsU64 slotAt)
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestSlot nestStep nestBefore EncCall ParentCall child_walk)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem var_child_refusalW {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (ih : IHyp m a) {E c v k : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64) {u : State} {evs : List Event}
    (inv : VInvW e m a E c v k u evs) (hk : k < c) (fitOffset : (nB m a E c v k).size < 2 ^ 32)
    (badChild : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m E (nestSlot m v k) = .ok bytes) :
    ∃ u3 f finish inner, RefusedW e m a finish
      ((((evs ++ elementTestTrace e) ++
        offTr e.base (T0 e).sp (Xc a) (Kc a) (Oc m a) (BitVec.ofNat 64 k) 0#64) ++
        serTr e.base 5752 (T0 e).sp) ++
        (mkEvent e.sha (.bl bl904) u3 :: inner) ++ [pev e.base 5788 (T0 e).sp]) ∧
      u3.pc = e.base + BitVec.ofNat 64 5784 ∧ u3.sp = (T0 e).sp ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u3 ∧
      slotAt (cm u3) (slA e).toNat = nestSlot m v k ∧
      HoldsU64 (cm u3) a.cursor (out m a + (nB m a E c v k).size) ∧
      DWalk e.base e.sha 0 (cE e bl904 u3 E m a).state f inner ∧
      entry (cm u3) (cA m a e E) ∧ Adm (cE e bl904 u3 E m a) (cm u3) (cA m a e E) ∧
      encMeasure (cm u3) (cA m a e E) < encMeasure m a := by
  obtain ⟨u1, at1, pc1, m1, regs1⟩ := var_activeW hc64 inv hk
  have hcall : ParentCall m a E (nestSlot m v k) (nP m a E c v k) :=
    EncCall.elemVar (child := cw m a) (out := ByteArray.empty) hb hs hk
  have noWrite : writes m a ≠ true := by
    intro hw
    obtain ⟨cb, ok, h, _, _, _, _, accepts⟩ := child_walk he hcall
    have eq := accepts hw
    subst ok
    exact badChild ⟨cb, h.1⟩
  have w0 : wrc m a = 0#64 := by
    by_contra h
    exact noWrite ((wr_ne he).mp h)
  have cur1 : HoldsU64 (fun p => u1.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size) := by
    rw [m1]; exact inv.cur
  have delta : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - u1.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [regs1, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨u2, s2, c2, pc2, m2, regs2⟩ := var_off (ret := ret e) (wr := 0#64)
    at1.ctx pc1 rfl rfl rfl at1.x21 at1.x19 (curS he A) (by rw [← w0]; exact wr_T0 he A)
    (rd_cur cur1) (by rw [delta]; exact shr32_ofNat fitOffset) (fun h => False.elim (h rfl))
  rw [if_pos rfl] at m2
  rw [regs1 28#5, regs1 24#5, inv.x28, inv.x24] at s2
  have at2 := at1.ext s2 c2 (fun j hj => regs2 j
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide))
  obtain ⟨u3, s3, c3, args⟩ := ser_args (ret := ret e) serCode836 c2 pc2 (slotW0 he A)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have r3 (j : BitVec 5) (hj : j = 19#5 ∨ j = 20#5 ∨ j = 21#5) :
      u3.readReg64 (.gpr j) = u2.readReg64 (.gpr j) :=
    args.other j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  have at3 := at2.ext s3 c3 r3
  have r27 : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (walkFrom m k v) := by
    rw [regs2 _ (by decide) (by decide) (by decide), regs1, inv.x27]
  have r25 : u2.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) := by
    rw [regs2 _ (by decide) (by decide) (by decide), regs1, inv.x25]
  obtain ⟨h8, sp, _, hlt⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_var_in he.1.1 (slotValid he) hb hs hk
  have fit : walkFrom m k v < 2 ^ 64 := by omega
  have sl := slot_ser he A args.mem
  rw [r27] at sl
  have cur3 : HoldsU64 (fun p => u3.mem.read8 p) a.cursor (out m a + (nP m a E c v k).size) := by
    rw [nP_size hk]
    exact cur_ser he A args.mem (by rw [m2]; exact cur1)
  have pc3 : u3.pc = e.base + BitVec.ofNat 64 5784 := args.pc
  have slot3 : slotAt (cm u3) (slA e).toNat = nestSlot m v k := by
    unfold cm
    rw [sl, toNat_ofNat_lt fit]
    rfl
  obtain ⟨f, finish, inner, run, walk, en, adm, lt⟩ :=
    one_child_refusedW he A ih at3 pc3 (by decide) i5784 (by rw [pc3]; exact tgt_bl _ 5784 _ (by decide))
      (by decide) i5788 (by decide) (by rw [args.x0, at2.x19]) (by rw [args.x1, r25])
      args.x2 (by rw [args.x3, at2.x21]) slot3 cur3 hcall badChild
  exact ⟨u3, f, finish, inner, run, pc3, c3.sp, c3, slot3,
    by rw [nP_size hk] at cur3; exact cur3, walk, en, adm, lt⟩

end Ssz.ARM64.ssz_encode_value
