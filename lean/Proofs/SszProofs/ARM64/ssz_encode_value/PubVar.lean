import SszProofs.ARM64.ssz_encode_value.PubComp2
import SszProofs.ARM64.ssz_encode_value.PVar5

/-!
Label 70 (variable-size elements) with the callee exposed, for one run.

- `VInvW`: `VInv` without the footprint, the output bytes and the step count.
- `var_step_x`: one element as `var_step`, with the exact events (the offset store and the
  child call, the callee's events `evs1` and the BL state `u3`) and the facts the two-run
  proof needs: the slot, `cursor.out` at the BL, the callee's walk, entry, admissibility and
  measure, the child's encoding, and the walk to the next element.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 SlotRef slotAt descriptorAt)
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestSlot ParentCall InSpan)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The head of label 71 after `k` elements, without the footprint. -/
structure VInvW (e : Env) (m : Bytes) (a : Args) (E c v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : AtW e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 5716
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 k
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (walkFrom m k v)
  x28 : u.readReg64 (.gpr 28#5) = Oc m a
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size)
  hk : k ≤ c

def v808 (base sp : BitVec 64) : List Event := [pev base 5716 sp, pev base 5720 sp]

def vcallTr (base sp sha : BitVec 64) (W : BitVec 64) (u3 : State) (evs : List Event) : List Event :=
  serTr base 5752 sp ++ (mkEvent sha (.bl bl904) u3 :: evs) ++
    [pev base 5788 sp, aev base 5792 sp false (W + 0#64), pev base 5796 sp, pev base 5800 sp, pev base 5804 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem var_step_x (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {E c v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (inv : VInvW e m a E c v k u evs) (hk : k < c)
    (accepted : ElemAccepted m a E c v k) :
    ∃ u3 f evs1 t' cb, VInvW e m a E c v (k + 1) t'
        (evs ++ v808 e.base (T0 e).sp ++ offTr e.base (T0 e).sp (Xc a) (Kc a) (Oc m a) (BitVec.ofNat 64 k) (wrc m a) ++
          vcallTr e.base (T0 e).sp e.sha (BitVec.ofNat 64 (walkFrom m k v)) u3 evs1) ∧
      u3.pc = e.base + BitVec.ofNat 64 5784 ∧ u3.sp = (T0 e).sp ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u3 ∧
      slotAt (cm u3) (slA e).toNat = nestSlot m v k ∧
      HoldsU64 (cm u3) a.cursor (out m a + (nB m a E c v k).size) ∧
      ParentCall m a E (nestSlot m v k) (nP m a E c v k) ∧
      DWalk e.base e.sha 0 (cE e bl904 u3 E m a).state f evs1 ∧ entry (cm u3) (cA m a e E) ∧
      Adm (cE e bl904 u3 E m a) (cm u3) (cA m a e E) ∧ encMeasure (cm u3) (cA m a e E) < encMeasure m a ∧
      Ssz.Reference.encodeValue (descriptorAt m a.desc) m E (nestSlot m v k) = .ok cb ∧
      nB m a E c v (k + 1) = nP m a E c v k ++ cb ∧
      walkFrom m (k + 1) v = walkFrom m k v + u64At m (walkFrom m k v) ∧
      InSpan (D m a) m (nodeIndex m a) (slotRef m a) (walkFrom m k v) 8 := by
  have ho := out_fits he
  have hcf := cur_fits he
  have htab := table_le he hb hs
  have nbs := nB_size (m := m) (a := a) (E := E) (c := c) (v := v) (k := k)
  obtain ⟨h8, sp, hw1, hlt⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_var_in he.1.1 (slotValid he) hb hs hk
  have isp := Ssz.Proofs.Reference.CallSite.EncodeChild.inSpan_sub sp h8
  obtain ⟨sfP, srP⟩ := span_rdv isp
  obtain ⟨okS, vS, fS⟩ := rd3 he A (x := walkFrom m k v) (by omega) srP
  rw [← BitVec.add_zero (BitVec.ofNat 64 (walkFrom m k v))] at okS vS fS
  obtain ⟨u1, s1, c1, t1⟩ := var_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x24, toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have h1 := inv.at_.ext s1 c1 (fun j _ => t1.regs j)
  have r1 : ∀ j, u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := t1.regs
  have T4 : u1.readReg64 (.gpr 28#5) + (u1.readReg64 (.gpr 24#5) <<< 2) = BitVec.ofNat 64 (out m a + 4 * k) := by
    rw [r1, r1, inv.x28, inv.x24, shl2 k (by omega), ofNat_add]
  have hC : u1.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (nB m a E c v k).size) := by
    rw [t1.mem]; exact rd_cur inv.cur
  have dsub : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - u1.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [r1, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨u2, s2, c2, pc2, m2, r2⟩ := var_off (ret := ret e) (wr := wrc m a) c1 t1.pc rfl rfl rfl
    (by rw [r1, inv.at_.x21]) (by rw [r1, inv.at_.x19]) (curS he A) (wr_T0 he A) hC
    (by rw [dsub]; exact shr32_ofNat (accepted.1))
    (by
      rw [T4]
      intro hwr
      have hw := (wr_ne he).mp hwr
      refine ⟨fun i hi => ?_, fun p hp => Or.inl (within_out he hw (by omega) hp)⟩
      rw [ofNat_add]
      have := (out_i he A hw (i := 4 * k + i) (by omega)).2.2.2.2
      rwa [← Nat.add_assoc] at this)
  rw [r1, r1, inv.x28, inv.x24] at s2
  rw [T4] at m2
  rw [dsub] at m2
  have r2' : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b d => by
    rw [r2 j a b d, r1]
  have h2 := h1.ext s2 c2 (fun j hj => by
    rw [r2 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide)])
  have m1u : u1.mem = u.mem := t1.mem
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
  have hP64 : walkFrom m k v < 2 ^ 64 := by omega
  have hpar := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemVar (child := cw m a) (out := ByteArray.empty)
    hb hs hk
  obtain ⟨u3, f, evs1, t', sg, ct', Q, at3, tm, vs⟩ := var_call (ret := ret e) c2 pc2 (slotW0 he A)
    rfl rfl rfl rfl rfl rfl rfl rfl (by rw [r2' _ (by decide) (by decide) (by decide), inv.x27])
    (by rw [r2' _ (by decide) (by decide) (by decide), inv.x25]) okS
    (Q := fun u3 f evs1 => ∃ cb : ByteArray,
      nB m a E c v (k + 1) = nP m a E c v k ++ cb ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (nP m a E c v k).size + cb.size) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u3 ∧
      slotAt (cm u3) (slA e).toNat = nestSlot m v k ∧
      HoldsU64 (cm u3) a.cursor (out m a + (nB m a E c v k).size) ∧
      DWalk e.base e.sha 0 (cE e bl904 u3 E m a).state f evs1 ∧ entry (cm u3) (cA m a e E) ∧
      Adm (cE e bl904 u3 E m a) (cm u3) (cA m a e E) ∧ encMeasure (cm u3) (cA m a e E) < encMeasure m a ∧
      Ssz.Reference.encodeValue (descriptorAt m a.desc) m E (nestSlot m v k) = .ok cb)
    (fun u3 c3 at3 => by
      have pc3 : u3.pc = e.base + BitVec.ofNat 64 5784 := at3.pc
      have hsl := slot_ser he A at3.mem
      have hsl' : slotAt (fun p => u3.mem.read8 p) (slA e).toNat = nestSlot m v k := by
        rw [hsl, toNat_ofNat_lt hP64]; rfl
      have cu3 : HoldsU64 (fun p => u3.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size) :=
        cur_ser he A at3.mem cur2
      have hcur3 : HoldsU64 (fun p => u3.mem.read8 p) a.cursor (out m a + (nP m a E c v k).size) := by
        rw [nP_size hk]; exact cu3
      obtain ⟨f, evs1, cb, sg, cf, cr, _, _, hcb, hw, _, cur', _, _, walk, Cent, adm, hlt1⟩ :=
        call_x (o := 5784) (j := E) (t := nestSlot m v k) (pre := nP m a E c v k)
          he A ih c3 pc3 (by decide) i5784 (by rw [pc3]; exact tgt_bl _ 5784 _ (by decide))
          (by rw [at3.x0, r2' _ (by decide) (by decide) (by decide), inv.at_.x19]) at3.x1 at3.x2
          (by rw [at3.x3, r2' _ (by decide) (by decide) (by decide), inv.at_.x21]) hsl' hcur3 hpar accepted.2
      exact ⟨f, evs1, sg, cf, cr, cb, by rw [nB_succ, hw], cur', c3, hsl', cu3, walk, Cent, adm, hlt1, hcb⟩)
  obtain ⟨cb, hn1, curQ, c3, sl3, cu3, w3, en3, ad3, lt3, hcb⟩ := Q
  have hnp := nP_size (m := m) (a := a) (E := E) (v := v) hk
  have kp : ∀ j : BitVec 5, KeptR j → j ≠ 24#5 → j ≠ 27#5 → j ≠ 11#5 → j ≠ 12#5 →
      t'.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 h3 h4 h5 => by
    rw [vs.kept j h1 h2 h3, r2' j h4 h5 (not_kept h1 _ (by decide))]
  refine ⟨u3, f, evs1, t', cb, ⟨h2.ext sg ct' (fun j hj => by
      rw [vs.kept j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)]),
    vs.pc, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, at3.pc, c3.sp, c3, sl3, cu3, hpar, w3, en3, ad3, lt3, hcb, hn1, hw1,
    isp⟩
  · rw [vs.x24, r2' _ (by decide) (by decide) (by decide), inv.x24, ← ofNat_add]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x25]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x26]
  · rw [vs.x27, vS, ofNat_add, hw1]
  · rw [kp _ (keptR_of (by decide)) (by decide) (by decide) (by decide) (by decide), inv.x28]
  · rw [tm, hn1, ByteArray.size_append, ← Nat.add_assoc]; exact curQ

end

end Ssz.ARM64.ssz_encode_value
