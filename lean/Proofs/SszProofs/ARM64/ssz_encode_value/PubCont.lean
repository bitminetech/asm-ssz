import SszProofs.ARM64.ssz_encode_value.PubComp
import SszProofs.ARM64.ssz_encode_value.Cont7

/-!
Label 40 (container passes) with the callee exposed, for one run (`cont_head_x`,
`p1_head_x`, `p1_hole_x`, `p1_fix_x`, `p1_done_x`; pass 2 in `PubCont2`).

- `P1W`: the head of label 41 after `k` fields, without the footprint, the output bytes and
  the step count: the segment, the registers and `cursor.out` (`P1` of the one-run proof
  without `out` and `len`).
- Each lemma gives the state with the exact events of the one-run lemma it is copied from.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes formPlace SlotRef slotAt)
open Ssz.Reference (nodeRec fieldRecs fieldVariable holeBytes patchOffset encFixedPass)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep fieldSlot EncCall ParentCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The head of label 41 after `k` fields, without the footprint. -/
structure P1W (e : Env) (m : Bytes) (a : Args) (v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : AtW e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 4084
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = F25 m a
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fsl m a).length
  x27 : u.readReg64 (.gpr 27#5) = Oc m a
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (fP m a v k).size)
  hk : k ≤ (fsl m a).length

/-- The head of label 46 at field `k`, without the footprint. -/
structure P2W (e : Env) (m : Bytes) (a : Args) (v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : AtW e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 4196
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = F25 m a
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fsl m a).length
  x27 : u.readReg64 (.gpr 27#5) = Oc m a
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (vB m a v k).size)
  hk : k ≤ (fsl m a).length

/-- The events of label 40's head (4060 to 4080). -/
def headTr (base S : BitVec 64) (a : Args) : List Event :=
  [aev base 4060 S false (BitVec.ofNat 64 a.node + 16#64), aev base 4064 S false (Xc a + 8#64), pev base 4068 S,
    aev base 4072 S false (BitVec.ofNat 64 a.node + 8#64), aev base 4076 S false (Kc a + 0#64), pev base 4080 S]

/-- The events of the flags test of a field at record `R` (from `o`). -/
def flagTr (base S : BitVec 64) (o : Nat) (R : BitVec 64) : List Event :=
  [pev base o S, aev base (o + 4) S false (R + 0x18#64), pev base (o + 8) S]

/-- The events of a variable field of pass 1 (a hole of 4 bytes), from 4104. -/
def holeTr (base S K : BitVec 64) : List Event :=
  [aev base 4104 S false (K + 0#64), pev base 4108 S, aev base 4112 S true (K + 0#64), pev base 4116 S,
    pev base 4184 S, pev base 4188 S]

/-- The events of a fixed field of pass 1 from 4120: the `NODE` and `SER_CHILD` words, the BL with
its callee, the `cbnz`, and the step to the next field. -/
def fixTr (base S sha R X : BitVec 64) (o : Nat) (blOff : BitVec 64) (u3 : State) (evs1 : List Event) : List Event :=
  nodeTr base o S R X ++ serTr base (o + 24) S ++ (mkEvent sha (.bl blOff) u3 :: evs1) ++ [pev base (o + 60) S]

/-- The facts after the head of a field (the test and the flag test), at the variable or fixed branch. -/
structure P1H (e : Env) (m : Bytes) (a : Args) (o d : Nat) (k : Nat) (fk : TypeField)
    (u u2 : State) (evs : List Event) : Prop where
  at_ : AtW e m a u2 evs
  mem : u2.mem = u.mem
  regs : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))
  pc : u2.pc = e.base + BitVec.ofNat 64 (if fieldVariable fk then o + 12 else d)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem cont_head_x (he : entry m a) (A : Adm e m a) {v : Nat} {u : State} {evs : List Event}
    (h : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 4060)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) (hm : u.mem = M1 e m a) :
    ∃ u1, P1W e m a v 0 u1 (evs ++ headTr e.base (T0 e).sp a) := by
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
  have rr1 : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 →
      u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => r1 j
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
  have e0 : fP m a v 0 = ByteArray.empty := rfl
  refine ⟨u1, h.ext s1 c1 (fun j hj => rr1 j (by rcases hj with h | h | h <;> simp [h])), pc1,
    by rw [rr1 _ (by simp)]; exact x22, ?_, ?_, x27, x28, ?_, Nat.zero_le _⟩
  · rw [x25, vF, vE, el]
  · rw [x26, vL, ln, hfl]
  · rw [e0]
    apply holdsU64_of (by simp; omega)
    rw [m1, hm, out_M1 he A]; simp

/-- 444 to 452 and the flags test of field `k`. -/
theorem p1_head_x (he : entry m a) (A : Adm e m a) {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P1W e m a v k u evs) (hk : k < (fsl m a).length) {fk : TypeField} (hfk : (fsl m a)[k]'hk = fk) :
    ∃ u2, P1H e m a 4092 4120 k fk u u2 (evs ++ ([pev e.base 4084 (T0 e).sp, pev e.base 4088 (T0 e).sp] ++
      flagTr e.base (T0 e).sp 4092 (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))))) := by
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hn64 := (nd_lt he).2.2.1
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨fv0, fv8, fv16, fv24⟩ := fval hk
  obtain ⟨okG, vG, fG⟩ := frec he A hj 24 (by omega)
  obtain ⟨u1, s1, c1, t1⟩ := p1_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have hR1 : recAt u1 = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) :=
    recAt_eq (by rw [t1.regs]; exact inv.x25) (by rw [t1.regs]; exact inv.x28)
  obtain ⟨u2, s2, c2, m2, pc2, x24, _, r2⟩ := flag_test (o := 4092) (d := 4120) (ret := ret e) c1 t1.pc (by decide)
    (by decide) (by decide) i4092 i4096 i4100 (by decide) rfl rfl (by rw [hR1]; exact okG)
  rw [hR1, vG, fv24, fvar_lsb hk] at pc2
  simp only [hfk] at pc2
  rw [hR1] at s2 x24
  have ru2 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b => by
    rw [r2 j a b, t1.regs]
  exact ⟨u2, inv.at_.ext (s1.trans s2) c2 (fun j hj => ru2 j
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)),
    by rw [m2, t1.mem], ru2, x24, pc2⟩

/-- A variable field of pass 1: a hole of 4 bytes. -/
theorem p1_hole_x (he : entry m a) (A : Adm e m a) {v k : Nat} {u u2 : State} {evs evs2 : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P1W e m a v k u evs) (hk : k < (fsl m a).length) {fk : TypeField} (hfk : (fsl m a)[k]'hk = fk) (H : P1H e m a 4092 4120 k fk u u2 evs2)
    (hv : fieldVariable fk = true) :
    ∃ u4, P1W e m a v (k + 1) u4 (evs2 ++ holeTr e.base (T0 e).sp (Kc a)) ∧
      (fP m a v (k + 1)).size = (fP m a v k).size + 4 := by
  have ho := out_fits he
  have hcf := cur_fits he
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hfix := fixed_le he hb
  have hle1 := fP_le (m := m) (a := a) (v := v) (k := k + 1) (by omega)
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (fP m a v k).size) := by
    rw [H.mem]; exact inv.cur
  have pc2 : u2.pc = e.base + BitVec.ofNat 64 4104 := by rw [H.pc, if_pos hv]
  obtain ⟨u3, s3, c3, pc3, m3, r3⟩ := p1_hole (ret := ret e) H.at_.ctx pc2 rfl
    (by rw [H.regs _ (by decide) (by decide), inv.at_.x21]) (curS he A) (rd_cur cur2)
  obtain ⟨u4, s4, c4, pc4, m4, x28, r4⟩ := next540 (ret := ret e) c3 pc3 rfl
  have hstep : fP m a v (k + 1) = fP m a v k ++ holeBytes 4 := by
    rw [fP_succ hk, hfk]; unfold fixedStep; rw [if_pos hv]
  have hsz : (fP m a v (k + 1)).size = (fP m a v k).size + 4 := by
    rw [hstep, ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
  have ru4 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → j ≠ 11#5 → j ≠ 28#5 →
      u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a b c d => by rw [r4 j d, r3 j c, H.regs j a b]
  refine ⟨u4, ⟨H.at_.ext (s3.trans s4) c4 (fun j hj => by
      rw [r4 j (by rcases hj with rfl | rfl | rfl <;> decide), r3 j (by rcases hj with rfl | rfl | rfl <;> decide)]),
    pc4, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, hsz⟩
  · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x22]
  · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x25]
  · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x26]
  · rw [ru4 _ (by decide) (by decide) (by decide) (by decide), inv.x27]
  · rw [x28, r3 _ (by decide), H.regs _ (by decide) (by decide), inv.x28, ← ofNat_add]
  · rw [hsz]
    apply holdsU64_of (by omega)
    rw [m4, m3, read64_write64_same, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat_add,
      Nat.add_assoc]

/-- A fixed field of pass 1: the child call, with the callee exposed. -/
theorem p1_fix_x (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {v k : Nat} {u u2 : State} {evs evs2 : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P1W e m a v k u evs) (hk : k < (fsl m a).length) {fk : TypeField} (hfk : (fsl m a)[k]'hk = fk) (H : P1H e m a 4092 4120 k fk u u2 evs2)
    (hv : fieldVariable fk = false) :
    ∃ u3 f evs1 u4, P1W e m a v (k + 1) u4
        (evs2 ++ (fixTr e.base (T0 e).sp e.sha (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k))) (Xc a)
          4120 bl544 u3 evs1 ++ [pev e.base 4184 (T0 e).sp, pev e.base 4188 (T0 e).sp])) ∧
      u3.pc = e.base + BitVec.ofNat 64 4176 ∧ u3.sp = (T0 e).sp ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u3 ∧
      slotAt (cm u3) (slA e).toNat = fieldSlot v fk ∧
      HoldsU64 (cm u3) a.cursor (out m a + (fP m a v k).size) ∧
      ParentCall m a fk.node (fieldSlot v fk) (fP m a v k) ∧
      DWalk e.base e.sha 0 (cE e bl544 u3 fk.node m a).state f evs1 ∧
      entry (cm u3) (cA m a e fk.node) ∧
      Adm (cE e bl544 u3 fk.node m a) (cm u3) (cA m a e fk.node) ∧
      encMeasure (cm u3) (cA m a e fk.node) < encMeasure m a ∧
      (∃ cn, (D m a).node? fk.node = some cn ∧
        (fP m a v (k + 1)).size = (fP m a v k).size + cn.sszSize) := by
  have ho := out_fits he
  have hcf := cur_fits he
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hn64 := (nd_lt he).2.2.1
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨fv0, fv8, fv16, fv24⟩ := fval hk
  have cur2 : HoldsU64 (fun p => u2.mem.read8 p) a.cursor (out m a + (fP m a v k).size) := by
    rw [H.mem]; exact inv.cur
  have pc2 : u2.pc = e.base + BitVec.ofNat 64 4120 := by rw [H.pc, if_neg (by simp [hv])]
  have hfe : fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (nodeIndex m a)) = fsl m a := rfl
  have hpre := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.fieldFixed
    (child := cw m a) (out := ByteArray.empty) hb hk (by simp only [hfe, hfk]; exact hv)
  obtain ⟨fits, sp⟩ := (Ssz.Proofs.Reference.CallSite.EncodeChild.fields_in he.1.1 (slotValid he)
    hb hk).1 (by simp only [hfe, hfk]; exact hv)
  obtain ⟨cn, hcn, hvar⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.field_node (allValid he) (node_of he).1 hb hk
  simp only [hfe, hfk] at fits hpre hcn hvar fv0 fv8
  have hs0 : cn.sszSize ≠ 0 := by
    intro h0; rw [hv, h0] at hvar; simp at hvar
  have accepts := child_accept he hpre (Or.inl (by
    change (nodeRec (D m a) fk.node).sszSize ≠ 0
    have node : nodeRec (D m a) fk.node = cn := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hcn
    simpa only [node] using hs0))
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
  obtain ⟨u3, f0, evs1, f, sg, cf, Q, atk, fm, fpc, kp⟩ := field_child (ret := ret e) fieldCode480 H.at_.ctx pc2
    (slotW0 he A) rfl rfl rfl rfl rfl rfl rfl rfl rfl H.x24
    (by rw [H.regs _ (by decide) (by decide), inv.at_.x19])
    (by rw [H.regs _ (by decide) (by decide), inv.x22]) okM okN okD
    (Q := fun u3 f evs1 => ∃ cb : ByteArray,
      fP m a v (k + 1) = fP m a v k ++ cb ∧ cb.size = cn.sszSize ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (fP m a v k).size + cb.size) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u3 ∧
      slotAt (cm u3) (slA e).toNat = fieldSlot v fk ∧
      HoldsU64 (cm u3) a.cursor (out m a + (fP m a v k).size) ∧
      DWalk e.base e.sha 0 (cE e bl544 u3 fk.node m a).state f evs1 ∧ entry (cm u3) (cA m a e fk.node) ∧
      Adm (cE e bl544 u3 fk.node m a) (cm u3) (cA m a e fk.node) ∧
      encMeasure (cm u3) (cA m a e fk.node) < encMeasure m a)
    (fun u3 c3 at3 => by
      have pc3 : u3.pc = e.base + BitVec.ofNat 64 4176 := at3.pc
      have hsl := slot_ser he A at3.mem
      rw [hfP] at hsl
      have hsl' : slotAt (fun p => u3.mem.read8 p) (slA e).toNat = fieldSlot v fk := by
        rw [hsl, toNat_ofNat_lt fits', toNat_ofNat_lt v64]; rfl
      have cu3 := cur_ser he A at3.mem cur2
      obtain ⟨f, evs1, cb, sg, cf, cr, _, _, hcb, hw, _, cur', _, _, walk, Cent, adm, hlt1⟩ :=
        call_x (o := 4176) (j := fk.node) (t := fieldSlot v fk) (pre := fP m a v k)
          he A ih c3 pc3 (by decide) i4176 (by rw [pc3]; exact tgt_bl _ 4176 _ (by decide))
          (by rw [at3.x0, H.regs _ (by decide) (by decide), inv.at_.x19]) (by rw [at3.x1, hfN]) at3.x2
          (by rw [at3.x3, H.regs _ (by decide) (by decide), inv.at_.x21]) hsl' cu3 hpre accepts
      have hcs : cb.size = cn.sszSize := by
        exact fixed_cb_size he rfl hpre hcb hcn hs0
      exact ⟨f, evs1, sg, cf, cr, cb, by
          rw [fP_succ hk]; simp only [hfk]; unfold fixedStep; rw [if_neg (by simp [hv])]; exact hw,
        hcs, cur', c3, hsl', cu3, walk, Cent, adm, hlt1⟩)
  obtain ⟨cb, hst, hcs, curQ, c3, sl3, cu3, w3, en3, ad3, lt3⟩ := Q
  obtain ⟨u4, s4, c4, pc4, m4, x28, r4⟩ := next540 (ret := ret e) cf fpc rfl
  have ru4 : ∀ j : BitVec 5, KeptR j → j ≠ 24#5 → j ≠ 28#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [r4 j h3, kp j h1, H.regs j (not_kept h1 _ (by decide)) h2]
  refine ⟨u3, f0, evs1, u4, ⟨H.at_.ext (sg.trans s4) c4 (fun j hj => by
      rw [r4 j (by rcases hj with rfl | rfl | rfl <;> decide),
        kp j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))]),
    pc4, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, atk.pc, c3.sp, c3, sl3, cu3, hpre, w3, en3, ad3, lt3, cn, hcn, ?_⟩
  · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x22]
  · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x25]
  · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x26]
  · rw [ru4 _ (keptR_of (by decide)) (by decide) (by decide), inv.x27]
  · rw [x28, kp _ (keptR_of (by decide)), H.regs _ (by decide) (by decide), inv.x28, ← ofNat_add]
  · rw [m4, fm, hst, ByteArray.size_append, ← Nat.add_assoc]; exact curQ
  · rw [hst, ByteArray.size_append, hcs]

/-- 444 and 448 at the end of pass 1, then 548. -/
theorem p1_done_x (he : entry m a) (A : Adm e m a) {v : Nat} {u : State} {evs : List Event}
    (inv : P1W e m a v (fsl m a).length u evs) :
    ∃ u2, P2W e m a v 0 u2 (evs ++ ([pev e.base 4084 (T0 e).sp, pev e.base 4088 (T0 e).sp] ++
      [pev e.base 4192 (T0 e).sp])) := by
  obtain ⟨u1, s1, c1, t1⟩ := p1_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, if_pos (Nat.le_refl _)] at t1
  obtain ⟨u2, s2, c2, r2⟩ := p2_init (ret := ret e) c1 t1.pc rfl
  have ru : ∀ j : BitVec 5, j ≠ 28#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [r2.other j h, t1.regs]
  have m2 : u2.mem = u.mem := by rw [r2.mem, t1.mem]
  refine ⟨u2, ⟨inv.at_.ext (s1.trans s2) c2 (fun j hj => ru j (by rcases hj with rfl | rfl | rfl <;> decide)),
    r2.pc, by rw [ru _ (by decide), inv.x22], by rw [ru _ (by decide), inv.x25], by rw [ru _ (by decide), inv.x26],
    by rw [ru _ (by decide), inv.x27], r2.val, ?_, Nat.zero_le _⟩⟩
  rw [m2, vB_zero]; exact inv.cur

end

end Ssz.ARM64.ssz_encode_value
