import SszProofs.ARM64.ssz_encode_value.PubCallTwo
import SszProofs.ARM64.ssz_encode_value.Equal

/-!
Label 65 (composite fixed-size elements) with the callee exposed, for one run.

- `ihyp_all`: the induction hypothesis of the one-run proof holds at every entry
  (from `step` by `equal_of_induction`).
- `CInvW`: `CInv` without the footprint, the output bytes and the step count.
- `comp_step_x`: one element as `comp_step`, with the exact events (the callee's events
  `evs'` and the BL state `u1`) and the facts the two-run proof needs at the BL: the slot,
  `cursor.out`, the callee's walk, entry, admissibility and measure.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes HoldsU64 SlotRef slotAt descriptorAt kindBoolean formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot EncCall ParentCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ihyp_all (m : Bytes) (a : Args) : IHyp m a := fun e' m' a' _ he' adm' =>
  (equal_of_induction (spec := bspec) (stepBound := stepBound) (M := bmachine) encMeasure
    (fun e m a he adm ih => step e m a he adm ih)) e' m' a' he' adm'

/-- The head of label 65 after `k` elements, without the footprint. -/
structure CInvW (e : Env) (m : Bytes) (a : Args) (E c v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : AtW e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 4392
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (c - k)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (v + k * (nodeRec (D m a) E).memSize)
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (ePre m a E v k).size)
  hk : k ≤ c

/-- The events of one element of label 65. -/
def compTr (base sp sha : BitVec 64) (N : BitVec 64) (u1 : State) (evs : List Event) : List Event :=
  [pev base 4392 sp] ++ serTr base 4396 sp ++ (mkEvent sha (.bl bl796) u1 :: evs) ++
    [aev base 4436 sp false (N + 32#64), pev base 4440 sp, pev base 4444 sp, pev base 4448 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem comp_step_x (he : entry m a) (A : Adm e m a) {E c v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) E).kind ≤ kindBoolean) (hc64 : c < 2 ^ 64)
    (inv : CInvW e m a E c v k u evs) (hk : k < c) :
    ∃ u1 f evs' t', CInvW e m a E c v (k + 1) t'
        (evs ++ compTr e.base (T0 e).sp e.sha (BitVec.ofNat 64 ((D m a).nodeAddr E)) u1 evs') ∧
      u1.pc = e.base + BitVec.ofNat 64 4428 ∧ u1.sp = (T0 e).sp ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u1 ∧
      slotAt (cm u1) (slA e).toNat = elemSlot (descriptorAt m a.desc) E v k ∧
      HoldsU64 (cm u1) a.cursor (out m a + (ePre m a E v k).size) ∧
      ParentCall m a E (elemSlot (descriptorAt m a.desc) E v k) (ePre m a E v k) ∧
      DWalk e.base e.sha 0 (cE e bl796 u1 E m a).state f evs' ∧ entry (cm u1) (cA m a e E) ∧
      Adm (cE e bl796 u1 E m a) (cm u1) (cA m a e E) ∧ encMeasure (cm u1) (cA m a e E) < encMeasure m a ∧
      (ePre m a E v (k + 1)).size = (ePre m a E v k).size + (nodeRec (D m a) E).sszSize := by
  have hE := elem_lt he hb
  obtain ⟨hlt, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp_in he.1.1 (slotValid he) (enc_walk he)
    hb hs hbk hk
  have hlt' : v + k * (nodeRec (D m a) E).memSize + (nodeRec (D m a) E).memSize < 2 ^ 64 := hlt
  obtain ⟨okM, vM, fM⟩ := efld he A hE 32 (by omega)
  have vM' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 32#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).memSize := by rw [vM]; rfl
  have nz : u.readReg64 (.gpr 26#5) ≠ 0#64 := by rw [inv.x26]; exact lt64 _ (by omega) 0 (by omega) (by decide)
  have hpre := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemFixed
    (child := cw m a) (out := ByteArray.empty) hb hs hbk hk
  obtain ⟨u', f, evs', t', sg, ct', Q, ats, tm, cs⟩ := comp_iter (ret := ret e) inv.at_.ctx inv.pc (slotW0 he A)
    rfl rfl rfl rfl rfl rfl rfl rfl inv.x25 okM nz
    (Q := fun u' f evs' => ∃ cb : ByteArray, 1 ≤ cb.size ∧
      ePre m a E v (k + 1) = ePre m a E v k ++ cb ∧ cb.size = (nodeRec (D m a) E).sszSize ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (ePre m a E v k).size + cb.size) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u' ∧
      slotAt (cm u') (slA e).toNat = elemSlot (descriptorAt m a.desc) E v k ∧
      HoldsU64 (cm u') a.cursor (out m a + (ePre m a E v k).size) ∧
      DWalk e.base e.sha 0 (cE e bl796 u' E m a).state f evs' ∧ entry (cm u') (cA m a e E) ∧
      Adm (cE e bl796 u' E m a) (cm u') (cA m a e E) ∧ encMeasure (cm u') (cA m a e E) < encMeasure m a)
    (fun u1 c1 at1 => by
      have pc1 : u1.pc = e.base + BitVec.ofNat 64 4428 := at1.pc
      have hsl := slot_ser he A at1.mem
      rw [inv.x27] at hsl
      have hsl' : slotAt (fun p => u1.mem.read8 p) (slA e).toNat = elemSlot (descriptorAt m a.desc) E v k := by
        rw [hsl, toNat_ofNat_lt (by omega)]; rfl
      have cu1 := cur_ser he A at1.mem inv.cur
      obtain ⟨f, evs1, cb, sg, cf, cr, _, _, hcb, hw, _, cur', _, _, walk, Cent, adm, hlt1⟩ :=
        call_x (o := 4428) (j := E) (t := elemSlot (descriptorAt m a.desc) E v k) (pre := ePre m a E v k)
          he A (ihyp_all m a) c1 pc1 (by decide) i4428 (by rw [pc1]; exact tgt_bl _ 4428 _ (by decide))
          (by rw [at1.x0, inv.at_.x19]) at1.x1 at1.x2 (by rw [at1.x3, inv.at_.x21]) hsl' cu1 hpre
      have hcs : cb.size = (nodeRec (D m a) E).sszSize := by
        obtain ⟨en, hen⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ E hE
        have := Ssz.Proofs.Reference.CallSite.EncodeChild.fixed_size (allValid he) he.1.1.2.2.2.2.2.2.2.2.2.2.2.1
          hen (by rw [← Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]; exact hs) hcb
        rw [this, ← Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]
      exact ⟨f, evs1, sg, cf, cr, cb, by omega, by rw [ePre_succ, hw], hcs, cur', c1, hsl', cu1, walk, Cent, adm,
        hlt1⟩)
  obtain ⟨cb, _, hpre1, hcs, cur1, c1, sl1, cu1, w1, en1, ad1, lt1⟩ := Q
  have kp : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → t'.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j hj => cs.kept j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  refine ⟨u', f, evs', t', ⟨inv.at_.ext sg ct' kp, cs.pc, ?_, ?_, ?_, ?_, by omega⟩, ats.pc, c1.sp, c1, sl1, cu1,
    hpre, w1, en1, ad1, lt1, by rw [hpre1, ByteArray.size_append, hcs]⟩
  · rw [cs.kept _ (keptR_of (by decide)) (by decide) (by decide), inv.x25]
  · rw [cs.x26, inv.x26, show c - k = (c - (k + 1)) + 1 by omega, ← ofNat_add, BitVec.add_sub_cancel]
  · rw [cs.x27, inv.x27, vM', ofNat_add, Nat.succ_mul, Nat.add_assoc]
  · rw [tm, hpre1, ByteArray.size_append, ← Nat.add_assoc]; exact cur1

end

end Ssz.ARM64.ssz_encode_value
