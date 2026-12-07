import SszProofs.ARM64.ssz_encode_value.PComp

/-!
One element of label 65 (`comp_step`), the loop (`comp_all`) and its exit (`comp_jc`,
which proves `JComp`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes HoldsU64 SlotRef slotAt descriptorAt kindBoolean formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem comp_step (he : EntryK m a) (A : Adm e m a) (ih : IHyp m a) {E c v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) E).kind ≤ kindBoolean) (hc64 : c < 2 ^ 64)
    (inv : CInv e m a E c v k u evs) (hk : k < c) :
    ∃ u' evs', CInv e m a E c v (k + 1) u' evs' := by
  have l := low0' he A
  have hE := elem_lt he.entry hb
  obtain ⟨hlt, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp_in he.1.1.1 (slotValid he.entry)
    hb hs hbk hk
  have hlt' : v + k * (nodeRec (D m a) E).memSize + (nodeRec (D m a) E).memSize < 2 ^ 64 := hlt
  obtain ⟨okM, vM, fM⟩ := efld he.entry A hE 32 (by omega)
  have vM' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 32#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).memSize := by rw [vM]; rfl
  have nz : u.readReg64 (.gpr 26#5) ≠ 0#64 := by rw [inv.x26]; exact lt64 _ (by omega) 0 (by omega) (by decide)
  have hpre := Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemFixed
    (child := cw m a) (out := ByteArray.empty) hb hs hbk hk
  obtain ⟨u', f, evs', t', sg, ct', Q, ats, tm, cs⟩ := comp_iter (ret := ret e) inv.at_.ctx inv.pc (slotW0 he.entry A)
    rfl rfl rfl rfl rfl rfl rfl rfl inv.x25 okM nz
    (Q := fun u' f evs' => ∃ cb : ByteArray, GoodE e m a (mkEvent e.sha (.bl bl796) u' :: evs') ∧
      evs'.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧ 1 ≤ cb.size ∧
      ePre m a E v (k + 1) = ePre m a E v k ++ cb ∧
      (ePre m a E v k).size + cb.size ≤ encodedLength m a ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + (ePre m a E v k).size + cb.size) ∧
      (writes m a = true → HoldsBytes (fun p => f.mem.read8 p) (out m a) (ePre m a E v k ++ cb)))
    (fun u1 c1 at1 => by
      have pc1 : u1.pc = e.base + BitVec.ofNat 64 4428 := at1.pc
      have hsl := slot_ser he.entry A at1.mem
      rw [inv.x27] at hsl
      obtain ⟨f, evs1, cb, sg, cf, cr, g, st, hcb, hw, hroom, cur', bytes', unch⟩ :=
        call_at (o := 4428) (j := E) (t := elemSlot (descriptorAt m a.desc) E v k) (pre := ePre m a E v k)
          he A ih c1 pc1 (by decide) i4428 (by rw [pc1]; exact tgt_bl _ 4428 _ (by decide))
          (by rw [at1.x0, inv.at_.x19]) at1.x1 at1.x2 (by rw [at1.x3, inv.at_.x21])
          (by rw [hsl, toNat_ofNat_lt (by omega)]; rfl) (cur_ser he.entry A at1.mem inv.cur) hpre
            (child_accept he hpre (Or.inr he.ok))
      have hcs : cb.size = (nodeRec (D m a) E).sszSize := by
        obtain ⟨en, hen⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ E hE
        have := fixed_cb_size he.entry rfl hpre hcb hen
          (by rw [← Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]; exact hs)
        rw [this, ← Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]
      refine ⟨f, evs1, sg, cf, cr, cb, g, st, by omega, by rw [ePre_succ, hw], hroom, cur', fun hwr => ?_⟩
      apply holds_append
      · exact old_bytes he.entry A at1.mem hroom hwr unch (inv.out hwr)
      · exact bytes' hwr)
  obtain ⟨cb, g1, st1, cb1, hpre1, hroom1, cur1, out1⟩ := Q
  have gm : GoodE e m a ([pev e.base 4392 (T0 e).sp] ++ serTr e.base 4396 (T0 e).sp ++
      (mkEvent e.sha (.bl bl796) u' :: evs') ++
      [pev e.base 4432 (T0 e).sp, aev e.base 4436 (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr E) + 32#64),
        pev e.base 4440 (T0 e).sp, pev e.base 4444 (T0 e).sp, pev e.base 4448 (T0 e).sp]) := by
    refine ((Good.append ?_ ?_).append g1).append ?_
    · apply good_of_own; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]; exact ok_pev l
    · exact good_of_own (serTr_ok he.entry A 4396)
    · apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_rd l fM, ok_pev l, ok_pev l, ok_pev l⟩
  have kp : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → t'.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j hj => cs.kept j (by rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide))
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  refine ⟨t', _, ⟨inv.at_.ext sg ct' gm kp, cs.pc, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩⟩
  · rw [cs.kept _ (keptR_of (by decide)) (by decide) (by decide), inv.x25]
  · rw [cs.x26, inv.x26, show c - k = (c - (k + 1)) + 1 by omega, ← ofNat_add, BitVec.add_sub_cancel]
  · rw [cs.x27, inv.x27, vM', ofNat_add, Nat.succ_mul, Nat.add_assoc]
  · rw [tm, hpre1, ByteArray.size_append, ← Nat.add_assoc]; exact cur1
  · intro hwr; rw [tm, hpre1]; exact out1 hwr
  · have hL := lv_pos he.entry
    have e1 : (encMeasure m a - 1) * cb.size + cb.size = encMeasure m a * cb.size := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
    have e2 : encMeasure m a * (ePre m a E v k ++ cb).size =
        encMeasure m a * (ePre m a E v k).size + encMeasure m a * cb.size := by
      rw [ByteArray.size_append, Nat.mul_add]
    have hl0 := inv.len
    rw [hpre1]
    simp only [serTr, List.length_append, List.length_cons, List.length_nil]
    have m1 : 256 * encMeasure m a * (ePre m a E v k ++ cb).size =
        256 * (encMeasure m a * (ePre m a E v k ++ cb).size) := Nat.mul_assoc _ _ _
    have m2 : 256 * encMeasure m a * (ePre m a E v k).size = 256 * (encMeasure m a * (ePre m a E v k).size) :=
      Nat.mul_assoc _ _ _
    have m3 : 2 * (encMeasure m a - 1) * cb.size = 2 * ((encMeasure m a - 1) * cb.size) := Nat.mul_assoc _ _ _
    omega

end

end Ssz.ARM64.ssz_encode_value
