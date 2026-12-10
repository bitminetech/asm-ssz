import SszProofs.ARM64.ssz_encode_value.PVar5
import SszProofs.ARM64.ssz_encode_value.ContOffset
import SszProofs.ARM64.ssz_encode_value.ChildRefusal
import SszProofs.ARM64.ssz_encode_value.CallAny
import SszProofs.ARM64.ssz_encode_value.RefusalSpec

/-! The variable-element loop's offset and callee refusals. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (HoldsU64)
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestSlot nestStep nestBefore EncCall ParentCall child_walk)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem nB_le {m : Bytes} {a : Args} (he : entry m a) {E c v k : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hk : k ≤ c) :
    (nB m a E c v k).size ≤ encodedLength m a := by
  rw [len_eq he, wb_var hb hs]
  unfold nB nestBefore
  let f := nestStep m (cw m a) E v ByteArray.empty.size
  have inc : ∀ o i, o.size ≤ (f o i).size := fun o i =>
    Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
      (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)
  have h := Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono f inc ((List.range c).drop k)
    (((List.range c).take k).foldl f (.empty ++ Ssz.Reference.holeBytes (4 * c)))
  rwa [← List.foldl_append, List.take_append_drop, List.take_range, Nat.min_eq_left hk] at h

def elementTestTrace (e : Env) : List Event :=
  [pev e.base 5716 (T0 e).sp, pev e.base 5720 (T0 e).sp]

theorem var_active {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {E c v k : Nat} (hc64 : c < 2 ^ 64) {u : State} {evs : List Event}
    (inv : VInv e m a E c v k u evs) (hk : k < c) :
    ∃ t, At e m a t (evs ++ elementTestTrace e) ∧
      t.pc = e.base + BitVec.ofNat 64 5724 ∧ t.mem = u.mem ∧
      (∀ j, t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, t1⟩ := var_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x24, toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have g1 : GoodE e m a (elementTestTrace e) := by
    apply good_of_own
    simp only [elementTestTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev (low0' he A), ok_pev (low0' he A)⟩
  exact ⟨u1, inv.at_.ext s1 c1 g1 (fun j _ => t1.regs j), t1.pc, t1.mem, t1.regs⟩

theorem var_offset_refusal {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {E c v k : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64) {u : State} {evs : List Event}
    (inv : VInv e m a E c v k u evs) (hk : k < c) (big : 2 ^ 32 ≤ (nB m a E c v k).size) :
    ∃ f L, Refused e m a f L := by
  obtain ⟨t, at1, pc, mem, regs⟩ := var_active he A hc64 inv hk
  have size_le := nB_le he hb hs (Nat.le_of_lt hk)
  have fit : (nB m a E c v k).size < 2 ^ 64 := by have := out_fits he; omega
  have cur : t.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (nB m a E c v k).size) := by
    rw [mem]; exact rd_cur inv.cur
  have delta : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - t.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [regs, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨f, seg, ctx, pc', mem', status, same⟩ :=
    offset_refusal (ret := ret e) elementOffsetSite at1.ctx pc at1.x21 (curS he A)
      cur (by rw [delta]; exact shr32_overflow big fit)
  refine ⟨f, _, ⟨at1.ext seg ctx (offset_events_good A he _) (fun j hj => same j
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)), pc', status, ?_, ?_⟩⟩
  · rw [mem', mem, ← sp_T0]; exact inv.saved
  · have bound := inv.len
    have scale := Nat.mul_le_mul_left (256 * encMeasure m a) size_le
    simp only [offsetRefusalTrace, elementTestTrace, List.length_append, List.length_cons, List.length_nil]
    unfold stepBound
    have eq : 128 * (2 * encMeasure m a * encodedLength m a + 1) =
      128 + 256 * encMeasure m a * encodedLength m a := by ring
    rw [eq]
    omega

theorem var_child_refusal {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (ih : IHyp m a) {E c v k : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64) {u : State} {evs : List Event}
    (inv : VInv e m a E c v k u evs) (hk : k < c) (fitOffset : (nB m a E c v k).size < 2 ^ 32)
    (badChild : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m E (nestSlot m v k) = .ok bytes) :
    ∃ f L, Refused e m a f L := by
  obtain ⟨u1, at1, pc1, m1, regs1⟩ := var_active he A hc64 inv hk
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
  have low := low0' he A
  have cur1 : HoldsU64 (fun p => u1.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size) := by
    rw [m1]; exact inv.cur
  have delta : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - u1.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [regs1, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨u2, s2, c2, pc2, m2, regs2⟩ := var_off (ret := ret e) (wr := 0#64)
    at1.ctx pc1 rfl rfl rfl at1.x21 at1.x19 (curS he A) (by rw [← w0]; exact wr_T0 he A)
    (rd_cur cur1) (by rw [delta]; exact shr32_ofNat fitOffset) (fun h => False.elim (h rfl))
  rw [if_pos rfl] at m2
  have g2 : GoodE e m a (offTr e.base (T0 e).sp (Xc a) (Kc a) (u1.readReg64 (.gpr 28#5))
      (u1.readReg64 (.gpr 24#5)) 0#64) := by
    apply good_of_own
    simp only [offTr, if_true, List.append_nil, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd low (fun p hp => Or.inr (cur_w he p hp)), ok_pev low, ok_pev low, ok_pev low,
      ok_rd low (ctxw_fp he), ok_pev low⟩
  have at2 := at1.ext s2 c2 g2 (fun j hj => regs2 j
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide))
  obtain ⟨u3, s3, c3, args⟩ := ser_args (ret := ret e) serCode836 c2 pc2 (slotW0 he A)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have kept3 (j : BitVec 5) (hj : j = 19#5 ∨ j = 20#5 ∨ j = 21#5) : KeptR j := by
    rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide)
  have r3 (j : BitVec 5) (hj : j = 19#5 ∨ j = 20#5 ∨ j = 21#5) :
      u3.readReg64 (.gpr j) = u2.readReg64 (.gpr j) :=
    args.other j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
  have at3 := at2.ext s3 c3 (good_of_own (serTr_ok he A 5752)) r3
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
  obtain ⟨f, inner, cb, ok, call, cf, cr, gCall, callLen, refChild, _, room, status, _, unch, _⟩ :=
    call_any_x he A ih c3 pc3 (by decide) i5784 (by rw [pc3]; exact tgt_bl _ 5784 _ (by decide))
      (by rw [args.x0, at2.x19]) (by rw [args.x1, r25]) args.x2 (by rw [args.x3, at2.x21])
      (by rw [sl, toNat_ofNat_lt fit]; rfl) cur3 hcall
  cases ok with
  | true => exact False.elim (badChild ⟨cb, refChild.1⟩)
  | false =>
    have atf := at3.ext call cf gCall (fun j hj => cr.kept j (kept3 j hj))
    have save2 : SavedOut e m a u2.mem := by rw [m2, m1]; exact inv.saved
    have savef : SavedOut e m a f.mem := by
      refine saved_after A he (saved_after_child save2 args.mem) ?_
      intro p hn hs'
      exact unch p (fun hp => hn (Or.inl hp)) (fun hp => noWrite hp.1) hs'
    apply child_refusal he A atf cr.pc (by decide) i5788 (by decide) status
    · rw [← sp_T0]; exact savef
    · have bound := inv.len
      have scale := Nat.mul_le_mul_left (256 * encMeasure m a) room
      rw [nP_size hk] at scale
      have mul := Nat.mul_le_mul_right cb.size (Nat.sub_le (encMeasure m a) 1)
      have gap : 160 ≤ 160 * (c - k) := by omega
      simp only [elementTestTrace, offTr, if_true, serTr,
        List.length_append, List.length_cons, List.length_nil, List.append_nil]
      unfold stepBound
      have e1 : 128 * (2 * encMeasure m a * encodedLength m a + 1) =
          128 + 256 * (encMeasure m a * encodedLength m a) := by ring
      have e2 : 128 * (2 * (encMeasure m a - 1) * cb.size + 1) =
          128 + 256 * ((encMeasure m a - 1) * cb.size) := by ring
      rw [e1]
      rw [e2] at callLen
      have accum : 256 * (encMeasure m a * (nB m a E c v k).size) + 256 * (encMeasure m a * cb.size) ≤
          256 * (encMeasure m a * encodedLength m a) := by
        simpa only [Nat.mul_assoc, Nat.mul_add] using scale
      rw [Nat.mul_assoc] at bound
      clear e1 e2 scale room
      omega

theorem var_prefix {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a) (ih : IHyp m a)
    {E c v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64) {u : State} {evs : List Event}
    (inv : VInv e m a E c v 0 u evs) :
    ∀ k, k ≤ c → (∀ j, j < k → ElemAccepted m a E c v j) →
      ∃ f L, VInv e m a E c v k f L
  | 0, _, _ => ⟨u, evs, inv⟩
  | k + 1, hk, good => by
    obtain ⟨t, L, next⟩ := var_prefix he A ih hb hs hc64 inv k (by omega) (fun j hj => good j (by omega))
    exact var_step_accepted he A ih hb hs hc64 next (by omega) (good _ (by omega))

theorem var_refused {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (ih : IHyp m a) (refuses : ¬Accepted m a) {E c v : Nat} {s : State} {tr : List Event} (at_ : At e m a s tr)
    (pc : s.pc = e.base + BitVec.ofNat 64 5700)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (mem : s.mem = M1 e m a) (len : tr.length ≤ 50) : ∃ f L, Refused e m a f L := by
  classical
  let bad (k : Nat) := k < c ∧ ¬ElemAccepted m a E c v k
  have exists_bad : ∃ k, bad k := by
    by_contra allGood
    apply refuses
    apply accepted_var_elems he hb hs
    intro k hk
    by_contra h
    exact allGood ⟨k, hk, h⟩
  let k := Nat.find exists_bad
  obtain ⟨hk, fails⟩ : bad k := Nat.find_spec exists_bad
  have earlier (j : Nat) (hj : j < k) : ElemAccepted m a E c v j := by
    by_contra h
    exact Nat.find_min exists_bad hj ⟨by omega, h⟩
  obtain ⟨u, evs, init⟩ := var_ready he A at_ pc x25 x26 x27 hb hs hc64 mem len
  obtain ⟨t, L, state⟩ := var_prefix he A ih hb hs hc64 init k (by omega) earlier
  by_cases fit : (nB m a E c v k).size < 2 ^ 32
  · exact var_child_refusal he A ih hb hs hc64 state hk fit (fun good => fails ⟨fit, good⟩)
  · exact var_offset_refusal he A hb hs hc64 state hk (by omega)

end Ssz.ARM64.ssz_encode_value
