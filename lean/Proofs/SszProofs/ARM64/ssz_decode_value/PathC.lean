import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.PathG

/-!
Group (c), label 20 (1772 to 1868): a fixed-size vector in place. The scope check
(`SCOPE`), the element node (X26), the count (X27) and the entry address (X28), then the
loop at 1804: one self call per entry (`DE_CHILD` 1812 to 1848), a refusal to 280, the
next entry; at the end label 288.

- `c_step`: the walk of the call (`decFixedEntries` over the entries).
- `CInv k`: the state at 1804 after `k` entries.
- `c_iter`: one entry (1804 to 1868). `c_loop`: the loop to `Done`. `c_head`: 1772 to
  1800. `path_c_of`: `PathC stB` from `ErrNZ` and `CallStores`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At SlotRef TypeNode)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk of a fixed-size vector in place, on plain values. -/
theorem c_step (D : Ssz.Layout.Descriptor) (m : Bytes) (c : DecChild) (en i : Nat) (s : SlotRef) (sc : Nat)
    (st : DState) (hpl : s.form = Ssz.Layout.formPlace) (hs : (nodeRec D i).sszSize ≠ 0)
    (hk9 : (nodeRec D i).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nodeRec D i).kind = Ssz.Layout.kindVector) :
    decStep D m c en i s sc st = decFinish s
      (if sc ≠ (nodeRec D i).sszSize then .error Ssz.Status.SCOPE
        else decFixedEntries c (nodeRec D i).element (nodeRec D i).length s.p
          (nodeRec D (nodeRec D i).element).memSize s.b (nodeRec D (nodeRec D i).element).sszSize st) := by
  unfold decStep
  simp only [hpl, ne_eq, not_true_eq_false, if_false, hs, not_false_eq_true, if_true, hk9, hk7]
  rw [if_neg (show ¬Ssz.Layout.kindVector = Ssz.Layout.kindContainer by decide)]

/-- A refusal of an entry is the refusal of the whole loop. -/
theorem fixed_err_up (c : DecChild) (en a stride b esz : Nat) (st : DState) (x : Nat) :
    ∀ d k, decFixedEntries c en k a stride b esz st = .error x →
      decFixedEntries c en (k + d) a stride b esz st = .error x
  | 0, _, h => h
  | d + 1, k, h => by
    rw [← Nat.add_assoc, Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, fixed_err_up c en a stride b esz st x d k h]
    rfl

/-- The element of the call's node. -/
abbrev el (m : Bytes) (a : Args) : TypeNode := nodeRec (D m a) (nd m a).element

/-- The state at 1804 after `k` entries. -/
structure CInv (e : Env) (m : Bytes) (a : Args) (k : Nat) (u : State) (evs : List Event) (stk : DState) :
    Prop where
  core : Core e m a u evs
  len : evs.length ≤ 72 + k * (17 + 2 ^ (72 * rank m a))
  pc : u.pc = e.base + BitVec.ofNat 64 1804
  kle : k ≤ (nd m a).length
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((nd m a).length - k)
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((slotRef m a).p + k * (el m a).memSize)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
    (el m a).sszSize (st0 m a) = .ok stk

/-- The DE_CHILD words of label 20. -/
theorem dc1812 : DeCode 1812 28#5 23#5 0#16 24#5 26#5 :=
  ⟨i1812, i1816, i1820, i1824, i1828, i1832, i1836, i1840, i1844⟩

theorem c_rr (t : State) (r : Reg) : t.readReg .W64 r = t.readReg64 r := rfl

/-- The facts of the vector the loop needs. -/
structure CFacts (m : Bytes) (a : Args) : Prop where
  hpl : (slotRef m a).form = Ssz.Layout.formPlace
  hs : (nd m a).sszSize ≠ 0
  hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer
  hk7 : (nd m a).kind = Ssz.Layout.kindVector
  hsc : scope m a = (nd m a).sszSize
  hel : (nd m a).element < (D m a).nodesCount
  fit : (slotRef m a).p + (nd m a).length * (el m a).memSize ≤ 2 ^ 64
  lenlt : (nd m a).length < 2 ^ 62
  ess : (el m a).sszSize < 2 ^ 62

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The step bound covers the whole loop. -/
theorem c_budget (F : CFacts m a) {k : Nat} (hk : k ≤ (nd m a).length) :
    72 + k * (17 + 2 ^ (72 * rank m a)) + 40 ≤ stB m a := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  have h1 : k * (17 + 2 ^ (72 * rank m a)) ≤ 2 ^ 62 * (17 + 2 ^ (72 * rank m a)) :=
    Nat.mul_le_mul_right _ (by have := F.lenlt; omega)
  generalize 2 ^ (72 * rank m a) = X at *
  have e62 : (2 : Nat) ^ 62 = 4611686018427387904 := by norm_num
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by norm_num
  rw [e62, Nat.mul_add 4611686018427387904] at h1
  rw [e72] at hst
  generalize k * (17 + X) = KX at *
  omega

/-- The walk of the call refuses when entry `k` refuses. -/
theorem c_err (F : CFacts m a) {k : Nat} {stk : DState} {c : Nat} (hkl : k < (nd m a).length)
    (hw : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok stk)
    (hk : kid m a (nd m a).element ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b, Ssz.Layout.formPlace⟩
      (el m a).sszSize stk = .error c) : wv m a = .error c := by
  rw [wv_eq, c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun h => h F.hsc)]
  have h1 : decFixedEntries (kid m a) (nd m a).element (k + 1) (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .error c := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, hw]; exact hk
  have h2 := fixed_err_up _ _ _ _ _ _ _ _ ((nd m a).length - (k + 1)) (k + 1) h1
  rw [show k + 1 + ((nd m a).length - (k + 1)) = (nd m a).length by omega] at h2
  rw [h2]; rfl

/-- One entry: 1804 to 1868, back to 1804 with `CInv (k + 1)`, or a refusal. -/
theorem c_iter (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (F : CFacts m a) {k : Nat} {u : State} {evs : List Event} {stk : DState} (I : CInv e m a k u evs stk)
    (hkl : k < (nd m a).length)
    (next : ∀ u' evs' stk', CInv e m a (k + 1) u' evs' stk' → Done e m a stB) : Done e m a stB := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  -- 1804: cbz x27 falls through
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i1804
    (by have := F.lenlt; rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 1804) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  -- 1808: x24 = the element's ssz_size
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 1808
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i1808 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  have k2 : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (el m a).sszSize := by rw [r2.val, v]; rfl
  -- 1812 to 1852: DE_CHILD and the call
  have hpk : (slotRef m a).p + k * (el m a).memSize < 2 ^ 64 := by
    have h1 : (k + 1) * (el m a).memSize ≤ (nd m a).length * (el m a).memSize := Nat.mul_le_mul_right _ (by omega)
    have h2 : (slotRef m a).p < 2 ^ 64 := u64_lt m _
    rw [Nat.add_mul, Nat.one_mul] at h1
    rcases Nat.eq_zero_or_pos (el m a).memSize with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero]; exact h2
    · have := F.fit; omega
  have hpos : stk.pos < 2 ^ 64 := by rw [← I.cur.pos]; exact u64_lt _ _
  have hnext : stk.next < 2 ^ 64 := by rw [← I.cur.next]; exact u64_lt _ _
  obtain ⟨g3, evs3, core3, pc3, len3, kept3, _, res3⟩ :=
    de_call (j := (nd m a).element)
      (t := ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b, Ssz.Layout.formPlace⟩)
      (sc := (el m a).sszSize) (st' := stk) en cs he A ih core2 dc1812 r2.pc (by decide) (by decide) i1848
      (by decide) (by decide) (by decide) (by decide)
      (by rw [k2 _ (by decide)]; exact I.x28) (by rw [k2 _ (by decide)]; exact I.x23)
      (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x24
      (by rw [k2 _ (by decide)]; exact I.x26) hpk (u64_lt m _) (show Ssz.Layout.formPlace < 2 ^ 64 by decide) (by have := F.ess; omega)
      (g_cur I.cur (by rw [r2.mem, j1.mem])) I.si hpos hnext
      (DecCall.vec F.hpl F.hs F.hk9 F.hk7 F.hsc k hkl stk I.walk)
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [kept3 j h1 h2, k2 j h3]
  revert res3
  cases hk : kid m a (nd m a).element ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b,
      Ssz.Layout.formPlace⟩ (el m a).sszSize stk with
  | error c =>
    intro res3
    obtain ⟨h0, hc⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 3504) core3.ctx pc3 (by decide) i1852 (by decide)
      (by rw [c_rr]; intro hz; apply hc; rw [← h0]; show (g3.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core4 := core3.ext q4 c4 (good_pev1 A 1852) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    have hl := I.len
    have hb := c_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    exact done_here (c := c) core4 j4.pc (by rw [x, j4.regs]; exact h0) (c_err F hkl I.walk hk)
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega)
  | ok st'' =>
    intro res3
    obtain ⟨h0, cur3, si3⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core3.ctx pc3 (by decide) i1852 (by rw [c_rr]; exact h0)
    have core4 := core3.ext q4 c4 (good_pev1 A 1852) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    -- 1856: x10 = the element's mem_size
    obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
    have ok5 := rdok he A nf5 nr5
    have v5 := rd_val0 A nf5 nr5
    have g5 := good_rd A nf5 nr5 1856
    rw [← ofNat_add] at ok5 v5 g5
    obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i1856 (by decide) (by decide)
      (by rw [j4.regs, kk _ (by decide) (by decide) (by decide)]; exact I.x26) ok5
    have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r5.mem])
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (el m a).memSize := by rw [r5.val, v5]; rfl
    -- 1860: x28 += mem_size
    obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i1860 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 1860)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    -- 1864: x27 -= 1
    obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i1864 (by decide) (by decide)
    have core7 := core6.ext q7 c7 (good_pev1 A 1864)
      (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
    -- 1868: b 1804
    obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 1804) c7 r7.pc (by decide) i1868 (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 1868) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    have m8 : u8.mem = g3.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
    have y28 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((slotRef m a).p + k * (el m a).memSize) := by
      rw [r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x28]
    have y27 : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((nd m a).length - k) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x27]
    refine next u8 _ st'' ⟨core8, ?_, j8.pc, by omega, ?_, ?_, ?_, ?_, g_cur cur3 m8, si3, ?_⟩
    · have hl := I.len
      simp only [List.length_append, List.length_cons, List.length_nil] at hl len3 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hl ⊢
      omega
    · rw [j8.regs, r7.val, y27]
      have hl := F.lenlt
      rw [show ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        g_sub_ofN (by omega) (by omega)]
      congr 1
    · rw [j8.regs, r7.other _ (by decide), r6.val, y28, x10, ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x26
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x23
    · rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I.walk]; exact hk

/-- The end of the loop: 1804 to label 288. -/
theorem c_exit (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a) (F : CFacts m a)
    {u : State} {evs : List Event} {stk : DState} (I : CInv e m a (nd m a).length u evs stk) : Done e m a stB := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 3344) I.core.ctx I.pc (by decide) i1804 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 1804) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  have hb := c_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u1 _ stk core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j1.pc ?_
    (g_cur I.cur j1.mem)
  rw [c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun h => h F.hsc), I.walk]

/-- The loop from 1804 to `Done`. -/
theorem c_loop (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) (F : CFacts m a) :
    ∀ n k u evs stk, (nd m a).length - k = n → CInv e m a k u evs stk → Done e m a stB
  | 0, k, u, evs, stk, hn, I => by
    have hk : k = (nd m a).length := by have := I.kle; omega
    subst hk
    exact c_exit he A j288 F I
  | n + 1, k, u, evs, stk, hn, I =>
    c_iter en cs he A ih F I (by omega) fun u' evs' stk' I' =>
      c_loop en cs he A ih j288 F n (k + 1) u' evs' stk' (by omega) I'

end

/-- The address of node `j`, as the `NODE` macro computes it. -/
theorem c_naddr (m : Bytes) (a : Args) (j : Nat) :
    BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) + BitVec.ofNat 64 j * (72#16).zeroExtend 64 =
      BitVec.ofNat 64 ((D m a).nodeAddr j) := by
  unfold Ssz.Layout.Descriptor.nodeAddr
  rw [show ((72#16).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add]
  congr 1
  unfold Ssz.Layout.nodeStride; omega

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The facts of the vector from the entry. -/
theorem c_facts (he : entry m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs : (nd m a).sszSize ≠ 0)
    (hk7 : (nd m a).kind = Ssz.Layout.kindVector) (hsc : scope m a = (nd m a).sszSize) : CFacts m a := by
  have hi := (node_of he).1
  obtain ⟨_, hN, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi
  have hel := (Ssz.Proofs.Reference.DecodeEntry2.elem_order hN hn (Or.inl hk7)).2
  have hvm := Ssz.Proofs.Reference.DecodeEntry2.vector_mem hN _ _ hn hk7 hs
  have hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer := by rw [hk7]; decide
  obtain ⟨b1, b2, _⟩ := (nodeBounds_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.nodeBounds_of_entry m a he)
  have hnE := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hel
  have hnodeOf := Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq m a hi
  refine ⟨hpl, hs, hk9, hk7, hsc, hel, ?_, b2 _ _ hn hk7, b1 _ _ hnE⟩
  rw [← hvm]
  cases hw : writes m a with
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
    obtain ⟨hf, _, _⟩ := (writeRegion_iff m a).mp wr hw
    rw [if_pos hpl] at hf
    obtain ⟨hf1, _⟩ := hf
    unfold Ssz.Layout.Fits inPlace at hf1
    rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a hi] at hf1
    rw [if_pos hs] at hf1
    exact hf1
  | false =>
    have hmo := (measureOk_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.measureOk_of_entry m a he) hw
    obtain ⟨h1, _⟩ := hmo
    rw [hnodeOf] at h1
    have := h1 hs
    omega

/-- 1772 to 1800: the scope check, the element node, the count, the first entry. -/
theorem path_c_of (en : ErrNZ) (cs : CallStores) : PathC stB := by
  intro e m a he adm ih j288 u evs core hl pc hpl hs hk7 pr x10 cur
  have A : Adm e m a := adm
  have ssl : (nd m a).sszSize < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  have scl : scope m a < 2 ^ 64 := u64_lt m _
  -- 1772, 1776: the scope
  obtain ⟨u1, q1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i1772
  have core1 := core.ext q1 c1 (good_pev1 A 1772) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hsc : scope m a = (nd m a).sszSize
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1776
      (by rw [f1.pstate, ne_iff', pr.x25, x10, hsc]; simp)
    have core2 := core1.ext q2 c2 (good_pev1 A 1776) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have k2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    have F := c_facts he hpl hs hk7 hsc
    -- 1780: x11 = element
    obtain ⟨ok3, val3, g3⟩ := node_word he A (c := 16) (by omega) 1780
    obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 j2.pc (by decide) i1780 (by decide) (by decide)
      (by rw [k2]; exact core.x20) ok3
    have core3 := core2.ext q3 c3 g3 (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r3.mem])
    have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (nd m a).element := by
      rw [r3.val, val3, nd, (node_of he).2.2]; rfl
    -- 1784: x16 = the nodes table
    have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
    have rc : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
      Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
    have ok4 := rdok he A (x := a.ctx + 0) (by omega) rc
    have v4 := rd_val0 A (x := a.ctx + 0) (by omega) rc
    have g4 := good_rd A (x := a.ctx + 0) (by omega) rc 1784
    rw [← ofNat_add] at ok4 v4 g4
    obtain ⟨u4, q4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i1784 (by decide) (by decide)
      (by rw [r3.other 19#5 (by decide), k2]; exact core.x19) ok4
    have core4 := core3.ext q4 c4 g4 (fun j hj => r4.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r4.mem])
    have v16 : u4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) := by
      rw [r4.val, v4]
      have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset :=
        he.1.2.2.2.1
      unfold Ssz.Layout.ctxNodes at h2
      rw [Nat.add_zero, h2]; rfl
    -- 1788, 1792: x26 = the element node
    obtain ⟨u5, q5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i1788 (by decide) (by decide)
    have core5 := core4.ext q5 c5 (good_pev1 A 1788)
      (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
    obtain ⟨u6, q6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i1792 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 1792)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    have v26 : u6.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
      rw [r6.val, r5.other 16#5 (by decide), v16, r5.other 11#5 (by decide), r4.other 11#5 (by decide), v11, r5.val]
      exact c_naddr m a _
    -- 1796: x27 = length
    obtain ⟨ok7, val7, g7⟩ := node_word he A (c := 8) (by omega) 1796
    obtain ⟨u7, q7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i1796 (by decide) (by decide)
      (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), k2]
          exact core.x20) ok7
    have core7 := core6.ext q7 c7 g7 (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r7.mem])
    have v27 : u7.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nd m a).length := by
      rw [r7.val, val7, nd, (node_of he).2.2]; rfl
    -- 1800: x28 = p
    obtain ⟨u8, q8, c8, r8⟩ := step_mov (ret := ret e) c7 r7.pc (by decide) i1800 (by decide) (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 1800)
      (fun j hj => r8.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
    have kk : ∀ j : BitVec 5, j.toNat < 10 ∨ (17 < j.toNat ∧ j.toNat < 26) →
        u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
      intro j hj
      have n11 : j ≠ 11#5 := by intro h; subst h; simp at hj
      have n16 : j ≠ 16#5 := by intro h; subst h; simp at hj
      have n17 : j ≠ 17#5 := by intro h; subst h; simp at hj
      have n26 : j ≠ 26#5 := by intro h; subst h; simp at hj
      have n27 : j ≠ 27#5 := by intro h; subst h; simp at hj
      rw [r7.other _ n27, r6.other _ n26, r5.other _ n17, r4.other _ n16, r3.other _ n11, k2]
    have m8 : u8.mem = u.mem := by
      rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem]
    refine c_loop en cs he A ih j288 F _ 0 u8 _ (st0 m a) rfl ⟨core8, ?_, r8.pc, Nat.zero_le _, ?_, ?_, ?_, ?_,
      g_cur cur m8, storesIn_nil m a _ _, rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [r8.other _ (by decide), v27, Nat.sub_zero]
    · rw [r8.val, kk _ (by decide), Nat.zero_mul, Nat.add_zero]; exact pr.x22
    · rw [r8.other _ (by decide), r7.other _ (by decide), v26]
    · rw [r8.other _ (by decide), kk _ (by decide)]; exact pr.x23
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 3388) c1 f1.pc (by decide) i1776 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x25, x10]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hsc ((ofNat_eq_iff scl ssl).mp h))
    have core2 := core1.ext q2 c2 (good_pev1 A 1776) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer := by rw [hk7]; decide
    have hX := stB_big m a
    refine done_err A core2 j2.pc (o := 3388) (c := 2) (by decide) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wv_eq, c_step _ _ _ _ _ _ _ _ hpl hs hk9 hk7, if_pos hsc]
    rfl

end

end Ssz.ARM64.ssz_decode_value
