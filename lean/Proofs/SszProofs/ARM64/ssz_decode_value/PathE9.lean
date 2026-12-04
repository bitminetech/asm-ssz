import SszProofs.ARM64.ssz_decode_value.PathE8
import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.PathG
import SszProofs.ARM64.ssz_decode_value.PathF4

/-!
Group (e), reference facts for the two loops of labels 52 and 68.

- `partBase : PartBase`: from the entry (`slot.b ≤ slot.p` and `slot.p + 16 ≤ next`).
- `pe_wv_ok`: in write mode the walk of the call accepts.
- `kid_prefix`, `fold_prefix`: a child walk and a fold of child walks keep the stores made
  before as a prefix of their own.
- `pe_final_mem`: in write mode a store of a state that the rest of the walk extends lies
  below 2^64 and in the value region.
- `pe_elems_fixed`: the walk of a part of fixed-size elements after the checks is
  `decFixedEntries` from `elemStart`; `pe_fixed_err`: a refusal of one entry is the refusal of
  the call; `pe_fixed_next`: the entries keep `cursor.next`; `pe_start_lt`: `cursor.next` past
  the entries is below 2^64.
- `pe_round8`: `ROUND8` on a number below 2^64 − 7.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At partRefBytes roundUp8 SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState DecChild decStep decFinish decElems decFixedEntries nodeRec partRefWrite decWalk)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `PartBase` from the entry. -/
theorem partBase : PartBase := by
  intro m a he _ hpl hs
  have hi := (node_of he).1
  have h1 := Ssz.Proofs.Reference.DecodeEntry3.placeBase_of_entry m a he hpl
    (by rw [Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq m a hi]; exact hs)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩ := he
  have h2 := h13 hpl (by rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a hi]; exact hs)
  omega

theorem pe_and_m8 (x : Nat) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 8) = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
  have e2 : x / 8 * 8 = 2 ^ 3 * (x / 2 ^ 3) := by rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  rw [Nat.testBit_and, e1, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show i - 3 + 3 = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, show ¬ (i - 3 < 61) by omega, show i - 3 + 3 = i by omega, this]
  · simp [h3]

/-- `ROUND8`: `(x + 7) & −8` is `roundUp8 x`. -/
theorem pe_round8 {x : Nat} (hx : x + 7 < 2 ^ 64) (mask : BitVec 64) (hm : mask = 0xfffffffffffffff8#64) :
    BitVec.ofNat 64 (x + 7) &&& mask = BitVec.ofNat 64 (roundUp8 x) := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  have h := pe_and_m8 (x + 7) hx
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (0xfffffffffffffff8#64 : BitVec 64).toNat = 2 ^ 64 - 8 from rfl, h, BitVec.toNat_ofNat]
  unfold roundUp8
  rw [Nat.mod_eq_of_lt (by omega)]

theorem pe_le_round8 (x : Nat) : x ≤ roundUp8 x := by unfold roundUp8; omega

/-- The stores of a fold of steps that each keep the stores before as a prefix. -/
theorem fold_prefix {α : Type} (g : DState → α → Except Nat DState)
    (hg : ∀ s x s', g s x = .ok s' → ∃ ws, s'.writes = s.writes ++ ws) :
    ∀ (l : List α) (st st' : DState), l.foldlM g st = .ok st' → ∃ ws, st'.writes = st.writes ++ ws
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨[], by simp⟩
  | x :: rest, st, st', h => by
    simp only [List.foldlM_cons] at h
    cases hx : g st x with
    | error c => rw [hx] at h; simp [bind, Except.bind] at h
    | ok s1 =>
      rw [hx] at h
      obtain ⟨w1, e1⟩ := hg st x s1 hx
      obtain ⟨w2, e2⟩ := fold_prefix g hg rest s1 st' h
      exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- A child walk keeps the stores before as a prefix. -/
theorem kid_prefix {j : Nat} {t : SlotRef} {sc : Nat} {st st' : DState} (h : kid m a j t sc st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws := by
  obtain ⟨p, n, w⟩ := st
  unfold kid at h
  rw [Ssz.Proofs.Reference.DecodeRequests.walk_prefix] at h
  cases hr : decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc ⟨p, n, []⟩ with
  | error c => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    simp only [Ssz.Proofs.Reference.DecodeRequests.shiftR_ok, Except.ok.injEq] at h
    subst h
    exact ⟨r.writes, rfl⟩

/-- In write mode the walk of the call accepts. -/
theorem pe_wv_ok (he : entry m a) (hw : writes m a = true) : ∃ stf, wv m a = .ok stf := by
  obtain ⟨r, hr, _⟩ := (writeOk_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.writeOk_of_entry m a he) hw
  obtain ⟨st, hst, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_reference m a he r hr
  exact ⟨st, by unfold wv; exact hst⟩

/-- In write mode, a store of a state `st1` whose continuation `R` keeps its stores: the
store lies below 2^64 and in the value region. -/
theorem pe_final_mem (he : entry m a) (hw : writes m a = true) {R : Except Nat DState} {st1 : DState}
    (hstep : wv m a = decFinish (slotRef m a) R) (hR : ∀ s, R = .ok s → ∃ ws, s.writes = st1.writes ++ ws)
    {w : Nat × ByteArray} (hm : w ∈ st1.writes) :
    (∀ x, w.1 ≤ x → x < w.1 + w.2.size → x < 2 ^ 64) ∧
      ∀ j, j < w.2.size → valueRegion m a (BitVec.ofNat 64 (w.1 + j)) := by
  obtain ⟨stf, hwv⟩ := pe_wv_ok he hw
  cases hRc : R with
  | error c => rw [hstep, hRc] at hwv; cases hwv
  | ok s =>
    obtain ⟨ws, hws⟩ := hR s hRc
    obtain ⟨stf', hf, hsub⟩ := pe_fin (s := slotRef m a) s
    have e1 : stf' = stf := by
      rw [hstep, hRc, hf] at hwv; cases hwv; rfl
    subst e1
    exact pe_stores he hw hwv (hsub w (by rw [hws]; exact List.mem_append_left _ hm))

/-- `StoresIn` of a state with one 16-byte store `(r, B)` and no other. -/
theorem pe_storesIn_one {st : DState} {r : Nat} {B : ByteArray} (hB : B.size = 16) (hst : st.writes = [(r, B)])
    (hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j))) :
    StoresIn m a st := by
  intro hw x y hx
  rw [hst, Ssz.Proofs.Reference.DecodeStores.lastStore_single, hB] at hx
  obtain ⟨h1, h2⟩ := hr hw
  by_cases hin : r ≤ x ∧ x < r + 16
  · refine ⟨by omega, ?_⟩
    have := h2 (x - r) (by omega)
    rwa [Nat.add_sub_cancel' hin.1] at this
  · rw [if_neg hin] at hx; cases hx

theorem pe_nil {r b : Nat} {stp : DState} (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    stp.writes = [] := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem pe_b_lt {r b : Nat} {stp : DState} (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    b < 2 ^ 64 := by
  rcases h with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
  · exact u64_lt m _
  · exact u64_lt m _

/-- The kinds of a vector or list. -/
theorem pe_kinds (hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList) :
    (nd m a).kind ≠ Ssz.Layout.kindContainer ∧ (nd m a).kind ≠ Ssz.Layout.kindByteList ∧
      (nd m a).kind ≠ Ssz.Layout.kindBitList := by
  rcases hs with h | h <;> rw [h] <;> decide

/-! ## Fixed-size elements -/

/-- The entry count of a part of fixed-size elements. -/
abbrev cnt (m : Bytes) (a : Args) : Nat := scope m a / (en m a).sszSize

/-- The walk of a part of fixed-size elements after the checks. -/
theorem pe_elems_fixed {r b : Nat} {stp : DState} (hes : (en m a).sszSize ≠ 0) (h0 : scope m a ≠ 0)
    (hdiv : scope m a % (en m a).sszSize = 0) (hlen : cnt m a ≤ (nd m a).length) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      decFixedEntries (kid m a) (nd m a).element (cnt m a) stp.next (en m a).memSize b (en m a).sszSize
        (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) := by
  unfold decElems; dsimp only
  rw [if_pos (show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hes), if_neg h0,
    if_neg (show ¬(scope m a % (nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hdiv),
    if_neg (show ¬((nd m a).length < scope m a / (nodeRec (D m a) (nd m a).element).sszSize) from
      fun h => absurd hlen (Nat.not_le.mpr h))]
  rfl

/-- A refusal of an entry is the refusal of the whole loop. -/
theorem pe_fixed_err_up (c : DecChild) (en a stride b esz : Nat) (st : DState) (x : Nat) :
    ∀ d k, decFixedEntries c en k a stride b esz st = .error x →
      decFixedEntries c en (k + d) a stride b esz st = .error x
  | 0, _, h => h
  | d + 1, k, h => by
    rw [← Nat.add_assoc, Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ,
      pe_fixed_err_up c en a stride b esz st x d k h]
    rfl

/-- The walk of the call refuses when entry `k` refuses. -/
theorem pe_fixed_err {r b : Nat} {stp : DState} (hwalk : peWalk m a r b stp) (hes : (en m a).sszSize ≠ 0)
    (h0 : scope m a ≠ 0) (hdiv : scope m a % (en m a).sszSize = 0) (hlen : cnt m a ≤ (nd m a).length)
    {k : Nat} {stk : DState} {c : Nat} (hkl : k < cnt m a)
    (hw : decFixedEntries (kid m a) (nd m a).element k stp.next (en m a).memSize b (en m a).sszSize
      (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok stk)
    (hk : kid m a (nd m a).element ⟨stp.next + k * (en m a).memSize, b, Ssz.Layout.formPlace⟩
      (en m a).sszSize stk = .error c) : wv m a = .error c := by
  rw [wv_eq, hwalk, pe_elems_fixed hes h0 hdiv hlen]
  have h1 : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (en m a).memSize b (en m a).sszSize
      (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .error c := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, hw]; exact hk
  have h2 := pe_fixed_err_up _ _ _ _ _ _ _ _ (cnt m a - (k + 1)) (k + 1) h1
  rw [show k + 1 + (cnt m a - (k + 1)) = cnt m a by omega] at h2
  rw [h2]; rfl

/-- The entries of fixed size keep `cursor.next`. -/
theorem pe_fixed_next (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList)
    (hes : (en m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (en m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) :
    ∀ k, k ≤ cnt m a → ∀ s, decFixedEntries (kid m a) (nd m a).element k stp.next (en m a).memSize b
      (en m a).sszSize (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok s →
      s.next = (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp).next
  | 0, _, s, h => by
    simp only [decFixedEntries, List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | k + 1, hk, s, h => by
    obtain ⟨k1, k2, k3⟩ := pe_kinds hs
    obtain ⟨_, hN, hE, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ] at h
    cases h1 : decFixedEntries (kid m a) (nd m a).element k stp.next (en m a).memSize b (en m a).sszSize
        (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) with
    | error c => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      have ih := pe_fixed_next he hP hs hes h0 hdiv hlen k (by omega) s1 h1
      have hc := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he
        (DecCall.elemFixed r b stp hP k1 k2 k3 hes h0 hdiv hlen k (show k < cnt m a by omega) s1 h1)).1
      have := (Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ s1 s hc hes h).1
      rw [this, ih]

/-- `cursor.next` past the entries is below 2^64. -/
theorem pe_start_lt (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hwalk : peWalk m a r b stp)
    (hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList)
    (hes : (en m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (en m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) :
    stp.next + roundUp8 ((en m a).memSize * cnt m a) < 2 ^ 64 ∧ (en m a).memSize * cnt m a + 7 < 2 ^ 64 ∧
      roundUp8 ((en m a).memSize * cnt m a) ≤ 8 * scope m a + 7 := by
  have hi := (node_of he).1
  have hel := pe_elem he hs
  have scl := pe_scope_lt he hP
  obtain ⟨mw1, mw2⟩ := Ssz.Proofs.Reference.DecodeBounds2.mul_nowrap (D m a) (pe_allValid he) (nd m a).element
    (en m a) (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hel) hes (scope m a) scl
  have mw2' : roundUp8 ((en m a).memSize * cnt m a) ≤ 8 * scope m a + 7 := mw2
  refine ⟨?_, mw1, mw2⟩
  cases hwr : writes m a with
  | true =>
    obtain ⟨stf, hwv⟩ := pe_wv_ok he hwr
    have hb := (Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry m a he stf (by unfold wv at hwv; exact hwv)).2
    rw [wv_eq, hwalk, pe_elems_fixed hes h0 hdiv hlen] at hwv
    obtain ⟨s, hs1, _, hs3⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ hwv
    have := pe_fixed_next he hP hs hes h0 hdiv hlen (cnt m a) (le_refl _) s hs1
    rw [hs3, this] at hb
    exact hb
  | false =>
    have hmo := (measureOk_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.measureOk_of_entry m a he) hwr
    rw [Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq m a hi] at hmo
    obtain ⟨_, h2⟩ := hmo
    have e1 : (1 : Nat) ≤ 2 ^ 62 := Nat.one_le_two_pow
    rcases hP with ⟨hpl, _, _, _, rfl⟩ | ⟨hpl, hs0, _, _, rfl⟩
    · have hs0 : (nd m a).sszSize = 0 := by
        obtain ⟨_, _, _, _, _, _, _, _, h9, _⟩ := he
        rcases h9 with h | ⟨h, _⟩
        · exact absurd h hpl
        · rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a hi] at h; exact h
      have h3 := h2 hs0
      rw [if_neg hpl] at h3
      have hvb : (nd m a).valueFixed < 2 ^ 62 := Ssz.Proofs.Reference.DecodeEntry3.vfB_of_entry m a he
        (nodeIndex m a) _ (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi)
      show (slotRef m a).p + (nd m a).valueFixed + _ < _
      omega
    · have h3 := h2 hs0
      rw [if_pos hpl] at h3
      show next m a + _ < _
      omega

end

end Ssz.ARM64.ssz_decode_value
