import SszProofs.RISCV64.ssz_decode_value.SelfCall3
import SszProofs.RISCV64.ssz_decode_value.PathF4
import SszProofs.RISCV64.ssz_decode_value.PathE0

/-! Group C (label 20, a vector of fixed elements in place, from 0x1620): the walk split at
an entry, the facts of the call, the loop state at 0x163c, the budget, the hypothesis.

- `tC C k`: the slot of entry `k` (`p + k · mem_size`, base `b`, in place).
- `preC C k`: the walk of the entries before `k`; `restC C k st`: the walk of the entries
  from `k` on. `vec_restC`: the label 20 walk is `restC C k st` when `preC C k = .ok st`.
- `CF C`: the facts of an `Is20` call (`Good.cF`).
- `VLc C k`: the view at 0x163c after `k` entries (s8 the element node, s9 `length − k`,
  s10 `p + k · mem_size`).
- `VecFit` (hypothesis, reference request RC4): before entry `k`, the entry address and
  `cursor.next` are below 2^64. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)

local notation "ofN" => BitVec.ofNat 64

/-! ## The walk of label 20, split at an entry -/

/-- The slot of entry `k`. -/
def tC (C : Call) (k : Nat) : SlotRef := ⟨(sl C).p + k * (en C).memSize, (sl C).b, formPlace⟩

/-- The child call of entry `k`. -/
def fC (C : Call) (st : DState) (k : Nat) : Except Nat DState :=
  childOf C (nd C).element (tC C k) (en C).sszSize st

/-- The entries before `k`. -/
def preC (C : Call) (k : Nat) : Except Nat DState :=
  decFixedEntries (childOf C) (nd C).element k (sl C).p (en C).memSize (sl C).b (en C).sszSize (st0 C)

/-- The entries from `k` on. -/
def restC (C : Call) (k : Nat) (st : DState) : Except Nat DState :=
  (List.range' k ((nd C).length - k)).foldlM (fC C) st

theorem preC_eq (C : Call) (k : Nat) : preC C k = (List.range k).foldlM (fC C) (st0 C) := rfl

theorem preC_zero (C : Call) : preC C 0 = .ok (st0 C) := rfl

theorem ok_bind' {g : DState → Except Nat DState} (st : DState) : (Except.ok st >>= g) = g st := rfl

theorem fold1 (f : DState → Nat → Except Nat DState) (st : DState) (k : Nat) :
    (Except.ok st >>= fun s => List.foldlM f s [k]) = f st k := by
  show List.foldlM f st [k] = f st k
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases f st k <;> rfl

theorem preC_succ (C : Call) (k : Nat) {st : DState} (h : preC C k = .ok st) : preC C (k + 1) = fC C st k := by
  have e : preC C (k + 1) = (preC C k >>= fun s => List.foldlM (fC C) s [k]) := by
    rw [preC_eq, List.range_succ, List.foldlM_append, ← preC_eq]
  rw [e, h, fold1]

theorem restC_end (C : Call) (st : DState) : restC C (nd C).length st = .ok st := by
  unfold restC; rw [Nat.sub_self]; rfl

theorem restC_succ (C : Call) {k : Nat} (hk : k < (nd C).length) (st : DState) :
    restC C k st = (fC C st k >>= restC C (k + 1)) := by
  unfold restC
  obtain ⟨n, hn⟩ : ∃ n, (nd C).length - k = n + 1 := ⟨(nd C).length - k - 1, by omega⟩
  have hn' : (nd C).length - (k + 1) = n := by omega
  rw [hn, hn', List.range'_succ, List.foldlM_cons]

/-- The label 20 walk from entry `k` on. -/
theorem vec_restC (C : Call) {k : Nat} (hk : k ≤ (nd C).length) {st : DState} (h : preC C k = .ok st) :
    decFixedEntries (childOf C) (nd C).element (nd C).length (sl C).p (en C).memSize (sl C).b (en C).sszSize
      (st0 C) = restC C k st := by
  have e : List.range (nd C).length = List.range k ++ List.range' k ((nd C).length - k) := by
    have h1 := List.range'_append_1 (s := 0) (m := k) (n := (nd C).length - k)
    rw [Nat.zero_add, Nat.add_sub_cancel' hk] at h1
    rw [List.range_eq_range', List.range_eq_range', h1]
  show (List.range (nd C).length).foldlM (fC C) (st0 C) = _
  rw [e, List.foldlM_append, ← preC_eq, h, ok_bind']
  rfl

/-! ## The facts of the call -/

/-- The facts of an `Is20` call. -/
structure CF (C : Call) : Prop where
  pl : (sl C).form = formPlace
  ss : (nd C).sszSize ≠ 0
  kc : (nd C).kind ≠ kindContainer
  kv : (nd C).kind = kindVector
  eLt : (nd C).element < (D C.m C.a).nodesCount
  p64 : (sl C).p < 2 ^ 64
  b64 : (sl C).b < 2 ^ 64
  sc64 : scope C.m C.a < 2 ^ 64
  ssz64 : (nd C).sszSize < 2 ^ 64
  len64 : (nd C).length < 2 ^ 64
  el64 : (nd C).element * 72 < 2 ^ 64
  esz64 : (en C).sszSize < 2 ^ 64
  ms64 : (en C).memSize < 2 ^ 64

section
variable {C : Call} (g : Good C)
include g

theorem Good.cF (h : Is20 C) : CF C := by
  obtain ⟨hp, hs, hk, hv⟩ := h
  have eLt : (nd C).element < (D C.m C.a).nodesCount :=
    PathE.Good.elemLtE g (Or.inl hv)
  obtain ⟨-, d2, d3, -, nf, -, ff⟩ := g.desc
  have ssz : (nd C).sszSize < 2 ^ 64 := by
    have := MerkleRec.u64_lt C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 24)
    rw [(nodeWords C _).2.2.1] at this; exact this
  have len : (nd C).length < 2 ^ 64 := by
    have := MerkleRec.u64_lt C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8)
    rw [(nodeWords C _).1] at this; exact this
  have esz : (en C).sszSize < 2 ^ 64 := by
    have := MerkleRec.u64_lt C.m ((D C.m C.a).nodeAddr (nd C).element + 24)
    rw [(nodeWords C _).2.2.1] at this; exact this
  have ms : (en C).memSize < 2 ^ 64 := by
    have := MerkleRec.u64_lt C.m ((D C.m C.a).nodeAddr (nd C).element + 32)
    rw [(nodeWords C _).2.2.2] at this; exact this
  exact ⟨hp, hs, hk, hv, eLt, MerkleRec.u64_lt _ _, MerkleRec.u64_lt _ _, MerkleRec.u64_lt _ _, ssz, len,
    by omega, esz, ms⟩

end

section
variable {C : Call} (g : Good C)
include g

/-- The element of a fixed-size vector has fixed size. -/
theorem Good.elemFixed (cf : CF C) : (en C).sszSize ≠ 0 := by
  have hN := PathE.Good.allValidE g
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2
  obtain ⟨en', hen, _, hsz⟩ :=
    Ssz.Proofs.Reference.EncodeComposes.vector_facts (D C.m C.a) hN _ _ hn cf.kv
  show (nodeRec (D C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element).sszSize ≠ 0
  rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]
  intro h0
  have hs := cf.ss
  unfold nd at hs
  rw [hsz, if_neg (by simpa using h0)] at hs
  exact hs rfl

end

/-! ## The loop state -/

/-- The view at 0x163c after `k` entries. -/
def VLc (C : Call) (k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (21, ofN (sl C).b), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN ((nd C).length - k)), (26, ofN ((sl C).p + k * (en C).memSize))])

/-- The memory at 0x163c with walk state `st`. -/
def MLc (C : Call) (st : DState) (mem : Memory) : Prop := Frm C mem ∧ Cur C st mem

/-- The budget of one entry. -/
def iterC (C : Call) : Nat := 20 + stepsFor (rank C.m C.a - 1)

/-- The loop from 0x163c after `k` entries. -/
def LoopC (C : Call) (k : Nat) : Prop :=
  ∀ st, preC C k = .ok st → Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn C.m C.a st →
    OutcomeP C 0x163c (VLc C k) (MLc C st) (restC C k st) (((nd C).length - k) * iterC C + 1)

/-- The budget of label 20: 8 instructions to the loop, `length` entries, the exit. -/
theorem budC (C : Call) {n : Nat} (hn : n < 2 ^ 64) : 8 + (n * iterC C + 1) ≤ kL C := by
  have hr := rank_pos C.m C.a
  obtain ⟨r', hr'⟩ : ∃ r', rank C.m C.a = r' + 1 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
  unfold kL bodyBudget stepBound iterC
  rw [hr']
  unfold stepsFor
  rw [show r' + 1 - 1 = r' by omega, show 72 * (r' + 1 + 1) = 72 * (r' + 1) + 72 by ring, Nat.pow_add]
  have hX : 1 ≤ 2 ^ (72 * (r' + 1)) := Nat.one_le_two_pow
  generalize 2 ^ (72 * (r' + 1)) = X at hX ⊢
  have h1 : n * (20 + X) ≤ 2 ^ 64 * (20 + X) := Nat.mul_le_mul_right _ hn.le
  have h2 : 2 ^ 64 * (20 + X) = 2 ^ 64 * 20 + 2 ^ 64 * X := Nat.mul_add _ _ _
  have h3 : X * 2 ^ 72 = 2 ^ 64 * X * 256 := by ring
  omega

/-! ## The hypothesis -/

/-- **Hypothesis** (reference request RC4): before entry `k` of label 20, the entry address
and `cursor.next` of the walk state are below 2^64. (`KidFit` of group F, PathF6.lean,
gives it for these calls.) -/
def VecFit : Prop := ∀ C, Good C → Is20 C → scope C.m C.a = (nd C).sszSize → ∀ k st, k < (nd C).length →
  preC C k = .ok st → writes C.m C.a = true → (sl C).p + k * (en C).memSize < 2 ^ 64 ∧ st.next < 2 ^ 64

end Ssz.RISCV64.ssz_decode_value
