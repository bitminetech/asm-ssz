import SszProofs.ARM64.ssz_encode_value.CallAt

/-!
Label 60 of one call: `c` elements of node `E` from `v`. `elems_done` proves `J60`:
basic elements are copied as they are (684 to 732, then label 90); composite elements
go on at label 65 (`JComp`) and variable-size elements at label 70 (`JVar`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt descriptorAt kindBoolean)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Label 65 onwards: composite elements. -/
def JComp (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u : State) (evs : List Event), At e m a u evs → u.pc = e.base + BitVec.ofNat 64 5640 →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) → u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v →
    (nodeRec (D m a) E).sszSize ≠ 0 → ¬(nodeRec (D m a) E).kind ≤ kindBoolean → c < 2 ^ 64 →
    u.mem = M1 e m a → evs.length ≤ 50 → ∃ u' evs', Done e m a u' evs'

/-- Label 70 onwards: variable-size elements. -/
def JVar (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u : State) (evs : List Event), At e m a u evs → u.pc = e.base + BitVec.ofNat 64 5700 →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) → u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v →
    (nodeRec (D m a) E).sszSize = 0 → c < 2 ^ 64 →
    u.mem = M1 e m a → evs.length ≤ 50 → ∃ u' evs', Done e m a u' evs'

section
variable {e : Env} {m : Bytes} {a : Args}

theorem elem_lt (he : entry m a) {E c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v) : E < (D m a).nodesCount := by
  obtain ⟨hE, hk⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_kind (slotValid he) hb
  obtain ⟨en, hen⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elem_node (allValid he) (node_some he) hk
  rw [← hE] at hen
  exact Ssz.Proofs.Reference.MerkleReaders.node_lt hen

/-- A field of record `E` of the descriptor. -/
theorem efld (he : entry m a) (A : Adm e m a) {E : Nat} (hE : E < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 ((D m a).nodeAddr E) + BitVec.ofNat 64 c) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + BitVec.ofNat 64 c) =
        BitVec.ofNat 64 (u64At m ((D m a).nodeAddr E + c)) ∧
      ∀ p, Within (BitVec.ofNat 64 ((D m a).nodeAddr E) + BitVec.ofNat 64 c) 8 p → readable m a p ∨ writable m a p := by
  obtain ⟨nf, nr⟩ := node_bytes he E hE c hc
  rw [ofNat_add]; exact rd3 he A nf nr

theorem erec (E : Nat) : nodeRec (D m a) E = Ssz.Layout.nodeAt m ((D m a).nodeAddr E) := rfl

theorem wb_packed {E c v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) (hk : (nodeRec (D m a) E).kind ≤ kindBoolean) :
    wb m a = bytesAt m v (c * (nodeRec (D m a) E).sszSize) := by
  show Ssz.Reference.encStep _ _ _ _ _ _ = _
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hb]
  unfold Ssz.Reference.encElems
  simp only [hs, hk, ne_eq, not_false_eq_true, if_true]
  exact Ssz.Proofs.Reference.EncodeComposes.empty_append _

theorem elems_done (he : EntryK m a) (A : Adm e m a) (jc : JComp e m a) (jv : JVar e m a) : J60 e m a := by
  intro E c v u evs h pc x25 x26 x27 hb hc64 hm hlen
  have hE := elem_lt he.entry hb
  obtain ⟨okS, vS, fS⟩ := efld he.entry A hE 24 (by omega)
  obtain ⟨okK, vK, fK⟩ := efld he.entry A hE 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at okK vK fK
  have l := low0' he A
  have sz_lt : (nodeRec (D m a) E).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have kd_lt : (nodeRec (D m a) E).kind < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have vS' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).sszSize := by rw [vS]; rfl
  have vK' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 0#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).kind := by rw [vK]; rfl
  obtain ⟨z, nz⟩ := label60 (ret := ret e) h.ctx pc rfl rfl x25 okS okK
  by_cases hs : (nodeRec (D m a) E).sszSize = 0
  · obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := z (by rw [vS', hs])
    have g1 : GoodE e m a [aev e.base 5568 (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64),
        pev e.base 5572 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_rd l fS, ok_pev l⟩
    have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
    exact jv E c v u1 _ h1 pc1 (by rw [r1 _ (by decide), x25]) (by rw [r1 _ (by decide), x26])
      (by rw [r1 _ (by decide), x27]) hb hs hc64 (by rw [m1, hm]) (by simp; omega)
  · obtain ⟨u1, s1, c1, pc1, m1, x10, r1⟩ := nz (by rw [vS']; exact lt64 _ sz_lt 0 hs (by decide))
    rw [vK', toNat_ofNat_lt kd_lt] at pc1
    have g1 : GoodE e m a [aev e.base 5568 (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64),
        pev e.base 5572 (T0 e).sp, aev e.base 5576 (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr E) + 0#64),
        pev e.base 5580 (T0 e).sp, pev e.base 5584 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_rd l fS, ok_pev l, ok_rd l fK, ok_pev l, ok_pev l⟩
    have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide))
    by_cases hk : (nodeRec (D m a) E).kind ≤ kindBoolean
    · rw [if_neg (by unfold kindBoolean at hk; omega)] at pc1
      obtain ⟨hlt, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in he.1.1.1 (slotValid he.entry) hb hs hk
      obtain ⟨sf, sr⟩ := span_rdv sp
      have hlt' : v + c * (nodeRec (D m a) E).sszSize < 2 ^ 64 := hlt
      have hw := wb_packed hb hs hk
      have hkk : c * (nodeRec (D m a) E).sszSize ≤ encodedLength m a := by
        rw [len_eq he, hw, Ssz.Layout.bytesAt_size]
      have so := srcOk he.entry A sf sr hkk
      have m1' : u1.mem = M1 e m a := by rw [m1, hm]
      have x27' : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v := by rw [r1 _ (by decide) (by decide), x27]
      have nmul : u1.readReg64 (.gpr 26#5) * u1.readReg64 (.gpr 10#5) =
          BitVec.ofNat 64 (c * (nodeRec (D m a) E).sszSize) := by
        rw [r1 _ (by decide) (by decide), x26, x10, vS', ← BitVec.ofNat_mul]
      have nt : (BitVec.ofNat 64 (c * (nodeRec (D m a) E).sszSize)).toNat = c * (nodeRec (D m a) E).sszSize :=
        toNat_ofNat_lt (by omega)
      obtain ⟨u2, s2, c2, pc2, post, _⟩ := packed_out (ret := ret e) (O := Oc m a) (wr := wrc m a) c1 pc1
        rfl rfl rfl rfl rfl rfl (by rw [r1 _ (by decide) (by decide), h.x21])
        (by rw [r1 _ (by decide) (by decide), h.x19]) (by rw [m1']; exact out_M1 he.entry A)
        (by rw [m1']; exact wr_M1 he.entry A) ((curS he.entry A).cur c1) (by rw [x27', nmul, nt]; exact so)
      rw [x27', nmul, nt] at s2
      rw [x27', nmul] at post
      have g2 : GoodE e m a ([pev e.base 5588 (T0 e).sp, pev e.base 5592 (T0 e).sp] ++
          copyTr e.base 5596 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 v) (Oc m a) (c * (nodeRec (D m a) E).sszSize)
            (wrc m a) ++ [pev e.base 5636 (T0 e).sp]) := by
        apply good_of_own
        intro ev hev
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
        rcases hev with rfl | rfl | hev | rfl
        all_goals first
          | exact ok_pev l
          | exact copyTr_ok l (cur_w he.entry) (ctxw_fp he.entry) (copy_fp he.entry sf sr hkk) ev hev
      have h2 := steps_ge he.entry
      have h3 := copyTr_length e.base 5596 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 v) (Oc m a)
        (c * (nodeRec (D m a) E).sszSize) (wrc m a)
      refine ⟨u2, _, done_copy he A h (s1.trans s2) c2 pc2 (g1.append g2) ?_
        (post.mem_eq (by rw [m1', hm])) hw sf sr⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢
      split at h3 <;> omega
    · rw [if_pos (by unfold kindBoolean at hk; omega)] at pc1
      exact jc E c v u1 _ h1 pc1 (by rw [r1 _ (by decide) (by decide), x25])
        (by rw [r1 _ (by decide) (by decide), x26]) (by rw [r1 _ (by decide) (by decide), x27]) hb hs hk hc64
        (by rw [m1, hm]) (by simp; omega)

end

end Ssz.ARM64.ssz_encode_value
