import SszProofs.Reference.MerkleWalkBounds
import SszProofs.ARM64.ssz_encode_value.CopyDone
import SszProofs.Reference.EncodeComposesBytes
import SszProofs.Reference.MerkleNodes

/-!
The leaf path of one call: a fixed-size value in place (`form` 0, `ssz_size` not 0) of
a type other than a container or a vector: its `ssz_size` bytes as they are
(56 to 152, then label 90).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 HoldsBytes byteAt bytesAt Descriptor TypeNode kindContainer kindVector
  formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The node of the call. -/
abbrev nd (m : Bytes) (a : Args) : TypeNode := nodeRec (D m a) (nodeIndex m a)

theorem leaf_mem (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hs : n.sszSize ≠ 0) (hc : n.kind ≠ kindContainer) (hv : n.kind ≠ kindVector) :
    n.memSize = n.sszSize := by
  obtain ⟨n', x, hn', hx, hs', hm', _⟩ := hN i (Ssz.Proofs.Reference.MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  rw [hs', hm']
  have hx' : Ssz.Layout.Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [Ssz.Proofs.Reference.MerkleNodes.info_succ D _ i n hn] at hx'
  rw [hs'] at hs
  split at hx'
  · cases hx'; rfl
  split at hx'
  · split at hx'
    · cases hx'; rfl
    · cases hx'
  split at hx'
  · cases hx'; rfl
  split at hx'
  · cases hx'; exact absurd rfl hs
  split at hx'
  · cases hx'; rfl
  split at hx'
  · cases hx'; exact absurd rfl hs
  split at hx'
  · rename_i hk
    rcases hk with hk | hk
    · exact absurd hk hv
    · cases hen : D.node? n.element with
      | none => simp [hen, bind] at hx'
      | some en =>
      cases he : Ssz.Layout.Builder.info D D.nodesCount n.element with
      | none => simp [hen, he, bind] at hx'
      | some y =>
      simp only [hen, he, bind, Option.bind_some, pure] at hx'
      split at hx'
      · rename_i hh; exact absurd hh.1 (by rw [hk]; decide)
      · cases hx'; exact absurd rfl hs
  first
    | cases hx'
    | (split at hx' <;> first | exact absurd ‹_› hc | cases hx')

section
variable {e : Env} {m : Bytes} {a : Args}

theorem node_some (he : entry m a) : (D m a).node? (nodeIndex m a) = some (nd m a) := by
  unfold Descriptor.node?; rw [if_pos (node_of he).1]; rfl

/-- A fixed-size value in place: its `mem_size` bytes from `p` are `RdV`. -/
theorem place_span (he : entry m a) (hf : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize ≠ 0) :
    (slotRef m a).p + (nd m a).memSize < 2 ^ 64 ∧
    ∀ q, Ssz.Layout.Within (slotRef m a).p (nd m a).memSize q → RdV m a q := by
  have sv : SlotValid (D m a) m (nodeIndex m a) (slotRef m a) := he.2.2.2.2.1
  have hn := node_some he
  obtain ⟨_, _, _, fits⟩ := sv
  unfold SlotFits at fits
  rw [hn, Option.getD_some] at fits
  dsimp only at fits
  rw [if_pos hf, if_pos hs] at fits
  refine ⟨fits.2, fun q hq => Or.inr (Or.inr ?_)⟩
  unfold slotSpan
  rw [hn, Option.getD_some]
  dsimp only
  rw [if_pos hf, if_pos hs]
  exact hq

theorem lt64 (n : Nat) (h : n < 2 ^ 64) (k : Nat) (hk : n ≠ k) (hk' : k < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ BitVec.ofNat 64 k := by
  intro h'; apply hk
  have := congrArg BitVec.toNat h'
  rwa [toNat_ofNat_lt h, toNat_ofNat_lt hk'] at this

theorem nd_lt (he : entry m a) : (nd m a).kind < 2 ^ 64 ∧ (nd m a).sszSize < 2 ^ 64 ∧
    (nd m a).length < 2 ^ 64 ∧ (nd m a).element < 2 ^ 64 := by
  rw [show nd m a = Ssz.Layout.nodeAt m a.node from (node_of he).2.2]
  exact ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _,
    Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _⟩

/-- A field of the node of the call. -/
theorem nfld (he : entry m a) (A : Adm e m a) (c : Nat) (hc : c + 8 ≤ 72) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c) = BitVec.ofNat 64 (u64At m (a.node + c)) ∧
      ∀ p, Within (BitVec.ofNat 64 a.node + BitVec.ofNat 64 c) 8 p → readable m a p ∨ writable m a p := by
  obtain ⟨nf, nr⟩ := node_rdv he c hc
  rw [ofNat_add]; exact rd3 he A nf nr

theorem steps_ge (he : entry m a) : 256 * encodedLength m a + 128 ≤ stepBound m a := by
  have h1 := lv_pos he
  unfold stepBound
  have : encodedLength m a ≤ encMeasure m a * encodedLength m a := Nat.le_mul_of_pos_left _ h1
  rw [Nat.mul_assoc]; omega

theorem wb_leaf (hf : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize ≠ 0)
    (hc : (nd m a).kind ≠ kindContainer) (hv : (nd m a).kind ≠ kindVector) :
    wb m a = bytesAt m (slotRef m a).p (nd m a).sszSize := by
  show Ssz.Reference.encStep _ _ _ _ _ _ = _
  unfold Ssz.Reference.encStep
  rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_neg hv]
  exact Ssz.Proofs.Reference.EncodeComposes.empty_append _

/-- The leaf path. -/
theorem leaf_done (he : EntryK m a) (A : Adm e m a) (hf : (slotRef m a).form = formPlace)
    (hs : (nd m a).sszSize ≠ 0) (hc : (nd m a).kind ≠ kindContainer) (hv : (nd m a).kind ≠ kindVector) :
    ∃ u evs, Done e m a u evs := by
  obtain ⟨u0, h0, pc0, mem0, x22, _, x9, x24⟩ := pro_at he.entry A
  obtain ⟨n_lt_k, n_lt_s, _, _⟩ := nd_lt he.entry
  obtain ⟨ok24, v24, f24⟩ := nfld he.entry A 24 (by omega)
  have v24' : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [v24]; show _ = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).sszSize; rw [(node_of he.entry).2.2]; rfl
  have hz : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) ≠ 0#64 := by
    rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide)
  obtain ⟨u1, s1, c1, mem1, x10, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl
    (by rw [x9, hf]; rfl) h0.x20 ok24 hz
  have n9 : u0.readReg64 (.gpr 24#5) ≠ 9#64 := by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide)
  rw [if_neg n9] at pc1
  obtain ⟨u2, s2, c2, t2⟩ := at96 (ret := ret e) c1 pc1
  have n7 : u1.readReg64 (.gpr 24#5) ≠ 7#64 := by
    rw [r1 _ (by decide), x24]; exact lt64 _ n_lt_k 7 hv (by decide)
  have pc2 : u2.pc = e.base + BitVec.ofNat 64 4992 := by have := t2.pc; rw [if_neg n7] at this; exact this
  have m2 : u2.mem = M1 e m a := by rw [t2.mem, mem1, mem0]
  have r2 : ∀ j : BitVec 5, j ≠ 10#5 → u2.readReg64 (.gpr j) = u0.readReg64 (.gpr j) := fun j hj => by
    rw [t2.regs, r1 _ hj]
  have cs := curS he.entry A
  have cur := cs.cur c2
  obtain ⟨ps, fs⟩ := place_span he.entry hf hs
  have hmem := leaf_mem (D m a) he.1.1.1.2.2.2.2.2.2.2.2.1 _ _ (node_some he.entry) hs hc hv
  rw [hmem] at ps fs
  have hk : (nd m a).sszSize ≤ encodedLength m a := by rw [len_eq he, wb_leaf hf hs hc hv, Ssz.Layout.bytesAt_size]
  have so := srcOk he.entry A (x := (slotRef m a).p) (k := (nd m a).sszSize) (by omega) fs hk
  have x22' : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := by rw [r2 _ (by decide), x22]
  have x10' : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by rw [t2.regs, x10, v24']
  have hO : u2.mem.read64 (Kc a + 0#64) = Oc m a := by rw [m2]; exact out_M1 he.entry A
  have hwr : u2.mem.read64 (Xc a + 16#64) = wrc m a := by rw [m2]; exact wr_M1 he.entry A
  obtain ⟨rK, wK, WK, rX, XK⟩ := cur
  have nt : (BitVec.ofNat 64 (nd m a).sszSize).toNat = (nd m a).sszSize := toNat_ofNat_lt n_lt_s
  obtain ⟨u3, s3, c3, pc3, k3, b3, o3, _⟩ := bytes_out (ret := ret e) c2 pc2 rfl rfl rfl rfl rfl rfl
    (by rw [r2 _ (by decide), h0.x21]) (by rw [r2 _ (by decide), h0.x19]) hO hwr rK wK WK rX XK
    (by rw [x22', x10', nt]; exact fun hw => (so hw).1) (by rw [x22', x10', nt]; exact fun hw => (so hw).2)
  simp only [x22', x10', nt] at s3 b3 o3
  rw [x10'] at k3
  have post : CopyPost u0 u3 (Kc a) (Oc m a) (wrc m a) (BitVec.ofNat 64 (slotRef m a).p)
      (BitVec.ofNat 64 (nd m a).sszSize) := by
    refine ⟨k3, fun hw j hj => ?_, fun p hp hq => ?_⟩
    · rw [nt] at hj; rw [b3 hw j hj, m2, ← mem0]
    · rw [nt] at hq; rw [o3 p hp hq, m2, ← mem0]
  have l := low0' he A
  have g : GoodE e m a ([pev e.base 4944 (T0 e).sp, aev e.base 4968 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
      pev e.base 4972 (T0 e).sp, pev e.base 4976 (T0 e).sp, pev e.base 4980 (T0 e).sp] ++
      [pev e.base 4984 (T0 e).sp, pev e.base 4988 (T0 e).sp] ++
      ([pev e.base 4992 (T0 e).sp, pev e.base 4996 (T0 e).sp] ++
        copyTr e.base 5000 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 (slotRef m a).p) (Oc m a) (nd m a).sszSize (wrc m a) ++
        [pev e.base 5040 (T0 e).sp])) := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev | rfl
    all_goals first
      | exact ok_pev l
      | exact ok_rd l f24
      | exact copyTr_ok l (cur_w he.entry) (ctxw_fp he.entry) (copy_fp he.entry (by omega) fs hk) ev hev
  have hl : ((proTr e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
      (BitVec.ofNat 64 a.cursor)) ++
      ([pev e.base 4944 (T0 e).sp, aev e.base 4968 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
      pev e.base 4972 (T0 e).sp, pev e.base 4976 (T0 e).sp, pev e.base 4980 (T0 e).sp] ++
      [pev e.base 4984 (T0 e).sp, pev e.base 4988 (T0 e).sp] ++
      ([pev e.base 4992 (T0 e).sp, pev e.base 4996 (T0 e).sp] ++
        copyTr e.base 5000 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 (slotRef m a).p) (Oc m a) (nd m a).sszSize (wrc m a) ++
        [pev e.base 5040 (T0 e).sp]))).length + 16 ≤ stepBound m a := by
    have h1 := steps_ge he.entry
    have h2 := copyTr_length e.base 5000 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 (slotRef m a).p) (Oc m a)
      (nd m a).sszSize (wrc m a)
    simp only [List.length_append, List.length_cons, List.length_nil, proTr] at h2 ⊢
    split at h2 <;> omega
  exact ⟨u3, _, done_copy he A h0 (s1.trans (s2.trans s3)) c3 pc3 g hl post (wb_leaf hf hs hc hv) (by omega) fs⟩

end

end Ssz.ARM64.ssz_encode_value
