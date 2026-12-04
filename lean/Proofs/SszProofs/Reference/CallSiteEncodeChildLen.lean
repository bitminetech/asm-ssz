import SszProofs.Reference.CallSiteEncodeChildCall

/-!
Call-site lemmas, part 7k: at every recursive call of `ssz_encode_value` the parent's
encoding is not empty, so `encodedLength` places the parent's output region and
`ChildSetup.slOut` can be met.

- `elemVar`, `fieldVar`: the walk state at the call already holds the 4-byte offset entry
  of the child (`pre_var_size`): `4 ≤ pre.size`.
- `elemFixed`, `fieldFixed`: the child's node has `ssz_size ≠ 0` (the constructor's
  condition, or the field's flag bit 0 clear, which the valid descriptor ties to
  `ssz_size ≠ 0`), and the reference encoding of an in-place value of such a node has
  exactly `ssz_size` bytes (`fixed_size`): `1 ≤ cb.size`. No well-formed-node condition is
  needed: a type whose `ssz_size` is 0 is a variable-size type for the walk, so it takes
  the `elemVar` or `fieldVar` branch.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Proofs.Reference.MerkleReaders Ssz.Contract.L0 EthLib.Serialization.Ssz

/-- The reference encoding of an in-place value of a node with `ssz_size ≠ 0` has
`ssz_size` bytes. -/
theorem fixed_size {D : Descriptor} {m : Memory} (hN : AllValid D) (hne : D.NoEmptyVector) {j p q : Nat}
    {c : TypeNode} {cb : ByteArray} (hc : D.node? j = some c) (hcs : c.sszSize ≠ 0)
    (h : encodeValue D m j ⟨p, q, formPlace⟩ = .ok cb) : cb.size = c.sszSize := by
  have hsv : slotValue D m j ⟨p, q, formPlace⟩ = readFixed D m (valueFuel D) j p := by
    simp [slotValue, hc, hcs]
  unfold encodeValue at h
  rw [hsv] at h
  cases hd : D.descOf j with
  | none => rw [hd] at h; cases h
  | some dd =>
  cases hr : readFixed D m (valueFuel D) j p with
  | none => rw [hd, hr] at h; cases h
  | some x =>
  rw [hd, hr] at h
  have hser := (withCodes_ok _ _).mp h
  obtain ⟨hF, _⟩ := EncodeComposes.all_ok D m hN hne (valueFuel D)
  have := ((hF j p x D.fuel dd hr hd).2 cb hser).1
  rw [this, EncodeComposes.nodeRec_of hc]

/-- At a call of a nested element the walk state holds the offset table. -/
theorem nest_pre_size {D : Descriptor} {m : Memory} {f e c a k : Nat} (hk : k < c) :
    4 ≤ (nestPre m (encWalk D m f) e c a k .empty).size := by
  unfold nestPre nestBefore
  refine Nat.le_trans ?_ (patch_size _ _ _)
  refine Nat.le_trans ?_ (fold_mono _ (fun o x => Nat.le_trans (patch_size _ _ _) (walk_size D m f _ _ _)) _ _)
  simp [EncodeComposes.holeBytes_size]; omega

/-- At a call of a variable field the walk state holds pass 1, with the field's hole. -/
theorem var_pre_size {D : Descriptor} {m : Memory} {f v k : Nat} {fs : List TypeField} (hk : k < fs.length)
    (hv : fieldVariable fs[k] = true) : 4 ≤ (varPre (encWalk D m f) v fs k .empty).size := by
  unfold varPre varBefore
  refine Nat.le_trans ?_ (patch_size _ _ _)
  refine Nat.le_trans ?_ (fold_mono _ (fun o x => ?_) _ _)
  · have hg : ∀ o x, o.size ≤ (fixedStep (encWalk D m f) v o x).size := by
      intro o x; unfold fixedStep; split
      · simp
      · exact walk_size D m f _ _ _
    have := fold_at (fixedStep (encWalk D m f) v) hg fs k hk .empty
    unfold fixedStep at this
    rw [if_pos hv] at this
    unfold encFixedPass
    refine Nat.le_trans ?_ this
    simp [EncodeComposes.holeBytes_size]
  · unfold varStep; split
    · exact Nat.le_trans (patch_size _ _ _) (walk_size D m f _ _ _)
    · exact Nat.le_refl _

/-- At every call of the walk the walk state plus the child's encoding is not empty. -/
theorem call_pos {D : Descriptor} {m : Memory} (hN : AllValid D) (hne : D.NoEmptyVector) {f i : Nat} {s : SlotRef}
    (hi : i < D.nodesCount) {j : Nat} {t : SlotRef} {pre : ByteArray}
    (hc : EncCall D m (encWalk D m f) i s .empty j t pre) {cb : ByteArray} (h : encodeValue D m j t = .ok cb) :
    0 < pre.size + cb.size := by
  cases hc with
  | elemFixed hb hs hbk hk =>
    obtain ⟨c, hcn⟩ := node_of_encode h
    rw [EncodeComposes.nodeRec_of hcn] at hs
    unfold elemSlot at h
    have := fixed_size hN hne hcn hs h
    omega
  | elemVar hb hs hk =>
    rename_i c a k
    have := nest_pre_size (D := D) (m := m) (f := f) (e := j) (a := a) hk
    omega
  | fieldVar hb hk hv =>
    rename_i v k
    have := var_pre_size (D := D) (m := m) (f := f) (v := v) hk hv
    omega
  | fieldFixed hb hk hv =>
    rename_i v k
    obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
    have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
    have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
    rw [hrec] at hco
    obtain ⟨fs, hfs, _, hrecs, _⟩ := EncodeComposes.container_facts D hN i n hn hco
    have heq : fieldRecs D (nodeRec D i) = fs := by rw [hrec]; exact EncodeComposes.fieldRecs_eq D n fs hfs
    have hk' : k < fs.length := by rw [← heq]; exact hk
    rw [List.getElem_of_eq heq hk] at hv h
    obtain ⟨c, hcn, _, hvar, _⟩ := hrecs k hk'
    have hcs : c.sszSize ≠ 0 := by
      intro h0; rw [hvar] at hv; simp [h0] at hv
    unfold fieldSlot at h
    have := fixed_size hN hne hcn hcs h
    omega

section
local notation "Elen" => Ssz.Contract.EncodeValue.encodedLength
variable {m : Memory} {a : EncodeCall.EArgs} {j : Nat} {t : SlotRef} {pre : ByteArray}

/-- At a recursive call, the walk state plus the child's encoding is not empty. -/
theorem call_pre_cb_pos (he : Ssz.Contract.EncodeValue.entry m a) (hc : ParentCall m a j t pre) {cb : ByteArray}
    (hcb : encodeValue (descriptorAt m a.desc) m j t = .ok cb) : 0 < pre.size + cb.size := by
  obtain ⟨hx, _, _, _, hsv, _⟩ := id he
  have hdv : DescriptorValid m a.desc := hx.1
  have hsv' : SlotValid (descriptorAt m a.desc) m (Ssz.Contract.EncodeValue.nodeIndex m a)
    (Ssz.Contract.EncodeValue.slotRef m a) := hsv
  exact call_pos hdv.2.2.2.2.2.2.2.2.1 hdv.2.2.2.2.2.2.2.2.2.2.2.1 hsv'.1 hc hcb

/-- At a recursive call, the parent's encoding is not empty. -/
theorem call_len_pos (he : Ssz.Contract.EncodeValue.entry m a) (hc : ParentCall m a j t pre) : 0 < Elen m a := by
  obtain ⟨cb, hcb, _, _, hroom, _⟩ := child_walk he hc
  have := call_pre_cb_pos he hc hcb
  omega

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
