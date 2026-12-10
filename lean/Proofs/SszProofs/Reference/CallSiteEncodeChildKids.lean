import SszProofs.Reference.CallSiteEncodeChildRel
import SszProofs.Reference.ChildFields

/-!
Call-site lemmas, part 7f: a child value that a reader reads has the walk's bytes `cb`
and the reference's verdict, and the walk at the parent's fuel appends exactly `cb`.

`fuelC D` is the fuel of the recursive calls inside the top call (`valueFuel D` is
`fuelC D + 1`). `ChildOk D m j t cb ok`: the reference gives `verdict ok cb` (the bytes
`cb`, or `RANGE`) for node `j` at slot `t`, the walk with `fuelC D` levels appends `cb`
to any walk state, the walk with refusals gives `verdict ok` of the same bytes, and the
walk's bytes at the contract's fuel are `cb`. One lemma per slot form of a child:
- `fixed_kid`: in-place storage of a fixed-size type (`readFixed`);
- `part_kid`: a `PartRef` of a variable-size type (`readPart`);
- `nest_kid`: a nested value with a size header (`readVar`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes EthLib.Serialization.Ssz

/-- The fuel of the calls inside the top call of the walk. -/
def fuelC (D : Descriptor) : Nat := 4 * D.nodesCount + 7

theorem valueFuel_eq (D : Descriptor) : valueFuel D = fuelC D + 1 := rfl

/-- The reference gives `verdict ok cb` for the child, the walk at `fuelC` appends `cb`,
the walk with refusals gives the same verdict, and the contract's walk gives `cb`. -/
def ChildOk (D : Descriptor) (m : Memory) (j : Nat) (t : SlotRef) (cb : ByteArray) (ok : Bool) : Prop :=
  encodeValue D m j t = EncodeComposes.verdict ok cb ∧ (∀ o, encWalk D m (fuelC D) j t o = o ++ cb) ∧
    (∀ o, encWalkC D m (fuelC D) j t o = EncodeComposes.verdict ok (o ++ cb)) ∧ encodeWalk D m j t = cb

/-! ## The EthLib type at the contract fuel -/

theorem mapM_some_cons {α β : Type} (g : α → Option β) (a : α) (l : List α) (bs : List β)
    (h : (a :: l).mapM g = some bs) : ∃ b rest, g a = some b ∧ l.mapM g = some rest ∧ bs = b :: rest := by
  rw [List.mapM_cons] at h
  cases ha : g a with
  | none => simp [ha] at h
  | some b =>
    cases hl : l.mapM g with
    | none => simp [ha, hl] at h
    | some rest =>
      simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, bind, pure] at h
      exact ⟨b, rest, rfl, rfl, h.symm⟩

theorem desc_up (D : Descriptor) : ∀ (g j : Nat) (d : Desc), D.desc g j = some d → D.desc (g + 1) j = some d
  | 0, _, _, h => by simp [Descriptor.desc] at h
  | g + 1, j, d, h => by
    cases hn : D.node? j with
    | none => simp [Descriptor.desc, hn] at h
    | some n =>
      rw [desc_succ D g j n hn] at h
      rw [desc_succ D (g + 1) j n hn]
      split at h
      · rw [if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption),
          if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption),
          if_neg (by assumption), if_pos (by assumption)]; exact h
      rename_i k1 k2 k3 k4 k5 k6
      rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6]
      split at h
      · rename_i k7
        rw [if_pos k7]
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨ed, hed, rfl⟩ := h
        exact ⟨ed, desc_up D g _ ed hed, rfl⟩
      rename_i k7
      rw [if_neg k7]
      split at h
      · rename_i k8
        rw [if_pos k8]
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨ed, hed, rfl⟩ := h
        exact ⟨ed, desc_up D g _ ed hed, rfl⟩
      rename_i k8
      rw [if_neg k8]
      split at h
      · rename_i k9
        rw [if_pos k9]
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨fs, hfs, ds, hds, rfl⟩ := h
        refine ⟨fs, hfs, ds, ?_, rfl⟩
        have key : ∀ (l : List TypeField) (out : List Desc), l.mapM (fun f => D.desc g f.node) = some out →
            l.mapM (fun f => D.desc (g + 1) f.node) = some out := by
          intro l
          induction l with
          | nil => intro out h; simpa using h
          | cons f rest ih =>
            intro out h
            obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_some_cons _ _ _ _ h
            rw [List.mapM_cons, desc_up D g _ b hb, ih bs hbs]; rfl
        exact key fs ds hds
      · exact absurd h (by simp)

theorem descOf_lift (D : Descriptor) (g j : Nat) (d : Desc) (hg : g ≤ D.fuel) (h : D.desc g j = some d) :
    D.descOf j = some d := by
  unfold Descriptor.descOf
  have key : ∀ k, D.desc (g + k) j = some d := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [← Nat.add_assoc]; exact desc_up D _ j d ih
  rw [show D.fuel = g + (D.fuel - g) by omega]
  exact key _

theorem encode_of (D : Descriptor) (m : Memory) (j : Nat) (t : SlotRef) (dd : Desc) (x : Value)
    (hd : D.descOf j = some dd) (hv : Contract.L0.slotValue D m j t = some x) :
    encodeValue D m j t = V010Encode.serialize dd x := by
  unfold encodeValue
  rw [hd, hv]; rfl

/-! ## The three slot forms -/

section
variable {D : Descriptor} {m : Memory} (hN : AllValid D) (hne : D.NoEmptyVector)
include hN hne

/-- A fixed-size child in place: never refused. -/
theorem fixed_kid {r j p q g : Nat} {x : Value} {dd : Desc}
    (hr : readFixed D m r j p = some x) (hrl : r ≤ fuelC D) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel) :
    ∃ cb, ChildOk D m j ⟨p, q, formPlace⟩ cb true ∧ cb.size = (nodeRec D j).sszSize := by
  obtain ⟨c, hc, hcs⟩ := readFixed_node D m r j p x hr
  obtain ⟨hF, _⟩ := EncodeComposes.all_ok D m hN hne r
  obtain ⟨_, cb, hser, hsz, hw⟩ := hF j p x g dd hr hd
  have hl := ChildRead.fixed_lift D m r (valueFuel D) j p x (by rw [valueFuel_eq]; omega) hr
  have hsv : Contract.L0.slotValue D m j ⟨p, q, formPlace⟩ = some x := by
    simp [Contract.L0.slotValue, hc, hcs, hl]
  refine ⟨cb, ⟨?_, fun o => (hw (fuelC D) hrl q o).1, fun o => (hw (fuelC D) hrl q o).2, ?_⟩, hsz⟩
  · rw [encode_of D m j _ dd x (descOf_lift D g j dd hg hd) hsv, hser.1]
  · have := (hw (valueFuel D) (by rw [valueFuel_eq]; omega) q .empty).1
    rw [EncodeComposes.empty_append] at this
    exact this

theorem part_kid {r j p q g cap : Nat} {x : Value} {dd : Desc}
    (hr : readPart D m r j (q + partOffset m p) cap (partCount m p) = some x) (hrl : r ≤ fuelC D)
    (hcap : cap ≤ 2 ^ 64 - (q + partOffset m p)) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel) :
    ∃ cb ok, ChildOk D m j ⟨p, q, formPlace⟩ cb ok := by
  cases hc : D.node? j with
  | none =>
    cases r with
    | zero => simp [readPart] at hr
    | succ r => rw [readPart, hc] at hr; cases hr
  | some c =>
  obtain ⟨hcs, _⟩ := ChildFields.part_kind D m r j _ cap _ x c hc hr
  obtain ⟨_, hP, _⟩ := EncodeComposes.all_ok D m hN hne r
  obtain ⟨_, cb, ok, hser, _, hw⟩ := hP j _ cap _ x g dd hr hd
  have hl := ChildRead.part_lift D m r (valueFuel D) j _ cap (2 ^ 64 - (q + partOffset m p)) _ x
    (by rw [valueFuel_eq]; omega) hcap hr
  have hsv : Contract.L0.slotValue D m j ⟨p, q, formPlace⟩ = some x := by
    simpa [Contract.L0.slotValue, hc, hcs] using hl
  have hcs' : (nodeRec D j).sszSize = 0 := by rw [EncodeComposes.nodeRec_of hc]; exact hcs
  have hf : fuelC D = (fuelC D - 1) + 1 := by unfold fuelC; omega
  refine ⟨cb, ok, ?_, fun o => ?_, fun o => ?_, ?_⟩
  · rw [encode_of D m j _ dd x (descOf_lift D g j dd hg hd) hsv, hser.1]
  · rw [hf, EncodeComposes.walk_place_part D m (fuelC D - 1) j p q o hcs']
    exact (hw (fuelC D - 1) (by omega) p q o rfl rfl).1
  · rw [hf, EncodeComposes.walkC_place_part D m (fuelC D - 1) j p q o hcs']
    exact (hw (fuelC D - 1) (by omega) p q o rfl rfl).2
  · unfold encodeWalk
    rw [valueFuel_eq, EncodeComposes.walk_place_part D m (fuelC D) j p q _ hcs']
    have := (hw (fuelC D) (by omega) p q .empty rfl rfl).1
    rw [EncodeComposes.empty_append] at this
    exact this

theorem nest_kid {r j p g : Nat} {c : TypeNode} {x : Value} {dd : Desc}
    (hc : D.node? j = some c) (hcs : c.sszSize = 0) (hvf : c.valueFixed ≤ u64At m p)
    (hr : readVar D m r j p (u64At m p) = some x) (hrl : r ≤ fuelC D) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel) :
    ∃ cb ok, ChildOk D m j ⟨p, p, formNested⟩ cb ok := by
  obtain ⟨_, _, hV, _⟩ := EncodeComposes.all_ok D m hN hne r
  obtain ⟨_, cb, ok, hser, _, hw⟩ := hV j p _ x g dd hr hd
  have hl := ChildRead.var_lift D m r (valueFuel D) j p _ x (by rw [valueFuel_eq]; omega) hr
  have hne' : formNested ≠ formPlace := by decide
  have hsv : Contract.L0.slotValue D m j ⟨p, p, formNested⟩ = some x := by
    simp [Contract.L0.slotValue, hc, hcs, hvf, hl, hne']
  refine ⟨cb, ok, ?_, fun o => (hw (fuelC D) hrl p formNested o (by decide)).1,
    fun o => (hw (fuelC D) hrl p formNested o (by decide)).2, ?_⟩
  · rw [encode_of D m j _ dd x (descOf_lift D g j dd hg hd) hsv, hser.1]
  · have := (hw (valueFuel D) (by rw [valueFuel_eq]; omega) p formNested .empty (by decide)).1
    rw [EncodeComposes.empty_append] at this
    exact this

end

/-! ## Entry `k` of a run of nested values -/

theorem seq_get (D : Descriptor) (m : Memory) : ∀ (cnt r e a cap : Nat) (vs : List Value),
    readNestedSeq D m r e a cap cnt = some vs → vs.length = cnt ∧
      ∀ k (h : k < vs.length), ∃ r', r' < r ∧ ∃ cap',
        readNested D m r' e (walkFrom m k a) cap' = some (vs[k], u64At m (walkFrom m k a)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro r e a cap vs h
    cases r with
    | zero => simp [readNestedSeq] at h
    | succ r =>
      rw [readNestedSeq_zero] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | succ cnt ih =>
    intro r e a cap vs h
    cases r with
    | zero => simp [readNestedSeq] at h
    | succ r =>
    rw [readNestedSeq_succ] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨x, s⟩, hx, rest, hrest, rfl⟩ := h
    obtain ⟨_, _, _, _, hs, _⟩ := ChildRead.nested_facts D m r e a cap x s hx
    obtain ⟨hl, hk⟩ := ih (r + 1) e (a + s) (cap - s) rest hrest
    refine ⟨by simp [hl], ?_⟩
    intro k hk1
    cases k with
    | zero =>
      refine ⟨r, by omega, cap, ?_⟩
      simp only [walkFrom, List.getElem_cons_zero]
      rw [← hs]; exact hx
    | succ k =>
      obtain ⟨r', hr', cap', h'⟩ := hk k (by simpa using hk1)
      have hwk : walkFrom m (k + 1) a = walkFrom m k (a + s) := by rw [hs]; rfl
      refine ⟨r', by omega, cap', ?_⟩
      rw [hwk]
      simpa using h'

end Ssz.Proofs.Reference.CallSite.EncodeChild
