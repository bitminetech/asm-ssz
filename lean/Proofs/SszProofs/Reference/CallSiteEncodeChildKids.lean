import SszProofs.Reference.CallSiteEncodeChildRel
import SszProofs.Reference.ChildFields

/-!
Call-site lemmas, part 7f: a child value that a reader reads is a child the reference
encodes, and the walk at the parent's fuel appends exactly that encoding.

`fuelC D` is the fuel of the recursive calls inside the top call (`valueFuel D` is
`fuelC D + 1`). `ChildOk D m j t cb`: the reference encodes node `j` at slot `t` as `cb`,
and the walk with `fuelC D` levels appends `cb` to any walk state. One lemma per slot
form of a child:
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

/-- The reference encodes the child as `cb`, and the walk at `fuelC` appends `cb`. -/
def ChildOk (D : Descriptor) (m : Memory) (j : Nat) (t : SlotRef) (cb : ByteArray) : Prop :=
  encodeValue D m j t = .ok cb ∧ ∀ o, encWalk D m (fuelC D) j t o = o ++ cb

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

theorem encode_of (D : Descriptor) (m : Memory) (j : Nat) (t : SlotRef) (dd : Desc) (x : Value) (cb : ByteArray)
    (hd : D.descOf j = some dd) (hv : Contract.L0.slotValue D m j t = some x)
    (hser : EthLib.Serialization.Ssz.serialize dd x = .ok cb) : encodeValue D m j t = .ok cb := by
  unfold encodeValue
  rw [hd, hv]
  exact (withCodes_ok _ _).mpr hser

/-! ## The three slot forms -/

section
variable {D : Descriptor} {m : Memory} (hN : AllValid D) (hne : D.NoEmptyVector)
include hN hne

theorem fixed_kid {r j p q g : Nat} {x : Value} {dd : Desc} {cb : ByteArray}
    (hr : readFixed D m r j p = some x) (hrl : r ≤ fuelC D) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel)
    (hser : EthLib.Serialization.Ssz.serialize dd x = .ok cb) : ChildOk D m j ⟨p, q, formPlace⟩ cb := by
  obtain ⟨c, hc, hcs⟩ := readFixed_node D m r j p x hr
  obtain ⟨hF, _⟩ := EncodeComposes.all_ok D m hN hne r
  refine ⟨encode_of D m j _ dd x cb (descOf_lift D g j dd hg hd) ?_ hser,
    fun o => ((hF j p x g dd hr hd).2 cb hser).2 (fuelC D) hrl q o⟩
  have hl := ChildRead.fixed_lift D m r (valueFuel D) j p x (by rw [valueFuel_eq]; omega) hr
  simp [Contract.L0.slotValue, hc, hcs, hl]

theorem part_kid {r j p q g cap : Nat} {x : Value} {dd : Desc} {cb : ByteArray}
    (hr : readPart D m r j (q + partOffset m p) cap (partCount m p) = some x) (hrl : r ≤ fuelC D)
    (hcap : cap ≤ 2 ^ 64 - (q + partOffset m p)) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel)
    (hser : EthLib.Serialization.Ssz.serialize dd x = .ok cb) : ChildOk D m j ⟨p, q, formPlace⟩ cb := by
  cases hc : D.node? j with
  | none =>
    cases r with
    | zero => simp [readPart] at hr
    | succ r => rw [readPart, hc] at hr; cases hr
  | some c =>
  obtain ⟨hcs, _⟩ := ChildFields.part_kind D m r j _ cap _ x c hc hr
  obtain ⟨_, hP, _⟩ := EncodeComposes.all_ok D m hN hne r
  refine ⟨encode_of D m j _ dd x cb (descOf_lift D g j dd hg hd) ?_ hser, fun o => ?_⟩
  · have hl := ChildRead.part_lift D m r (valueFuel D) j _ cap (2 ^ 64 - (q + partOffset m p)) _ x
      (by rw [valueFuel_eq]; omega) hcap hr
    simp [Contract.L0.slotValue, hc, hcs, hl]
  · have hf : fuelC D = (fuelC D - 1) + 1 := by unfold fuelC; omega
    rw [hf, EncodeComposes.walk_place_part D m (fuelC D - 1) j p q o (by rw [EncodeComposes.nodeRec_of hc]; exact hcs)]
    exact (hP j _ cap _ x g dd hr hd).2 cb hser (fuelC D - 1) (by omega) p q o rfl rfl

theorem nest_kid {r j p g : Nat} {c : TypeNode} {x : Value} {dd : Desc} {cb : ByteArray}
    (hc : D.node? j = some c) (hcs : c.sszSize = 0) (hvf : c.valueFixed ≤ u64At m p)
    (hr : readVar D m r j p (u64At m p) = some x) (hrl : r ≤ fuelC D) (hd : D.desc g j = some dd) (hg : g ≤ D.fuel)
    (hser : EthLib.Serialization.Ssz.serialize dd x = .ok cb) : ChildOk D m j ⟨p, p, formNested⟩ cb := by
  obtain ⟨_, _, hV, _⟩ := EncodeComposes.all_ok D m hN hne r
  refine ⟨encode_of D m j _ dd x cb (descOf_lift D g j dd hg hd) ?_ hser,
    fun o => (hV j p _ x g dd hr hd).2 cb hser (fuelC D) hrl p formNested o (by decide)⟩
  have hl := ChildRead.var_lift D m r (valueFuel D) j p _ x (by rw [valueFuel_eq]; omega) hr
  have hne' : formNested ≠ formPlace := by decide
  simp [Contract.L0.slotValue, hc, hcs, hvf, hl, hne']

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
      simp only [readNestedSeq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | succ cnt ih =>
    intro r e a cap vs h
    cases r with
    | zero => simp [readNestedSeq] at h
    | succ r =>
    simp only [readNestedSeq, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨x, s⟩, hx, rest, hrest, rfl⟩ := h
    obtain ⟨_, _, _, _, hs, _⟩ := ChildRead.nested_facts D m r e a cap x s hx
    obtain ⟨hl, hk⟩ := ih r e (a + s) (cap - s) rest hrest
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
