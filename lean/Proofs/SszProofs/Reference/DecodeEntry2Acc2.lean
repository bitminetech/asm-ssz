import SszProofs.Reference.DecodeEntry2Acc

/-!
`AccOk` for containers and for one step (`acc_step`), and at every depth (`aWalk_eq`).
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 v N : Nat}

/-- A field's place in its container: in the in-place storage of a fixed-size container,
in the fixed part of a variable-size one; a variable-size field takes 16 bytes. -/
theorem field_room (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (f : TypeField) (hf : f ∈ fs) (hfn : f.node < D.nodesCount) :
    (n.sszSize ≠ 0 → f.memOffset + (nodeRec D f.node).memSize ≤ n.memSize) ∧
      (n.sszSize = 0 → f.memOffset + (nodeRec D f.node).memSize ≤ n.valueFixed) ∧
      ((nodeRec D f.node).sszSize = 0 → (nodeRec D f.node).memSize = 16) := by
  obtain ⟨k, hk', hkk⟩ := List.mem_iff_getElem.mp hf
  have hcn := node_of_lt hfn
  have hcf := ChildBuild.container_field D hN i n hn hk fs hfs k hk' (nodeRec D f.node) (by rw [hkk]; exact hcn)
  rw [hkk] at hcf
  refine ⟨hcf.1, hcf.2.1, fun h0 => ?_⟩
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨fd, hfd1, hfd2⟩ := field_wf D i n hn hk dd hdd hw fs hfs f hf
  exact (ChildBuild.var_node D hN hE _ _ hcn h0 (DecodeComposes.var_kinds hN _ _ _ hfd1 hfd2 _ hcn h0)).1

theorem bodies_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer) (hn0 : n.sszSize = 0)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧ (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0))
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : AgreeA D m e pos0 v N F c) (vv : Nat)
    (hvv : v ≤ vv) (spans : List (TypeField × Nat × Nat))
    (hsp : ∀ x ∈ spans, x.1 ∈ fs ∧ fieldVariable x.1 = true ∧ x.2.2 - x.2.1 < 2 ^ 64)
    (st st' : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e ∧ v ≤ st.next ∧ vv + n.valueFixed ≤ st.next)
    (hacc : decBodies (decWalk D m e F) vv spans st = .ok st') (hst' : st'.next ≤ N) :
    decBodies c vv spans st = decBodies (decWalk D m e F) vv spans st ∧ st.next ≤ st'.next := by
  unfold decBodies at hacc ⊢
  have hcall : ∀ (s' : DState) (x : TypeField × Nat × Nat), x ∈ spans →
      (pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v ≤ s'.next ∧ vv + n.valueFixed ≤ s'.next) →
      CallOk D e pos0 F x.1.node ⟨vv + x.1.memOffset, vv, formPlace⟩ (x.2.2 - x.2.1) s' := by
    intro s' x hx hI'
    obtain ⟨hf, hfv, hspan⟩ := hsp x hx
    obtain ⟨hlt, hlt2, hfv'⟩ := hff x.1 hf
    exact ⟨⟨entry_field_var D hN hE e i n hn hk hwf fs hfs x.1 hf (hfv'.mp hfv) vv s' hI'.2.1 hI'.2.2.2,
      hI'.1, hb.1, hb.2, Or.inl hspan⟩, by
      show 2 * (D.nodesCount - x.1.node) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; omega⟩
  refine foldlM_acc (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v ≤ s'.next ∧ vv + n.valueFixed ≤ s'.next)
    _ _ _ st st' hI hacc ?_ ?_
  · intro s' x s1 hx hI' hw
    obtain ⟨f, start, stop⟩ := x
    have hco := hcall s' _ hx hI'
    have h1 := acc_pos hN hE _ _ _ _ _ _ hco hw
    have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' s1 hco.1.1 rfl hco.2 hw
    exact ⟨⟨h1.1, h1.2, by omega, by omega⟩, h2⟩
  · intro s' x s1 hx hI' hw hle
    obtain ⟨f, start, stop⟩ := x
    have hco := hcall s' _ hx hI'
    obtain ⟨hf, hfv, _⟩ := hsp _ hx
    have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' s1 hco.1.1 rfl hco.2 hw
    have hvar : (nodeRec D f.node).sszSize = 0 := (hff f hf).2.2.mp hfv
    obtain ⟨_, hr2, hr3⟩ := field_room hN hE i n hn hk hwf fs hfs f hf (hff f hf).2.1
    have hr := hr2 hn0
    rw [hr3 hvar] at hr
    apply hc
    refine ⟨hco, ⟨s1, hw, Or.inr (by omega)⟩, by dsimp only; omega, ?_, fun _ _ => hI'.2.2.1⟩
    unfold inPlaceOf
    rw [if_pos rfl, if_neg (show ¬(nodeRec D f.node).sszSize ≠ 0 by rw [hvar]; decide)]
    dsimp only; omega

theorem fields_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hk : (nodeRec D i).kind = kindContainer) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (c : DecChild) (hc : AgreeA D m e pos0 v N F c) (vv scope : Nat)
    (hsc : scope < 2 ^ 64 ∨ scope = (nodeRec D i).sszSize) (st st' : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) (hvv : v ≤ vv)
    (hroom : ((nodeRec D i).sszSize ≠ 0 → vv + (nodeRec D i).memSize ≤ N) ∧
      ((nodeRec D i).sszSize = 0 → vv + (nodeRec D i).valueFixed ≤ st.next))
    (hacc : decFields D m (decWalk D m e F) (nodeRec D i) vv scope e st = .ok st')
    (hst' : (nodeRec D i).sszSize = 0 → st'.next ≤ N) :
    decFields D m c (nodeRec D i) vv scope e st = decFields D m (decWalk D m e F) (nodeRec D i) vv scope e st := by
  have hn := node_of_lt hi
  obtain ⟨fs, hfs, _, hrec, _, hvar⟩ := EncodeComposes.container_facts D hN i _ hn hk
  have hfr := EncodeComposes.fieldRecs_eq D _ fs hfs
  have hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧
      (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨cn, hcn, hlt, hfv, _⟩ := hrec k hk'
    rw [EncodeComposes.nodeRec_of hcn, hfv]
    exact ⟨hlt, MerkleReaders.node_lt hcn, by simp⟩
  have hfixcall : ∀ (s' : DState) (f : TypeField), f ∈ fs → fieldVariable f ≠ true →
      (pos0 ≤ s'.pos ∧ s'.pos ≤ e) →
      CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (nodeRec D f.node).sszSize s' := by
    intro s' f hf hv hP
    have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv ((hff f hf).2.2.mpr h0)
    exact ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx vv s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
      show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; have := (hff f hf).1; omega⟩
  unfold decFields at hacc ⊢
  dsimp only at hacc ⊢
  rw [hfr] at hacc ⊢
  cases hst1 : decFixedPass D (decWalk D m e F) vv e fs st with
  | error c' => rw [hst1] at hacc; cases hacc
  | ok st1 =>
  rw [hst1] at hacc
  dsimp only at hacc
  have hst1' := hst1
  unfold decFixedPass at hst1'
  obtain ⟨hP1, hn1, _⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ (EncodeComposes.fw D) fs st st1
    ⟨hI.1, hI.2⟩ (by
      intro s' f hf hP s2 hw2
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true] at hw2
        split at hw2
        · cases hw2
        · simp only [Except.ok.injEq] at hw2
          subst hw2
          have h0 := (hff f hf).2.2.mp hv
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
          simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2
        have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv ((hff f hf).2.2.mpr h0)
        have hcall : CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (nodeRec D f.node).sszSize s' :=
          ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx vv s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; have := (hff f hf).1; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨f1, f2⟩ := fixed_acc hN hE _ _ _ _ _ _ hcall hfx hw2
        refine ⟨⟨a1, a2⟩, f1, ?_⟩
        rw [f2]; simp [EncodeComposes.fw, EncodeComposes.headOf, hfx]) hst1'
  -- the spans of the bodies
  have hspans : ∀ (f0 : TypeField) (rest : List TypeField), fs.filter fieldVariable = f0 :: rest →
      (nodeRec D i).sszSize = 0 ∧ scope < 2 ^ 64 ∧
      ∀ x ∈ varSpans m st.pos scope (f0 :: rest), x.1 ∈ fs ∧ fieldVariable x.1 = true ∧ x.2.2 - x.2.1 < 2 ^ 64 := by
    intro f0 rest hfl
    have hf0 : f0 ∈ fs.filter fieldVariable := by rw [hfl]; simp
    have hf0' := List.mem_filter.mp hf0
    have hn0 : (nodeRec D i).sszSize = 0 := by
      obtain ⟨k, hk', hkk⟩ := List.mem_iff_getElem.mp hf0'.1
      apply hvar
      refine ⟨k, hk', ?_⟩
      rw [hkk]
      exact (hff f0 hf0'.1).2.2.mp hf0'.2
    have hsc' : scope < 2 ^ 64 := by rcases hsc with h | h <;> omega
    refine ⟨hn0, hsc', fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := varSpans_mem m st.pos scope _ x hx
    have h1' : x.1 ∈ fs.filter fieldVariable := by rw [hfl]; exact h1
    have h1'' := List.mem_filter.mp h1'
    refine ⟨h1''.1, h1''.2, ?_⟩
    rcases h2 with h2 | h2 <;> omega
  -- `cursor.next` after pass 1 is at most `N`
  have hfin : st1.next ≤ st'.next := by
    cases hfl : fs.filter fieldVariable with
    | nil =>
      rw [hfl] at hacc
      dsimp only at hacc
      split at hacc
      · cases hacc
      · simp only [Except.ok.injEq] at hacc; subst hacc; exact Nat.le_refl _
    | cons f0 rest =>
      rw [hfl] at hacc
      dsimp only at hacc
      split at hacc; · cases hacc
      cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
      | error c' => rw [hcs] at hacc; cases hacc
      | ok u =>
        rw [hcs] at hacc
        dsimp only at hacc
        obtain ⟨hn0, _, hsp⟩ := hspans f0 rest hfl
        exact (bodies_acc hN hE hb i _ hn hk hn0 hwf fs hfs hff F hF c hc vv hvv _ hsp st1 st'
          ⟨hP1.1, hP1.2, by have := hroom.2 hn0; omega, by have := hroom.2 hn0; omega⟩ hacc (hst' hn0)).2
  -- pass 1
  have hpass : decFixedPass D c vv e fs st = decFixedPass D (decWalk D m e F) vv e fs st := by
    unfold decFixedPass at hst1 ⊢
    refine (foldlM_acc (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ st.next ≤ s'.next)
      _ _ fs st st1 ⟨hI.1, hI.2, Nat.le_refl _⟩ hst1 ?_ ?_).1
    · intro s' f s1 hf hP hw2
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true] at hw2
        split at hw2
        · cases hw2
        · simp only [Except.ok.injEq] at hw2
          subst hw2
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega, hP.2.2⟩, Nat.le_refl _⟩
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2
        have hco := hfixcall s' f hf hv ⟨hP.1, hP.2.1⟩
        have h1 := acc_pos hN hE _ _ _ _ _ _ hco hw2
        have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' s1 hco.1.1 rfl hco.2 hw2
        exact ⟨⟨h1.1, h1.2, by omega⟩, h2⟩
    · intro s' f s1 hf hP hw2 hle
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true]
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2 ⊢
        have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv ((hff f hf).2.2.mpr h0)
        have hco := hfixcall s' f hf hv ⟨hP.1, hP.2.1⟩
        have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' s1 hco.1.1 rfl hco.2 hw2
        obtain ⟨hr1, hr2, _⟩ := field_room hN hE i _ hn hk hwf fs hfs f hf (hff f hf).2.1
        have hroomf : vv + f.memOffset + (nodeRec D f.node).memSize ≤ N := by
          by_cases hn0 : (nodeRec D i).sszSize = 0
          · have := hr2 hn0; have := hroom.2 hn0; have := hst' hn0; omega
          · have := hr1 hn0; have := hroom.1 hn0; omega
        apply hc
        refine ⟨hco, ⟨s1, hw2, Or.inl hfx⟩, by dsimp only; omega, ?_, fun _ h => absurd h hfx⟩
        unfold inPlaceOf
        rw [if_pos rfl, if_pos hfx]
        dsimp only; omega
  rw [hpass, hst1]
  dsimp only
  cases hfl : fs.filter fieldVariable with
  | nil => rfl
  | cons f0 rest =>
    rw [hfl] at hacc
    dsimp only at hacc ⊢
    split
    · rfl
    · rename_i hfo
      rw [if_neg hfo] at hacc
      cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
      | error c' => rfl
      | ok u =>
        rw [hcs] at hacc
        dsimp only at hacc ⊢
        obtain ⟨hn0, _, hsp⟩ := hspans f0 rest hfl
        exact (bodies_acc hN hE hb i _ hn hk hn0 hwf fs hfs hff F hF c hc vv hvv _ hsp st1 st'
          ⟨hP1.1, hP1.2, by have := hroom.2 hn0; omega, by have := hroom.2 hn0; omega⟩ hacc (hst' hn0)).1

end Ssz.Proofs.Reference.DecodeEntry2
