import SszProofs.Reference.CallSiteDecodeRel
import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.FrameCodecWalk

/-!
Call-site lemmas, decode part 2: the walk at a call against the reference of the call.

- `walk_same`: two `CallOk` calls of the same node, slot and scope from states with the same
  `cursor.pos` and `cursor.next` (any fuel, any stores so far) have the same verdict and, on
  acceptance, the same `cursor.pos` and `cursor.next` (`SameRun`). So the call the caller's
  walk makes at fuel `F` from its state `st'` and the walk the callee's contract runs (fuel
  `valueFuel`, no stores) agree.
- `ref_walk`: the reference `decodeValue` of a `CallOk` call and the walk from that call
  (`SameRun` read through `DecodeComposes`).
- `ref_region`: every byte the reference writes lies in the call's natural region: its
  in-place storage, or `[cursor.next, r.next)` in place, or `[slot.p, r.next)` nested or top.
-/

namespace Ssz.Proofs.Reference.CallSite.DecodeRef

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.Frame

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

theorem needW_le {i : Nat} (s : SlotRef) (hi : i < D.nodesCount) : needW D i s ≤ valueFuel D := by
  unfold needW valueFuel
  have : (if s.form = formPlace then 1 else 0) ≤ 1 := by split <;> omega
  omega

theorem after_unique {i : Nat} {s : SlotRef} {nx : Nat} {v : Value} {a b : Nat} (ha : After D i s nx v a)
    (hb : After D i s nx v b) : a = b := by
  unfold After at ha hb
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at ha hb
    by_cases hs : (nodeRec D i).sszSize ≠ 0
    · rw [if_pos hs] at ha hb
      rw [ha.1, hb.1]
    · rw [if_neg hs] at ha hb
      obtain ⟨p1, h1, e1, _⟩ := ha
      obtain ⟨p2, h2, e2, _⟩ := hb
      rw [e1, e2, imgP_uniq h1 h2]
  · rw [if_neg hpl] at ha hb
    obtain ⟨i1, h1, e1, _⟩ := ha
    obtain ⟨i2, h2, e2, _⟩ := hb
    rw [e1, e2, imgV_uniq h1 h2]

/-- Two `CallOk` calls with the same node, slot, scope, `cursor.pos` and `cursor.next`. -/
theorem walk_same {m : Memory} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F1 F2 i : Nat} {s : SlotRef} {scope : Nat}
    {st1 st2 : DState} (h1 : CallOk D e pos0 F1 i s scope st1) (h2 : CallOk D e pos0 F2 i s scope st2)
    (hp : st1.pos = st2.pos) (hn : st1.next = st2.next) :
    SameRun (decWalk D m e F1 i s scope st1) (decWalk D m e F2 i s scope st2) := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF1⟩ := h1
  have hF2 := h2.2
  have r1 := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F1 i s scope (st1.pos - pos0) D.fuel st1 dd hi hF1
    hform hdd hwd (by omega) (by omega)
  have r2 := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F2 i s scope (st1.pos - pos0) D.fuel st2 dd hi hF2
    hform hdd hwd (by omega) (by omega)
  cases hv : V010.deser dd (dat m pos0 e) (st1.pos - pos0) scope with
  | error c =>
    rw [hv] at r1 r2
    have e1 : decWalk D m e F1 i s scope st1 = .error c := r1
    have e2 : decWalk D m e F2 i s scope st2 = .error c := r2
    rw [e1, e2]
    exact ⟨fun _ => Iff.rfl, fun _ h => (by cases h)⟩
  | ok vp =>
    obtain ⟨v, rel'⟩ := vp
    rw [hv] at r1 r2
    obtain ⟨s1, e1, p1, _, a1⟩ := r1
    obtain ⟨s2, e2, p2, _, a2⟩ := r2
    rw [hn] at a1
    have hnx := after_unique a1 a2
    rw [e1, e2]
    refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun st h => ?_⟩
    cases h
    exact ⟨s2, rfl, by omega, hnx.symm⟩

/-- The reference of a `CallOk` call and the walk the caller makes at fuel `F` from its
state: the same refusal, and on acceptance the same `cursor.pos` and `cursor.next`. -/
theorem ref_walk {d : Nat} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hdv : DescriptorValid m d)
    (hD : descriptorAt m d = D) {F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (h : CallOk D e pos0 F i s scope st) :
    (∀ c, decodeValue D m i s scope st.pos st.next e = .error c ↔ decWalk D m e F i s scope st = .error c) ∧
    (∀ r, decodeValue D m i s scope st.pos st.next e = .ok r →
      ∃ st', decWalk D m e F i s scope st = .ok st' ∧ st'.pos = r.pos ∧ st'.next = r.next) := by
  obtain ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ := h
  subst hD
  obtain ⟨e1, o1⟩ := decodeComposes m d i s scope st.pos st.next e hdv hi hpe hform hwf hpart
  have hco : CallOk (descriptorAt m d) e pos0 (valueFuel (descriptorAt m d)) i s scope ⟨st.pos, st.next, []⟩ :=
    ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, needW_le s hi⟩
  have hsame := walk_same (m := m) hN hE hco ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ rfl rfl
  refine ⟨fun c => ?_, fun r hr => ?_⟩
  · rw [e1 c]; exact (hsame.1 c).symm
  · obtain ⟨s1, h1, p1, n1, _⟩ := o1 r hr
    obtain ⟨s2, h2, p2, n2⟩ := hsame.2 s1 h1
    exact ⟨s2, h2, by omega, by omega⟩

/-- Every byte the reference writes lies in the call's natural region. -/
theorem ref_region (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {i : Nat} {s : SlotRef}
    {scope pos next : Nat} (hi : i < D.nodesCount) (hform : FormOk D i s)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hpe : pos ≤ e)
    (r : Decoded) (hr : decodeValue D m i s scope pos next e = .ok r) :
    ∀ w ∈ r.writes, ∀ k, k < w.2.size →
      if s.form = formPlace then (s.p ≤ w.1 + k ∧ w.1 + k < s.p + inPlaceOf D i s) ∨
          (next ≤ w.1 + k ∧ w.1 + k < r.next)
      else s.p ≤ w.1 + k ∧ w.1 + k < r.next := by
  obtain ⟨dd, hdd, hwd⟩ := hwf
  have hn := node_of_lt hi
  unfold decodeValue at hr
  rw [hdd, hn] at hr
  dsimp only at hr
  cases hv : V010.deser dd (bytesAt m pos (e - pos)) 0 scope with
  | error c => rw [hv] at hr; cases hr
  | ok vp =>
    obtain ⟨v, used⟩ := vp
    rw [hv] at hr
    dsimp only at hr
    by_cases hpl : s.form = formPlace
    · rw [if_pos hpl] at hr
      by_cases hs : (nodeRec D i).sszSize ≠ 0
      · rw [if_pos hs] at hr
        cases hf : fixedImage D (valueFuel D) i v with
        | none => rw [hf] at hr; cases hr
        | some img =>
          rw [hf] at hr
          cases hr
          have res := walkOk_all (m := m) (pos0 := pos) hpe hN hE (valueFuel D) i s scope 0 D.fuel
            ⟨pos, next, []⟩ dd hi (needW_le s hi) hform hdd hwd (by simp) (by omega)
          have hv' : V010.deser dd (dat m pos e) 0 scope = .ok (v, used) := hv
          rw [hv'] at res
          obtain ⟨_, _, _, _, haft⟩ := res
          unfold After at haft
          rw [if_pos hpl, if_pos hs] at haft
          obtain ⟨_, img', hF, hsz⟩ := haft
          have : img = img' := by
            have h1 := hF (valueFuel D) (by unfold valueFuel; omega)
            rw [hf] at h1; exact Option.some.inj h1
          subst this
          intro w hw k hk
          simp only [List.mem_singleton] at hw
          subst hw
          rw [if_pos hpl]
          left
          have hin : inPlaceOf D i s = (nodeRec D i).memSize := by unfold inPlaceOf; rw [if_pos hpl, if_pos hs]
          rw [hin]; dsimp only at hk ⊢; omega
      · rw [if_neg hs] at hr
        have hin : inPlaceOf D i s = 16 := by unfold inPlaceOf; rw [if_pos hpl, if_neg hs]
        by_cases hk : (nodeRec D i).kind = kindContainer
        · rw [if_pos hk] at hr
          cases hf : varImage D (valueFuel D) i v with
          | none => rw [hf] at hr; cases hr
          | some img =>
            rw [hf] at hr
            cases hr
            intro w hw k hk'
            rw [if_pos hpl]
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · right; dsimp only at hk' ⊢; omega
            · left
              have : (Image.data (partRefBytes (next - s.b) 1)).size = 16 := partRefBytes_size _ _
              dsimp only at hk' ⊢; rw [hin]; omega
        · rw [if_neg hk] at hr
          cases hf : partImage D (valueFuel D) i v with
          | none => rw [hf] at hr; cases hr
          | some pc =>
            obtain ⟨part, count⟩ := pc
            rw [hf] at hr
            cases hr
            intro w hw k hk'
            rw [if_pos hpl]
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · right
              have : part.size ≤ roundUp8 part.size := by unfold roundUp8; omega
              dsimp only at hk' ⊢; omega
            · left
              have : (Image.data (partRefBytes (next - s.b) count)).size = 16 := partRefBytes_size _ _
              dsimp only at hk' ⊢; rw [hin]; omega
    · rw [if_neg hpl] at hr
      cases hf : varImage D (valueFuel D) i v with
      | none => rw [hf] at hr; cases hr
      | some img =>
        rw [hf] at hr
        cases hr
        intro w hw k hk'
        rw [if_neg hpl]
        simp only [List.mem_singleton] at hw
        subst hw
        have hsz : (if s.form = formTop then keepHeader img else img).size = img.size := by
          split
          · exact keepHeader_size img
          · rfl
        dsimp only at hk' ⊢; rw [hsz] at hk'; omega

end Ssz.Proofs.Reference.CallSite.DecodeRef
