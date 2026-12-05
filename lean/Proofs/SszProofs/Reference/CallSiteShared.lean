import SszProofs.Reference.CallSiteLevelRoot2

/-!
Call-site lemmas, part 3a: the shared reads of an L0 caller after it has hashed.

An L0 caller that has called `ssz_hash_pair` (or a callee that did) has changed the 64
input bytes of the `sha` ByteList, which lie in `sharedReads`. `L0Agree m m' ctx d` asks
agreement only on what the entries read: the descriptor, the 64 `Ctx` bytes, the 24
header bytes of the `sha` ByteList and the zero roots.

- `context_agree`, `apartFromShared_agree`, `sharedReads_agree`, `shaInput_agree`: the
  frame of `Context`, `ApartFromShared`, `sharedReads` and `shaInput` under `L0Agree`;
- `walkOf_after`: the walk fields a leaf call leaves keep the level a level of its value.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame

/-- Agreement on the bytes the L0 entries read besides the value: the descriptor, the
`Ctx`, the `sha` header and the zero roots. -/
structure L0Agree (m m' : Memory) (c d : Nat) : Prop where
  desc : AgreeOn (descriptorBytes m d) m m'
  ctx : SameBytes m m' c 64
  sha : SameBytes m m' (ctxSha m c) 24
  zero : AgreeOn (Within (ctxZero m c) (65 * 32)) m m'

/-- `sharedReads` agreement gives `L0Agree`. -/
theorem L0Agree.of_shared {m m' : Memory} {c d : Nat} (hx : Context m c d) (ha : AgreeOn (sharedReads m c d) m m') :
    L0Agree m m' c d :=
  ⟨ha.mono fun p hp => Or.inl hp, sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hx.2.2.1,
    sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hx.2.2.2.2.2.1.2.1) (Nat.le_refl _)
      (by omega),
    ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

section
variable {m m' : Memory} {c d : Nat}

theorem L0Agree.shaEq (h : L0Agree m m' c d) : ctxSha m' c = ctxSha m c := (ctx_fields_frame h.ctx).2.2.2.2.1
theorem L0Agree.zeroEq (h : L0Agree m m' c d) : ctxZero m' c = ctxZero m c := (ctx_fields_frame h.ctx).2.2.2.2.2

theorem context_agree (hx : Context m c d) (h : L0Agree m m' c d) : Context m' c d := by
  have hD := descSame_of_agree hx.1 h.desc
  obtain ⟨e1, e2, e3, _, e5, e6⟩ := ctx_fields_frame h.ctx
  obtain ⟨h8, hf, hn, hfl, hsha, hz, hw⟩ := hx.2
  refine ⟨descriptorValid_frame hx.1 h.desc, h8, hf, ?_, ?_, ?_, ?_, ?_⟩
  · show ctxNodes m' c = d + (descriptorAt m' d).nodesOffset
    rw [e1, hD.nodesOffset]; exact hn
  · show ctxFields m' c = d + (descriptorAt m' d).fieldsOffset
    rw [e2, hD.fieldsOffset]; exact hfl
  · rw [e5]; exact shaList_head hsha h.sha
  · rw [e6]; exact zeroTable_frame hz h.zero
  · rw [e3]; exact hw

theorem sharedReads_agree (hx : Context m c d) (h : L0Agree m m' c d) : sharedReads m' c d = sharedReads m c d := by
  unfold sharedReads; rw [descriptorBytes_frame hx.1 h.desc, h.shaEq, h.zeroEq]

theorem shaInput_agree (h : L0Agree m m' c d) : shaInput m' c = shaInput m c := by
  unfold shaInput; rw [h.shaEq]

theorem apartFromShared_agree (hx : Context m c d) (h : L0Agree m m' c d) (w n : Nat) :
    ApartFromShared m' c d w n ↔ ApartFromShared m c d w n := by
  have hD := descSame_of_agree hx.1 h.desc
  unfold ApartFromShared; rw [hD.size, h.shaEq, h.zeroEq]

/-- The last four entry conjuncts (`MerkleExtra`) of a caller on node `i` give those of a
callee on node `j` with at most as many levels, under `L0Agree`. -/
theorem merkleExtra_agree (hx : Context m c d) (h : L0Agree m m' c d) {i j : Nat} (hE : MerkleExtra m c d i)
    (hj : ((Builder.info (descriptorAt m d) (descriptorAt m d).fuel j).map (·.levels)).getD 0 ≤
      ((Builder.info (descriptorAt m d) (descriptorAt m d).fuel i).map (·.levels)).getD 0) :
    MerkleExtra m' c d j := by
  have hD := descSame_of_agree hx.1 h.desc
  obtain ⟨h1, h2, h3, h4⟩ := hE
  unfold MerkleExtra
  rw [h.shaEq, h.zeroEq, fuel_same hD, info_same hD]
  exact ⟨h1, h2, h3, Nat.le_trans hj h4⟩

end

/-! ## Agreement from what was written

An ISA loop invariant knows which bytes the function has written so far: at most the write
footprint `out`, `work`, the walk fields of `level` and the `sha` input bytes (`Written`),
besides its stack. `l0agree_of_kept` and `span_of_kept` turn "every byte read and not in
`Written` is as at entry" into the agreement the callee entries need, using the entry's
apartness conjuncts (the gap C conjuncts among them). -/

/-- The write footprint of `ssz_subtree_root` and `ssz_level_root`: `out`, the work area
`[w, w + n)`, the walk fields of `level` and the `sha` input bytes. -/
def Written (m : Memory) (c out w n lv : Nat) (p : Address) : Prop :=
  Within out 32 p ∨ Within w n p ∨ walkBytes lv p ∨ shaInput m c p

/-- A byte apart from `out`, the work area, `level` and the whole `sha` ByteList is not written. -/
theorem not_written {m : Memory} {c out w n lv : Nat} {p : Address} (ho : ¬Within out 32 p) (hw : ¬Within w n p)
    (hl : ¬Within lv levelSize p) (hs : ¬Within (ctxSha m c) 88 p) : ¬Written m c out w n lv p := by
  intro h
  rcases h with h | h | h | h
  · exact ho h
  · exact hw h
  · exact hl (within_mono (by omega) (by unfold levelSize; omega) h)
  · exact hs (within_mono (by omega) (by omega) h)

/-- A buffer apart from the shared reads holds none of their bytes. -/
theorem afs_not {m : Memory} {c d w n : Nat} (h : ApartFromShared m c d w n) :
    (∀ p, descriptorBytes m d p → ¬Within w n p) ∧ (∀ p, Within c 64 p → ¬Within w n p) ∧
      (∀ p, Within (ctxSha m c) 88 p → ¬Within w n p) ∧ (∀ p, Within (ctxZero m c) (65 * 32) p → ¬Within w n p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun _ hp => notWithin_of_apart (apart_comm h1) hp, fun _ hp => notWithin_of_apart (apart_comm h2) hp,
    fun _ hp => notWithin_of_apart (apart_comm h3) hp, fun _ hp => notWithin_of_apart (apart_comm h4) hp⟩

/-- `L0Agree` from "every shared read not written is as at entry", for a function whose
`out`, work area and `level` are apart from the shared reads, whose `Ctx` and zero roots are
apart from the `sha` ByteList, and whose descriptor is apart from it (gap C). -/
theorem l0agree_of_kept {m m' : Memory} {c d out w n lv : Nat} (hx : Context m c d)
    (keep : ∀ p, sharedReads m c d p → ¬Written m c out w n lv p → m' p = m p)
    (ho : ApartFromShared m c d out 32) (hw : ApartFromShared m c d w n)
    (hl : ApartFromShared m c d lv levelSize) (e1 : Apart c 64 (ctxSha m c) 88)
    (e3 : Apart (ctxZero m c) (65 * 32) (ctxSha m c) 88) (c1 : Apart d (descriptorAt m d).size (ctxSha m c) 88) :
    L0Agree m m' c d := by
  have ho' := afs_not ho; have hw' := afs_not hw; have hl' := afs_not hl
  have hsF : ctxSha m c + 24 ≤ 2 ^ 64 := by have := hx.2.2.2.2.2.1.2.1; unfold Fits at this; omega
  refine ⟨fun p hp => keep p (Or.inl hp) (not_written (ho'.1 p hp) (hw'.1 p hp) (hl'.1 p hp)
      (notWithin_of_apart c1 hp)), sameBytes_of_agree (fun p hp => keep p (Or.inr (Or.inl hp))
      (not_written (ho'.2.1 p hp) (hw'.2.1 p hp) (hl'.2.1 p hp) (notWithin_of_apart e1 hp))) hx.2.2.1,
    sameBytes_of_agree (fun p hp => ?_) hsF, fun p hp => keep p (Or.inr (Or.inr (Or.inr hp)))
      (not_written (ho'.2.2.2 p hp) (hw'.2.2.2 p hp) (hl'.2.2.2 p hp) (notWithin_of_apart e3 hp))⟩
  have h88 : Within (ctxSha m c) 88 p := within_mono (Nat.le_refl _) (by omega) hp
  refine keep p (Or.inr (Or.inr (Or.inl h88))) ?_
  intro hW
  rcases hW with h | h | h | h
  · exact ho'.2.2.1 p h88 h
  · exact hw'.2.2.1 p h88 h
  · exact hl'.2.2.1 p h88 (within_mono (by omega) (by unfold levelSize; omega) h)
  · unfold shaInput Within at h; unfold Within at hp; omega

/-- Agreement on the value's bytes from "every value byte not written is as at entry", for
a function whose `out`, work area and `level` are apart from the value, and whose value is
apart from the `sha` ByteList (gap C). -/
theorem span_of_kept {m m' : Memory} {D : Descriptor} {i : Nat} {s : SlotRef} {c out w n lv : Nat}
    (keep : ∀ p, slotSpan D m i s p → ¬Written m c out w n lv p → m' p = m p)
    (ho : ApartFromValue D m i s out 32) (hw : ApartFromValue D m i s w n)
    (hl : ApartFromValue D m i s lv levelSize) (c2 : ApartFromValue D m i s (ctxSha m c) 88) :
    AgreeOn (slotSpan D m i s) m m' :=
  fun p hp => keep p hp (not_written (ho p hp) (hw p hp) (hl p hp) (c2 p hp))

/-- The gap C conjuncts under `L0Agree` and slot agreement. -/
theorem shaApart_agree {m m' : Memory} {c d : Nat} (hx : Context m c d) (h : L0Agree m m' c d) {i : Nat} {s : SlotRef}
    (hA : SlotAgree m m' d i s) (hS : ShaApart m c d i s) : ShaApart m' c d i s := by
  have hD := descSame_of_agree hx.1 h.desc
  obtain ⟨h1, h2⟩ := hS
  refine ⟨?_, ?_⟩
  · rw [h.shaEq, hD.size]; exact h1
  · rw [h.shaEq]; exact (hA.apart _ _).mpr h2

/-- After a leaf call that wrote the walk fields `w` of a level `L` of the value (`L` read
in the call memory, the first 64 bytes kept), the level is still a level of its value. -/
theorem walkOf_after {m m'' : Memory} {D : Descriptor} {i : Nat} {s : SlotRef} {L : Level} {lv k : Nat}
    (hL : LevelOf D m i s L) (hk : k < L.count) (hlv : levelAt m'' lv =
      { L with walkI := (if L.mode = modePacked then (L.walkI, L.walkV) else (childLevel D m L k).2).1,
               walkV := (if L.mode = modePacked then (L.walkI, L.walkV) else (childLevel D m L k).2).2 }) :
    WalkOf m (valueLevel D m i s) (levelAt m'' lv) := by
  have hw := walk_of_levelOf hL k
  rw [hlv]
  by_cases hp : L.mode = modePacked
  · rw [if_pos hp]; exact hL.2
  · rw [if_neg hp]
    by_cases hv : L.mode = modeVariable
    · rw [childLevel_snd_var D m L k hv (hw hv)]
      have e1 := (levelOf_shape hL).1
      have e2 := (levelOf_shape hL).2.1
      refine Or.inr ⟨by rw [← e1]; exact hv, k, by rw [← e2]; exact hk, ?_⟩
      rcases hL.2 with h | ⟨_, _, _, h⟩ <;> subst h <;> rfl
    · have h2 : (childLevel D m L k).2 = (L.walkI, L.walkV) := by
        unfold childLevel
        by_cases h1 : L.mode = modeFixed
        · rw [if_pos h1]
        · rw [if_neg h1, if_neg hv]
      rw [h2]
      exact hL.2

end Ssz.Proofs.Reference.CallSite

namespace Ssz.Proofs.Reference.CallSite.LevelRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- Every byte `ssz_level_root` reads and may not write is as at entry. -/
def Kept (m m' : Memory) (a : RArgs) : Prop :=
  ∀ p, Ssz.Contract.LevelRoot.readable m a p → ¬Ssz.Contract.LevelRoot.writable m a p → m' p = m p

/-- `Kept` gives the shared reads (`L0Agree`) and the value's bytes. -/
theorem kept_agree {m m' : Memory} {a : RArgs} (he : Ssz.Contract.LevelRoot.entry m a) (hk : Kept m m' a) :
    L0Agree m m' a.ctx a.desc ∧
      AgreeOn (slotSpan (Ssz.Contract.LevelRoot.D m a) m a.node a.slot) m m' := by
  obtain ⟨hx, _, _, _, _, _, _, _, _, s10, s11, s12, v13, v14, v15, e1, _, e3, _, c1, c2, _⟩ := he
  exact ⟨l0agree_of_kept hx (fun p hp hw => hk p (Or.inl hp) hw) s11 s10 s12 e1 e3 c1,
    span_of_kept (fun p hp hw => hk p (Or.inr (Or.inr hp)) hw) v14 v13 v15 c2⟩

/-- The `Ctx` and `sha` header facts of `MixSetup` from `Kept`. -/
theorem mix_kept {m m' : Memory} {a : RArgs} (he : Ssz.Contract.LevelRoot.entry m a) (hk : Kept m m' a) :
    SameBytes m m' a.ctx 64 ∧ SameBytes m m' (ctxSha m a.ctx) 24 :=
  ⟨(kept_agree he hk).1.ctx, (kept_agree he hk).1.sha⟩

end Ssz.Proofs.Reference.CallSite.LevelRootCall
