import SszProofs.Reference.DecodeList

/-!
Containers: the v0.1.0 stream decode of a container agrees with EthLib's slice
decode, given agreement for each field type.

Both decoders are related to one description of the fixed part, `slotsAt`
(each fixed field's bytes, each variable field's offset), and to one decode of
the fields, `decodeAll` (each field from its bytes, in order).
-/
namespace Ssz.Proofs.Reference.DecodeStruct

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeSeq Ssz.Proofs.Reference.DecodeSlices Ssz.Proofs.Reference.DecodeVector

/-- The fixed part of a struct at `p` in the stream. -/
def slotsAt (data : ByteArray) : List Desc → Nat → List Slot
  | [], _ => []
  | f :: fs, p =>
    match f.fixedSize with
    | some w => .inline (slice data p w) :: slotsAt data fs (p + w)
    | none => .body (readUint data p 4) :: slotsAt data fs (p + 4)

theorem slotsAt_length (data : ByteArray) : ∀ (fs : List Desc) (p : Nat), (slotsAt data fs p).length = fs.length
  | [], _ => rfl
  | f :: fs, p => by
    unfold slotsAt
    split <;> simp [slotsAt_length data fs]

/-- Each field decoded from its bytes. -/
def decodeAll : List Desc → List ByteArray → Option (List Value)
  | [], [] => some []
  | f :: fs, b :: bs => (deserialize f b).toOption.bind fun v => (decodeAll fs bs).map (v :: ·)
  | _, _ => none

/-! ## EthLib -/

theorem leadingWidth_cons (f : Desc) (fs : List Desc) :
    Desc.leadingWidth (f :: fs) = f.fixedSize.getD 4 + Desc.leadingWidth fs := rfl

/-- EthLib's `readSlots` on the scope's slice is `slotsAt` on the stream. -/
theorem slicesOf_length (data : ByteArray) : ∀ (p : Nat) (ss : List Nat), (slicesOf data p ss).length = ss.length
  | _, [] => rfl
  | p, s :: ss => by simp [slicesOf, slicesOf_length data (p + s) ss]

theorem readSlots_eq (data : ByteArray) (pos scope : Nat) (hfit : pos + scope ≤ data.size) :
    ∀ (fs : List Desc) (o : Nat), o + Desc.leadingWidth fs ≤ scope →
      readSlots fs (slice data pos scope) o = .ok (slotsAt data fs (pos + o), o + Desc.leadingWidth fs)
  | [], o, _ => by rw [readSlots]; rfl
  | f :: fs, o, h => by
    have hsz := slice_size data pos scope hfit
    rw [leadingWidth_cons] at h
    rw [readSlots]
    unfold slotsAt
    cases hw : f.fixedSize with
    | some w =>
      simp only [hw, Option.getD_some] at h
      simp only [hsz, gt_iff_lt, bind, Except.bind, pure, Except.pure]
      rw [if_neg (by omega), readSlots_eq data pos scope hfit fs (o + w) (by omega)]
      simp only [leadingWidth_cons, hw, Option.getD_some]
      rw [slice_slice data pos scope o w (by omega), show pos + (o + w) = pos + o + w by omega,
        show o + w + Desc.leadingWidth fs = o + (w + Desc.leadingWidth fs) by omega]
    | none =>
      simp only [hw, Option.getD_none] at h
      simp only [hsz, gt_iff_lt, bind, Except.bind, pure, Except.pure, show bytesPerOffset = 4 from rfl]
      rw [if_neg (by omega), readSlots_eq data pos scope hfit fs (o + 4) (by omega)]
      simp only [leadingWidth_cons, hw, Option.getD_none]
      rw [readUint_slice data pos scope o 4 (by omega) hfit, show pos + (o + 4) = pos + o + 4 by omega,
        show o + 4 + Desc.leadingWidth fs = o + (4 + Desc.leadingWidth fs) by omega]

theorem fieldsFixedSize_cons (f : Desc) (fs : List Desc) :
    Desc.fieldsFixedSize (f :: fs) =
      match f.fixedSize, Desc.fieldsFixedSize fs with
      | some a, some b => some (a + b)
      | _, _ => none := by
  rw [Desc.fieldsFixedSize]
  rfl

/-- A struct is of fixed size exactly when its fixed part names no body; its width is
then the width of its fixed part. -/
theorem fieldsFixedSize_spec (data : ByteArray) :
    ∀ (fs : List Desc) (p : Nat),
      (Desc.fieldsFixedSize fs = some (Desc.leadingWidth fs) ∧ bodyStarts (slotsAt data fs p) = []) ∨
      (Desc.fieldsFixedSize fs = none ∧ bodyStarts (slotsAt data fs p) ≠ [])
  | [], p => Or.inl ⟨by rw [Desc.fieldsFixedSize]; rfl, rfl⟩
  | f :: fs, p => by
    rw [fieldsFixedSize_cons, leadingWidth_cons]
    unfold slotsAt
    cases hw : f.fixedSize with
    | some w =>
      simp only [bodyStarts, Option.getD_some]
      rcases fieldsFixedSize_spec data fs (p + w) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1]; exact ⟨by first | rfl | trivial, h2⟩
      · right; rw [h1]; exact ⟨by first | rfl | trivial, h2⟩
    | none =>
      simp only [bodyStarts]
      right; exact ⟨by first | rfl | trivial, by simp⟩

/-- EthLib's field loop is `decodeAll`. -/
theorem deserializeFields_toOption : ∀ (fs : List Desc) (bs : List ByteArray),
    (deserializeFields fs bs).toOption = decodeAll fs bs
  | [], [] => by rw [deserializeFields]; rfl
  | [], _ :: _ => by unfold deserializeFields; rfl
  | _ :: _, [] => by unfold deserializeFields; rfl
  | f :: fs, b :: bs => by
    rw [deserializeFields, decodeAll]
    simp only [bind, Except.bind]
    cases deserialize f b with
    | error _ => rfl
    | ok v =>
      simp only [Except.toOption, Option.bind_some]
      rw [← deserializeFields_toOption fs bs]
      cases deserializeFields fs bs <;> rfl

/-- `decodeAll` refuses lists of different lengths. -/
theorem decodeAll_length : ∀ (fs : List Desc) (bs : List ByteArray) (vs : List Value),
    decodeAll fs bs = some vs → fs.length = bs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [decodeAll] at h
  | _ :: _, [], _, h => by simp [decodeAll] at h
  | f :: fs, b :: bs, vs, h => by
    simp only [decodeAll] at h
    cases hd : (deserialize f b).toOption with
    | none => rw [hd] at h; simp at h
    | some v =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hr : decodeAll fs bs with
      | none => rw [hr] at h; simp at h
      | some ws => simp [decodeAll_length fs bs ws hr]

theorem fillSlots_length : ∀ (slots : List Slot) (bodies : List ByteArray),
    (bodyStarts slots).length = bodies.length → (fillSlots slots bodies).length = slots.length
  | [], [], _ => by simp [fillSlots]
  | [], _ :: _, h => by simp [bodyStarts] at h
  | .inline b :: ss, bodies, h => by
    simp only [bodyStarts] at h
    simp [fillSlots, fillSlots_length ss bodies h]
  | .body o :: ss, [], h => by simp [bodyStarts] at h
  | .body o :: ss, b :: bodies, h => by
    simp only [bodyStarts, List.length_cons, Nat.add_right_cancel_iff] at h
    simp [fillSlots, fillSlots_length ss bodies h]

/-- A failing `checkInline` makes the field loop fail. -/
theorem checkInline_error : ∀ (fs : List Desc) (slots : List Slot) (bodies : List ByteArray) (e : Err),
    checkInline fs slots = .error e → (bodyStarts slots).length = bodies.length →
      decodeAll fs (fillSlots slots bodies) = none
  | [], _, _, _, h, _ => by rw [checkInline] at h; simp at h
  | _ :: _, [], _, _, h, _ => by rw [checkInline] at h; simp at h
  | f :: fs, .inline b :: ss, bodies, e, h, hl => by
    rw [checkInline] at h
    simp only [bodyStarts] at hl
    simp only [fillSlots, decodeAll]
    simp only [bind, Except.bind] at h
    cases hd : deserialize f b with
    | error _ => rfl
    | ok v =>
      rw [hd] at h
      simp only [Except.toOption, Option.bind_some]
      rw [checkInline_error fs ss bodies e h hl]
      rfl
  | f :: fs, .body o :: ss, bodies, e, h, hl => by
    rw [checkInline] at h
    cases bodies with
    | nil => simp [bodyStarts] at hl
    | cons b bs =>
      simp only [bodyStarts, List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [fillSlots, decodeAll]
      rw [checkInline_error fs ss bs e h hl]
      cases (deserialize f b).toOption <;> rfl

/-- What EthLib's container decode gives on the scope's slice, in terms of the fixed
part `slotsAt` and the field loop `decodeAll`. -/
def ethlibStruct (fs : List Desc) (data : ByteArray) (pos scope : Nat) : Option (List Value) :=
  let slots := slotsAt data fs pos
  let L := Desc.leadingWidth fs
  if scope < L then none
  else if bodyStarts slots = [] then (if scope = L then decodeAll fs (fillSlots slots []) else none)
  else if (bodyStarts slots).headD 0 = L then
    (offsetSpans (bodyStarts slots) scope).toOption.bind fun ss =>
      decodeAll fs (fillSlots slots
        (List.zipWith (fun st sp => (slice data pos scope).extract st (st + sp)) (bodyStarts slots) ss))
  else none

theorem offsetSpans_length (offs : List Nat) (scope : Nat) (ss : List Nat)
    (h : (offsetSpans offs scope).toOption = some ss) : ss.length = offs.length := by
  rw [offsetSpans_eq] at h
  unfold V010.spans at h
  cases hs : V010.spans.go scope offs with
  | error _ => rw [hs] at h; simp [Except.toOption] at h
  | ok ss' =>
    rw [hs] at h
    simp only [Except.toOption, Option.some.injEq] at h
    subst h
    exact (spans_go_ok scope offs ss' hs).1

theorem container_ethlib (names : List String) (fs : List Desc) (data : ByteArray) (pos scope : Nat)
    (hfit : pos + scope ≤ data.size) (small : data.size < 2 ^ 32) :
    (deserialize (.container names fs) (slice data pos scope)).toOption =
      (ethlibStruct fs data pos scope).map .seq := by
  have hsz := slice_size data pos scope hfit
  have big : ¬4294967296 ≤ scope := by omega
  rw [deserialize]
  unfold deserializeStruct structSlots structBudget structBodies offsetBodies ethlibStruct
  simp only [ge_iff_le, DecodeBasic.pow32, hsz, if_neg big, bind, Except.bind, pure, Except.pure]
  rcases fieldsFixedSize_spec data fs pos with ⟨hf, hb⟩ | ⟨hf, hb⟩
  · rw [hf, hb]
    simp only
    by_cases hs : scope = Desc.leadingWidth fs
    · have : (scope != Desc.leadingWidth fs) = false := by simp [hs]
      simp only [this, Bool.false_eq_true, if_false]
      rw [readSlots_eq data pos scope hfit fs 0 (by omega)]
      simp only [Nat.add_zero, Nat.zero_add, hb, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        if_false, hs, bne_self_eq_false, Nat.lt_irrefl, if_true, Functor.map, Except.map]
      rw [← deserializeFields_toOption]
      cases deserializeFields fs (fillSlots (slotsAt data fs pos) []) <;> rfl
    · have : (scope != Desc.leadingWidth fs) = true := by simp [hs]
      simp only [this, if_true]
      by_cases hl : scope < Desc.leadingWidth fs
      · rw [if_pos hl]; rfl
      · rw [if_neg hl]
        first | (rw [if_neg hs]; rfl) | (rw [if_pos rfl, if_neg hs]; rfl)
  · rw [hf]
    simp only
    by_cases hl : scope < Desc.leadingWidth fs
    · rw [if_pos hl, if_pos hl]; rfl
    · rw [if_neg hl, if_neg hl, readSlots_eq data pos scope hfit fs 0 (by omega)]
      simp only [Nat.add_zero, Nat.zero_add]
      have hne : (bodyStarts (slotsAt data fs pos)).isEmpty = false := by
        cases h : bodyStarts (slotsAt data fs pos) with
        | nil => exact absurd h hb
        | cons _ _ => rfl
      rw [if_neg hb]
      simp only [hne, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      generalize hoffs : bodyStarts (slotsAt data fs pos) = offs at hne hb ⊢
      by_cases hfirst : offs.headD 0 = Desc.leadingWidth fs
      · rw [if_pos hfirst]
        have hne' : (offs.headD 0 != Desc.leadingWidth fs) = false := by
          rw [bne_eq_false_iff_eq]; exact hfirst
        cases hc : checkInline fs (slotsAt data fs pos) with
        | error e =>
          simp only
          cases ho : (offsetSpans offs scope).toOption with
          | none => rfl
          | some ss =>
            simp only [Option.bind_some]
            rw [checkInline_error fs _ _ e hc (by
              rw [hoffs, List.length_zipWith, offsetSpans_length offs scope ss ho]; simp)]
            rfl
        | ok u =>
          simp only [hne', Bool.false_eq_true, if_false]
          cases ho' : offsetSpans offs scope with
          | error _ => rfl
          | ok ss =>
            simp only [Except.toOption, Option.bind_some, Functor.map, Except.map]
            rw [← deserializeFields_toOption]
            cases deserializeFields fs (fillSlots (slotsAt data fs pos)
              (List.zipWith (fun st sp => (slice data pos scope).extract st (st + sp)) offs ss)) <;> rfl
      · rw [if_neg hfirst]
        have hne' : (offs.headD 0 != Desc.leadingWidth fs) = true := by
          rw [bne_iff_ne]; exact hfirst
        cases hc : checkInline fs (slotsAt data fs pos) with
        | error e => rfl
        | ok u => simp only [hne', if_true]; rfl

/-! ## v0.1.0 -/

/-- The values of the fixed fields (`some`), with a `none` for each variable field. -/
def inlineVals : List Desc → List Slot → Option (List (Option Value))
  | [], _ => some []
  | f :: fs, .inline b :: ss => (deserialize f b).toOption.bind fun v => (inlineVals fs ss).map (some v :: ·)
  | _ :: fs, .body _ :: ss => (inlineVals fs ss).map (none :: ·)
  | _ :: _, [] => none

/-- The values of the variable fields, each from its body in turn. -/
def bodyVals : List Desc → List (Option Value) → List ByteArray → Option (List Value)
  | _ :: rest, some _ :: slots, bs => bodyVals rest slots bs
  | f :: rest, none :: slots, b :: bs => (deserialize f b).toOption.bind fun v => (bodyVals rest slots bs).map (v :: ·)
  | _, _, _ => some []

theorem readFields_eqn (data : ByteArray) :
    ∀ (fs : List Desc), (∀ f ∈ fs, ∀ q s, Eqn f data q s) → ∀ (p : Nat), p ≤ data.size →
      (V010.readFields fs data p).toOption =
        if p + Desc.leadingWidth fs ≤ data.size then
          (inlineVals fs (slotsAt data fs p)).map fun i =>
            (i, bodyStarts (slotsAt data fs p), Desc.leadingWidth fs, p + Desc.leadingWidth fs)
        else none
  | [], _, p, hp => by
    rw [V010.readFields]
    simp [hp, Desc.leadingWidth, inlineVals, slotsAt, bodyStarts, Except.toOption]
  | f :: fs, hall, p, hp => by
    have hrest : ∀ g ∈ fs, ∀ q s, Eqn g data q s := fun g hg => hall g (List.mem_cons_of_mem f hg)
    rw [V010.readFields, leadingWidth_cons]
    unfold slotsAt
    cases hw : f.fixedSize with
    | some w =>
      simp only [hw, Option.getD_some]
      have he := hall f (List.mem_cons_self) p w hp
      unfold Eqn at he
      cases hd : V010.deser f data p w with
      | error e =>
        rw [hd] at he
        show none = _
        split
        · rename_i hfit
          rw [if_pos (by omega)] at he
          simp only [inlineVals]
          cases hx : deserialize f (slice data p w) with
          | error _ => rfl
          | ok v => rw [hx] at he; simp [Except.toOption] at he
        · rfl
      | ok vq =>
        obtain ⟨v, q⟩ := vq
        rw [hd] at he
        simp only [Except.toOption] at he
        split at he
        · rename_i hfit
          cases hx : deserialize f (slice data p w) with
          | error _ => rw [hx] at he; simp [Except.toOption] at he
          | ok v' =>
            rw [hx] at he
            simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            show ((V010.readFields fs data (p + w)).map _).toOption = _
            rw [DecodeBasic.map_toOption, readFields_eqn data fs hrest (p + w) hfit]
            simp only [inlineVals, hx, Except.toOption, Option.bind_some, bodyStarts]
            by_cases hall' : p + w + Desc.leadingWidth fs ≤ data.size
            · rw [if_pos hall', if_pos (by omega)]
              cases inlineVals fs (slotsAt data fs (p + w)) with
              | none => rfl
              | some i => simp only [Option.map_some, Nat.add_assoc]
            · rw [if_neg hall', if_neg (by omega)]; rfl
        · simp at he
    | none =>
      simp only [hw, Option.getD_none]
      by_cases hr : p + 4 ≤ data.size
      · rw [read_some data p 4 hr]
        show ((V010.readFields fs data (p + 4)).map _).toOption = _
        rw [DecodeBasic.map_toOption, readFields_eqn data fs hrest (p + 4) hr]
        simp only [inlineVals, bodyStarts]
        by_cases hall' : p + 4 + Desc.leadingWidth fs ≤ data.size
        · rw [if_pos hall', if_pos (by omega)]
          cases inlineVals fs (slotsAt data fs (p + 4)) with
          | none => rfl
          | some i =>
            simp only [Option.map_some, V010.leNat, slice_size data p 4 hr]
            rw [readUint_slice data p 4 0 4 (by omega) hr]
            simp only [Nat.add_zero, Nat.add_assoc]
        · rw [if_neg hall', if_neg (by omega)]; rfl
      · rw [read_none data p 4 hr, if_neg (by omega)]; rfl

/-- The number of variable fields among the slot values. -/
def holes (slots : List (Option Value)) : Nat := (slots.filter Option.isNone).length

theorem readBodies_eqn (data : ByteArray) :
    ∀ (fs : List Desc) (slots : List (Option Value)) (ss : List Nat) (p : Nat),
      (∀ f ∈ fs, ∀ q s, Eqn f data q s) → p ≤ data.size → fs.length = slots.length → holes slots = ss.length →
      (V010.readBodies fs slots data p ss).toOption =
        if p + ss.sum ≤ data.size then (bodyVals fs slots (slicesOf data p ss)).map (·, p + ss.sum) else none
  | [], [], [], p, _, hp, _, _ => by
    unfold V010.readBodies
    simp [hp, bodyVals, slicesOf, Except.toOption]
  | [], [], _ :: _, _, _, _, _, h => by simp [holes] at h
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | f :: fs, some v :: slots, ss, p, hall, hp, hl, hh => by
    have hrest : ∀ g ∈ fs, ∀ q s, Eqn g data q s := fun g hg => hall g (List.mem_cons_of_mem f hg)
    rw [V010.readBodies]
    simp only [holes, List.filter_cons, Option.isNone_some, Bool.false_eq_true, if_false] at hh
    rw [readBodies_eqn data fs slots ss p hrest hp (by simpa using hl) hh]
    simp only [bodyVals]
  | f :: fs, none :: slots, [], p, _, _, _, hh => by simp [holes] at hh
  | f :: fs, none :: slots, span :: ss, p, hall, hp, hl, hh => by
    have hrest : ∀ g ∈ fs, ∀ q s, Eqn g data q s := fun g hg => hall g (List.mem_cons_of_mem f hg)
    simp only [holes, List.filter_cons, Option.isNone_none, if_true, List.length_cons,
      Nat.add_right_cancel_iff] at hh
    rw [V010.readBodies]
    have he := hall f (List.mem_cons_self) p span hp
    unfold Eqn at he
    cases hd : V010.deser f data p span with
    | error e =>
      rw [hd] at he
      show none = _
      split
      · rename_i hfit
        rw [if_pos (by simp at hfit; omega)] at he
        simp only [slicesOf, bodyVals]
        cases hx : deserialize f (slice data p span) with
        | error _ => rfl
        | ok v => rw [hx] at he; simp [Except.toOption] at he
      · rfl
    | ok vq =>
      obtain ⟨v, q⟩ := vq
      rw [hd] at he
      simp only [Except.toOption] at he
      split at he
      · rename_i hfit
        cases hx : deserialize f (slice data p span) with
        | error _ => rw [hx] at he; simp [Except.toOption] at he
        | ok w =>
          rw [hx] at he
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          show ((V010.readBodies fs slots data (p + span) ss).map _).toOption = _
          rw [DecodeBasic.map_toOption, readBodies_eqn data fs slots ss (p + span) hrest hfit
            (by simpa using hl) hh]
          simp only [List.sum_cons, slicesOf, bodyVals, hx, Except.toOption, Option.bind_some]
          by_cases hall' : p + span + ss.sum ≤ data.size
          · rw [if_pos hall', if_pos (by omega)]
            cases bodyVals fs slots (slicesOf data (p + span) ss) with
            | none => rfl
            | some bs => simp only [Option.map_some, Nat.add_assoc]
          · rw [if_neg hall', if_neg (by omega)]; rfl
      · simp at he

theorem merge : ∀ (fs : List Desc) (slots : List Slot) (bodies : List ByteArray),
    fs.length = slots.length → (bodyStarts slots).length = bodies.length →
      (inlineVals fs slots).bind (fun i => (bodyVals fs i bodies).map (V010.fillVariable i)) =
        decodeAll fs (fillSlots slots bodies)
  | [], [], [], _, _ => by
    simp [inlineVals, bodyVals, fillSlots, decodeAll]
    rw [V010.fillVariable]
  | [], [], _ :: _, _, h => by simp [bodyStarts] at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | f :: fs, .inline b :: ss, bodies, hl, hb => by
    simp only [bodyStarts] at hb
    have ih := merge fs ss bodies (by simpa using hl) hb
    simp only [inlineVals, fillSlots, decodeAll]
    cases (deserialize f b).toOption with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      rw [← ih]
      cases inlineVals fs ss with
      | none => rfl
      | some i =>
        simp only [Option.map_some, Option.bind_some, bodyVals]
        cases bodyVals fs i bodies with
        | none => rfl
        | some bs => simp only [Option.map_some]; rw [V010.fillVariable]
  | f :: fs, .body o :: ss, [], _, hb => by simp [bodyStarts] at hb
  | f :: fs, .body o :: ss, b :: bodies, hl, hb => by
    simp only [bodyStarts, List.length_cons, Nat.add_right_cancel_iff] at hb
    have ih := merge fs ss bodies (by simpa using hl) hb
    simp only [inlineVals, fillSlots, decodeAll]
    rw [← ih]
    cases inlineVals fs ss with
    | none => cases (deserialize f b).toOption <;> rfl
    | some i =>
      simp only [Option.map_some, Option.bind_some, bodyVals]
      cases (deserialize f b).toOption with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases bodyVals fs i bodies with
        | none => rfl
        | some bs => simp only [Option.map_some]; rw [V010.fillVariable]

theorem bodyVals_nil : ∀ (fs : List Desc) (i : List (Option Value)), bodyVals fs i [] = some []
  | [], _ => by simp [bodyVals]
  | _ :: _, [] => by simp [bodyVals]
  | _ :: fs, some _ :: i => by rw [bodyVals]; exact bodyVals_nil fs i
  | _ :: _, none :: _ => by simp [bodyVals]

theorem fillVariable_nil : ∀ (i : List (Option Value)), V010.fillVariable i [] = i.map (·.getD default)
  | [] => by rw [V010.fillVariable]; rfl
  | some v :: i => by rw [V010.fillVariable, fillVariable_nil i]; rfl
  | none :: i => by rw [V010.fillVariable, fillVariable_nil i]; rfl

theorem inlineVals_shape : ∀ (fs : List Desc) (slots : List Slot) (i : List (Option Value)),
    fs.length = slots.length → inlineVals fs slots = some i →
      i.length = fs.length ∧ holes i = (bodyStarts slots).length
  | [], [], i, _, h => by simp [inlineVals] at h; subst h; simp [holes, bodyStarts]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, h => by simp [inlineVals] at h
  | f :: fs, .inline b :: ss, i, hl, h => by
    simp only [inlineVals] at h
    cases hd : (deserialize f b).toOption with
    | none => rw [hd] at h; simp at h
    | some v =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hi : inlineVals fs ss with
      | none => rw [hi] at h; simp at h
      | some i' =>
        rw [hi] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := inlineVals_shape fs ss i' (by simpa using hl) hi
        simp [h1, holes, bodyStarts] at h2 ⊢
        exact h2
  | f :: fs, .body o :: ss, i, hl, h => by
    simp only [inlineVals] at h
    cases hi : inlineVals fs ss with
    | none => rw [hi] at h; simp at h
    | some i' =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := inlineVals_shape fs ss i' (by simpa using hl) hi
      simp [h1, holes, bodyStarts] at h2 ⊢
      exact h2

theorem container_eqn (names : List String) (fs : List Desc) (data : ByteArray) (small : data.size < 2 ^ 32)
    (hall : ∀ f ∈ fs, ∀ q s, Eqn f data q s) (pos scope : Nat) : Eqn (.container names fs) data pos scope := by
  unfold Eqn
  intro hpos0
  have hrf := readFields_eqn data fs hall pos hpos0
  have hlen := slotsAt_length data fs pos
  rw [V010.deser]
  -- The EthLib side, once the slice exists.
  have hE : pos + scope ≤ data.size →
      (deserialize (.container names fs) (slice data pos scope)).toOption.map (·, pos + scope) =
        ((ethlibStruct fs data pos scope).map Value.seq).map (·, pos + scope) := by
    intro hfit; rw [container_ethlib names fs data pos scope hfit small]
  cases hr : V010.readFields fs data pos with
  | error e =>
    rw [hr] at hrf
    show none = _
    split
    · rename_i hfit
      rw [hE hfit]
      unfold ethlibStruct
      by_cases hL : scope < Desc.leadingWidth fs
      · rw [if_pos hL]; rfl
      · rw [if_neg hL]
        rw [if_pos (by omega)] at hrf
        have hnone : inlineVals fs (slotsAt data fs pos) = none := by
          cases h : inlineVals fs (slotsAt data fs pos) with
          | none => rfl
          | some _ => rw [h] at hrf; simp [Except.toOption] at hrf
        split
        · split
          · rename_i hb _
            rw [← merge fs _ [] (by rw [hlen]) (by rw [hb]; rfl), hnone]; rfl
          · rfl
        · split
          · cases ho : (offsetSpans (bodyStarts (slotsAt data fs pos)) scope).toOption with
            | none => rfl
            | some ss =>
              simp only [Option.bind_some]
              rw [← merge fs _ _ (by rw [hlen]) (by
                rw [List.length_zipWith, offsetSpans_length _ scope ss ho]; simp), hnone]
              rfl
          · rfl
    · rfl
  | ok r =>
    obtain ⟨i, offs, n, q⟩ := r
    rw [hr] at hrf
    simp only [Except.toOption] at hrf
    split at hrf
    · rename_i hLfit
      cases hi : inlineVals fs (slotsAt data fs pos) with
      | none => rw [hi] at hrf; simp at hrf
      | some i' =>
        rw [hi] at hrf
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hrf
        obtain ⟨hil, hholes⟩ := inlineVals_shape fs _ i (by rw [hlen]) hi
        dsimp only
        by_cases hb : bodyStarts (slotsAt data fs pos) = []
        · rw [hb]
          simp only [List.isEmpty_nil, if_true]
          by_cases hs : scope = Desc.leadingWidth fs
          · rw [if_neg (by omega), if_pos (by omega), hE (by omega)]
            unfold ethlibStruct
            rw [if_neg (by omega), if_pos hb, if_pos hs, ← merge fs _ [] (by rw [hlen]) (by rw [hb]; rfl), hi]
            simp only [Option.bind_some, bodyVals_nil, Option.map_some, fillVariable_nil, Except.toOption]
            rw [hs]
          · rw [if_pos hs]
            show none = _
            split
            · rename_i hfit
              rw [hE hfit]
              unfold ethlibStruct
              by_cases hL : scope < Desc.leadingWidth fs
              · rw [if_pos hL]; rfl
              · rw [if_neg hL, if_pos hb, if_neg hs]; rfl
            · rfl
        · have hne : (bodyStarts (slotsAt data fs pos)).isEmpty = false := by
            cases h : bodyStarts (slotsAt data fs pos) with
            | nil => exact absurd h hb
            | cons _ _ => rfl
          rw [hne]
          simp only [Bool.false_eq_true, if_false]
          by_cases hf : (bodyStarts (slotsAt data fs pos)).headD 0 = Desc.leadingWidth fs
          · rw [if_neg (by omega)]
            have hho : (bodyStarts (slotsAt data fs pos)).head? = some (Desc.leadingWidth fs) := by
              cases h : bodyStarts (slotsAt data fs pos) with
              | nil => exact absurd h hb
              | cons o rest => rw [h] at hf; simp at hf ⊢; exact hf
            unfold V010.spans
            cases hs : V010.spans.go scope (bodyStarts (slotsAt data fs pos)) with
            | error e =>
              show none = _
              split
              · rename_i hfit
                rw [hE hfit]
                unfold ethlibStruct
                by_cases hL : scope < Desc.leadingWidth fs
                · rw [if_pos hL]; rfl
                · rw [if_neg hL, if_neg hb, if_pos hf, spans_toOption_error _ _ e hs]; rfl
              · rfl
            | ok ss =>
              have hsum := (spans_go_ok scope _ ss hs).2 _ hho
              have hssl := (spans_go_ok scope _ ss hs).1
              have hrb := readBodies_eqn data fs i ss (pos + Desc.leadingWidth fs) hall hLfit
                (by rw [hil]) (by rw [hholes, ← hssl])
              have hbl : (bodyStarts (slotsAt data fs pos)).length =
                  (slicesOf data (pos + Desc.leadingWidth fs) ss).length := by
                rw [slicesOf_length, hssl]
              dsimp only
              cases hbod : V010.readBodies fs i data (pos + Desc.leadingWidth fs) ss with
              | error e =>
                rw [hbod] at hrb
                show none = _
                split
                · rename_i hfit
                  rw [if_pos (by omega)] at hrb
                  rw [hE hfit]
                  unfold ethlibStruct
                  rw [if_neg (by omega), if_neg hb, if_pos hf, spans_toOption_ok _ _ ss hs]
                  simp only [Option.bind_some]
                  rw [offset_slices data pos scope hfit _ ss _ hs hho, ← merge fs _ _ (by rw [hlen]) hbl, hi]
                  simp only [Option.bind_some]
                  cases hbv : bodyVals fs i (slicesOf data (pos + Desc.leadingWidth fs) ss) with
                  | none => rfl
                  | some _ => rw [hbv] at hrb; simp [Except.toOption] at hrb
                · rfl
              | ok bq =>
                obtain ⟨bodies, p'⟩ := bq
                rw [hbod] at hrb
                simp only [Except.toOption] at hrb
                split at hrb
                · rename_i hfit'
                  cases hbv : bodyVals fs i (slicesOf data (pos + Desc.leadingWidth fs) ss) with
                  | none => rw [hbv] at hrb; simp at hrb
                  | some bs =>
                    rw [hbv] at hrb
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb
                    obtain ⟨rfl, rfl⟩ := hrb
                    have hfit : pos + scope ≤ data.size := by omega
                    show some _ = _
                    rw [if_pos hfit, hE hfit]
                    unfold ethlibStruct
                    rw [if_neg (by omega), if_neg hb, if_pos hf, spans_toOption_ok _ _ ss hs]
                    simp only [Option.bind_some]
                    rw [offset_slices data pos scope hfit _ ss _ hs hho, ← merge fs _ _ (by rw [hlen]) hbl, hi]
                    simp only [Option.bind_some, hbv, Option.map_some]
                    rw [show pos + Desc.leadingWidth fs + ss.sum = pos + scope by omega]
                · simp at hrb
          · rw [if_pos (by omega)]
            show none = _
            split
            · rename_i hfit
              rw [hE hfit]
              unfold ethlibStruct
              by_cases hL : scope < Desc.leadingWidth fs
              · rw [if_pos hL]; rfl
              · rw [if_neg hL, if_neg hb, if_neg hf]; rfl
            · rfl
    · simp at hrf

end Ssz.Proofs.Reference.DecodeStruct
