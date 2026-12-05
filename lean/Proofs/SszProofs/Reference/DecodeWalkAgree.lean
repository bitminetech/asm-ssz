import SszProofs.Reference.DecodeRequests2
import SszProofs.Reference.FrameCodecWalk

/-!
The decode walk of two memories that agree on the descriptor and on the encoded bytes is the
same walk, in full: the verdict, the value (`pos`, `next`) and the list of stores.

`decWalk D m e F i s scope st` reads the memory `m` only through the encoded bytes of the
call: a byte, a `u32` offset or a byte range at an address in `[st.pos, e)` (a refusal check
`e < a + k` comes before every read; the offsets of a container's variable fields lie in its
fixed part, which pass 1 has read). Every other number comes from the descriptor `D`, a
`Descriptor` that holds the memory it was read from. So two walks agree when

- the descriptors have the same view (`DescSame D D'`, from agreement on the descriptor bytes,
  `descSame_of_agree`), and
- the memories agree on `[pos0, e)` (`EncSame m m' pos0 e`, which is `SameBytes m m' pos0 (e - pos0)`),
  for a `pos0` at or below the cursor of the call,

and the call meets `CallOk D e pos0 F i s scope st` (the entry bounds of a call of the walk, see
`DecodeEntry2`; `callOk_of_entry` gives it for the entry of the contract).

Main results (all with `D` the reference side and `D'` the other side):
- `decWalk_agree`: `decWalk D' m' e F i s scope st = decWalk D m e F i s scope st`.
- `stepInner_agree`: the body of one step (`stepInner`, as `decStep` without `decFinish`), its
  children the walks at fuel `F`; `decStep_agree` the same with `decFinish`.
- `decPart_agree`, `decFields_agree`, `decFixedEntries_agree`: the loops of labels 30, 40 and 20/52.
- `stepInner_mem`, `decPart_mem`, `decFields_mem`, `decLeaf_mem`, `decBitList_mem`,
  `decElems_mem`, `decVarEntries_mem`: the memory change alone, for any child function `c` (with
  `Agree D m e pos0 F c` where the loop needs it).
- `walk_agree_of_valid`: the same from `DescriptorValid m d`, `AgreeOn (descriptorBytes m d) m m'`
  and `AgreeOn (Within pos0 (e - pos0)) m m'` for the two descriptors `descriptorAt m d` and
  `descriptorAt m' d`.
-/
set_option linter.unusedSectionVars false

namespace Ssz.Proofs.Reference.DecodeAgree

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeBounds2 Ssz.Proofs.Reference.DecodeEntry2
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.DecodeRel

/-- `m'` equals `m` on the encoded bytes `[lo, e)`. -/
abbrev EncSame (m m' : Memory) (lo e : Nat) : Prop := SameBytes m m' lo (e - lo)

/-- The body of one `decStep` (all of it but `decFinish`): the same term as
`Ssz.RISCV64.ssz_decode_value.stepInner`. -/
def stepInner (D : Descriptor) (m : Memory) (child : DecChild) (e i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) : Except Nat DState :=
  let n := nodeRec D i
  if s.form ≠ formPlace then
    let st0 := { st with next := s.p + n.valueFixed }
    if n.kind = kindContainer then decFields D m child n s.p scope e st0
    else decPart D m child i n (s.p + 8) s.p scope e st0
  else if n.sszSize = 0 then decPart D m child i n s.p s.b scope e st
  else if n.kind = kindContainer then decFields D m child n s.p scope e st
  else if n.kind = kindVector then
    if scope ≠ n.sszSize then .error Status.SCOPE
    else
      let en := nodeRec D n.element
      decFixedEntries child n.element n.length s.p en.memSize s.b en.sszSize st
  else decLeaf m n s.p scope e st

theorem decStep_eq' (D : Descriptor) (m : Memory) (child : DecChild) (e i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) : decStep D m child e i s scope st = decFinish s (stepInner D m child e i s scope st) := rfl

/-! ## Reading agreeing bytes -/

section Reads
variable {m m' : Memory} {lo e : Nat}

theorem enc_sb (h : EncSame m m' lo e) {a n : Nat} (hl : lo ≤ a) (hr : a + n ≤ e) : SameBytes m m' a n :=
  sb_sub h hl (by omega)

theorem enc_u32 (h : EncSame m m' lo e) {a : Nat} (hl : lo ≤ a) (hr : a + 4 ≤ e) :
    u32At m' a = u32At m a :=
  readLE_same 4 a (enc_sb h hl hr)

theorem enc_byte (h : EncSame m m' lo e) {a : Nat} (hl : lo ≤ a) (hr : a < e) :
    byteAt m' a = byteAt m a := by
  have := byteAt_same (enc_sb h hl (n := 1) (by omega)) 0 (by omega)
  simpa using this

theorem enc_bytes (h : EncSame m m' lo e) {a n : Nat} (hl : lo ≤ a) (hr : a + n ≤ e) :
    bytesAt m' a n = bytesAt m a n :=
  bytesAt_same (enc_sb h hl hr)

end Reads

/-- A fold of equal steps. -/
theorem foldlM_ext {α β : Type} (f g : β → α → Except Nat β) :
    ∀ (l : List α) (b : β), (∀ b x, x ∈ l → f b x = g b x) → l.foldlM f b = l.foldlM g b
  | [], b, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldlM_cons]
    rw [h b x (by simp)]
    cases hg : g b x with
    | error c => rfl
    | ok b' => exact foldlM_ext f g l b' (fun b y hy => h b y (by simp [hy]))

/-! ## `decFinish` is injective -/

theorem decFinish_inj (s : SlotRef) {r r' : Except Nat DState} (h : decFinish s r = decFinish s r') :
    r = r' := by
  by_cases hf : s.form = formNested
  · cases r with
    | error c =>
      cases r' with
      | error c' => rw [finish_error, finish_error] at h; rw [h]
      | ok st' => rw [finish_error, finish_ok, if_pos hf] at h; cases h
    | ok st =>
      cases r' with
      | error c' => rw [finish_error, finish_ok, if_pos hf] at h; cases h
      | ok st' =>
        rw [finish_ok, finish_ok, if_pos hf, if_pos hf] at h
        simp only [Except.ok.injEq] at h
        obtain ⟨pos, next, ws⟩ := st
        obtain ⟨pos', next', ws'⟩ := st'
        simp only [DState.store, DState.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1; subst h2
        rw [List.append_cancel_right h3]
  · rw [show decFinish s r = r from by
      cases r with
      | error c => rfl
      | ok st => rw [finish_ok, if_neg hf],
      show decFinish s r' = r' from by
      cases r' with
      | error c => rfl
      | ok st => rw [finish_ok, if_neg hf]] at h
    exact h

/-! ## Leaves and loops that read the encoding -/

theorem decLeaf_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (n : TypeNode) (p scope : Nat)
    (st : DState) (hs : n.sszSize ≠ 0) (hl : lo ≤ st.pos) :
    decLeaf m' n p scope e st = decLeaf m n p scope e st := by
  unfold decLeaf
  by_cases h1 : scope ≠ n.sszSize
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : e < st.pos + n.sszSize
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  have hb1 : byteAt m' st.pos = byteAt m st.pos := enc_byte hb hl (by omega)
  have hb2 : byteAt m' (st.pos + n.sszSize - 1) = byteAt m (st.pos + n.sszSize - 1) :=
    enc_byte hb (by omega) (by omega)
  have hb3 : bytesAt m' st.pos n.sszSize = bytesAt m st.pos n.sszSize := enc_bytes hb hl (by omega)
  rw [hb1, hb2, hb3]

theorem decBitList_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (n : TypeNode) (r b scope : Nat)
    (st : DState) (hl : lo ≤ st.pos) :
    decBitList m' n r b scope e st = decBitList m n r b scope e st := by
  unfold decBitList
  by_cases h1 : e < st.pos + scope
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : scope = 0
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  have hall : ∀ k, k < scope → byteAt m' (st.pos + k) = byteAt m (st.pos + k) :=
    fun k hk => enc_byte hb (by omega) (by omega)
  have hlast' : byteAt m' (st.pos + scope - 1) = byteAt m (st.pos + scope - 1) := by
    rw [show st.pos + scope - 1 = st.pos + (scope - 1) by omega]
    exact hall (scope - 1) (by omega)
  have hall' : ((List.range scope).all fun k => decide ((byteAt m' (st.pos + k)).toNat = 0)) =
      ((List.range scope).all fun k => decide ((byteAt m (st.pos + k)).toNat = 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hh k hk => by rw [← hall k hk]; exact hh k hk,
      fun hh k hk => by rw [hall k hk]; exact hh k hk⟩
  dsimp only
  rw [hlast', hall']
  by_cases h3 : (byteAt m (st.pos + scope - 1)).toNat = 0
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3]
  have hlt : (byteAt m (st.pos + scope - 1)).toNat < 256 := (byteAt m (st.pos + scope - 1)).toBitVec.isLt
  have hd : Nat.log2 (byteAt m (st.pos + scope - 1)).toNat < 8 := (Nat.log2_lt h3).mpr (by omega)
  generalize Nat.log2 (byteAt m (st.pos + scope - 1)).toNat = d at hd ⊢
  by_cases h4 : n.length < d + 8 * (scope - 1)
  · rw [if_pos h4, if_pos h4]
  rw [if_neg h4, if_neg h4]
  have hdata : (d + 8 * (scope - 1) + 7) / 8 ≤ scope := by omega
  rw [enc_bytes hb hl (by omega)]
  by_cases hd0 : d = 0
  · simp only [hd0, if_true]
  · rw [if_neg hd0, if_neg hd0]
    have := hall ((d + 8 * (scope - 1) + 7) / 8 - 1) (by omega)
    rw [show st.pos + (d + 8 * (scope - 1) + 7) / 8 - 1 = st.pos + ((d + 8 * (scope - 1) + 7) / 8 - 1) by omega,
      this]

theorem checkOffsets_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (t scope count : Nat)
    (hl : lo ≤ t) (hc : t + 4 * count ≤ e) :
    checkOffsets m' t scope count = checkOffsets m t scope count := by
  unfold checkOffsets
  refine foldlM_ext _ _ _ _ (fun u k hk => ?_)
  have hk' := List.mem_range.mp hk
  have h1 : u32At m' (t + 4 * k) = u32At m (t + 4 * k) := enc_u32 hb (by omega) (by omega)
  by_cases h : k + 1 < count
  · have h2 : u32At m' (t + 4 * (k + 1)) = u32At m (t + 4 * (k + 1)) := enc_u32 hb (by omega) (by omega)
    rw [if_pos h, if_pos h, h1, h2]
  · rw [if_neg h, if_neg h, h1]

theorem nestedStep_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (c : DecChild) (en t scope count : Nat)
    (st : DState) (k : Nat) (hl : lo ≤ t) (hc : t + 4 * count ≤ e) (hk : k < count) :
    nestedStep m' c en t scope count st k = nestedStep m c en t scope count st k := by
  unfold nestedStep nestedStop
  have h1 : u32At m' (t + 4 * k) = u32At m (t + 4 * k) := enc_u32 hb (by omega) (by omega)
  by_cases h : k + 1 < count
  · have h2 : u32At m' (t + 4 * (k + 1)) = u32At m (t + 4 * (k + 1)) := enc_u32 hb (by omega) (by omega)
    rw [if_pos h, if_pos h, h1, h2]
  · rw [if_neg h, if_neg h, h1]

theorem varTable_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (n : TypeNode) (scope t : Nat)
    (hl : lo ≤ t) (hv : n.kind = kindVector → n.length ≠ 0) :
    varTable m' n scope e t = varTable m n scope e t := by
  unfold varTable
  dsimp only
  by_cases hk : n.kind = kindVector
  · rw [if_pos hk, if_pos hk]
    by_cases h1 : scope < 4 * n.length
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : e < t + 4 * n.length
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    have := hv hk
    rw [enc_u32 hb hl (by omega)]
  · rw [if_neg hk, if_neg hk]
    by_cases h1 : scope < 4
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : e < t + 4
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    rw [enc_u32 hb hl (by omega)]

theorem decVarEntries_mem {m m' : Memory} {lo e : Nat} (hb : EncSame m m' lo e) (c : DecChild) (n : TypeNode)
    (r b scope : Nat) (st : DState) (hl : lo ≤ st.pos) (hv : n.kind = kindVector → n.length ≠ 0) :
    decVarEntries m' c n r b scope e st = decVarEntries m c n r b scope e st := by
  rw [varEntries_eq (m := m') (e := e) (scope := scope) c n r b st,
    varEntries_eq (m := m) (e := e) (scope := scope) c n r b st, varTable_mem hb n scope st.pos hl hv]
  cases hT : varTable m n scope e st.pos with
  | error c' => rfl
  | ok count =>
    have hb4 : st.pos + 4 * count ≤ e := by
      unfold varTable at hT
      dsimp only at hT
      revert hT
      repeat' split
      all_goals intro h
      all_goals (try simp only [reduceCtorEq] at h)
      all_goals (simp only [Except.ok.injEq] at h; subst h; omega)
    dsimp only
    rw [checkOffsets_mem hb st.pos scope count hl hb4]
    cases hco : checkOffsets m st.pos scope count with
    | error c' => rfl
    | ok u =>
      cases u
      dsimp only
      exact foldlM_ext _ _ _ _ (fun s k hk => nestedStep_mem hb c n.element st.pos scope count s k hl hb4
        (List.mem_range.mp hk))

theorem decElems_mem {D D' : Descriptor} {m m' : Memory} {lo e : Nat} (hS : DescSame D D') (hb : EncSame m m' lo e)
    {n : TypeNode} (hel : n.element < D.nodesCount) (hv : n.kind = kindVector → n.length ≠ 0) (c : DecChild)
    (r b scope : Nat) (st : DState) (hl : lo ≤ st.pos) :
    decElems D' m' c n r b scope e st = decElems D m c n r b scope e st := by
  unfold decElems
  dsimp only
  rw [nodeRec_same hS hel]
  by_cases hes : (nodeRec D n.element).sszSize ≠ 0
  · rw [if_pos hes, if_pos hes]
  rw [if_neg hes, if_neg hes]
  by_cases h0 : n.kind ≠ kindVector ∧ scope = 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  exact decVarEntries_mem hb c n r b scope st hl hv

theorem decPart_mem {D D' : Descriptor} {m m' : Memory} {lo e : Nat} (hS : DescSame D D') (hN : MerkleSeq.AllValid D)
    (hE : D.NoEmptyVector) (hb : EncSame m m' lo e) {i : Nat} (hi : i < D.nodesCount)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hs : (nodeRec D i).sszSize = 0)
    (c : DecChild) (r b scope : Nat) (st : DState) (hl : lo ≤ st.pos) :
    decPart D' m' c i (nodeRec D i) r b scope e st = decPart D m c i (nodeRec D i) r b scope e st := by
  have hn := node_of_lt hi
  unfold decPart
  by_cases k1 : (nodeRec D i).kind = kindContainer
  · rw [if_pos k1, if_pos k1]
  rw [if_neg k1, if_neg k1]
  by_cases k2 : (nodeRec D i).kind = kindByteList
  · rw [if_pos k2, if_pos k2]
    by_cases h1 : (nodeRec D i).length < scope
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : e < st.pos + scope
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    rw [enc_bytes hb hl (by omega)]
  rw [if_neg k2, if_neg k2]
  by_cases k3 : (nodeRec D i).kind = kindBitList
  · rw [if_pos k3, if_pos k3]
    exact decBitList_mem hb _ r b scope st hl
  rw [if_neg k3, if_neg k3]
  obtain ⟨dd, hdd, hw⟩ := hwf
  have hkind := DecodeComposes.var_kinds hN D.fuel i dd hdd hw _ hn hs
  have hk : (nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList := by
    rcases hkind with h | h | h | h | h
    · exact absurd h k2
    · exact absurd h k3
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k1
  obtain ⟨_, hel⟩ := elem_order hN hn hk
  exact decElems_mem hS hb hel (fun hv => hE i hi _ hn hv) c r b scope st hl

/-! ## Containers -/

theorem fixedPass_desc {D D' : Descriptor} (c : DecChild) (v e : Nat) (fs : List TypeField) (st : DState)
    (h : ∀ f ∈ fs, nodeRec D' f.node = nodeRec D f.node) :
    decFixedPass D' c v e fs st = decFixedPass D c v e fs st := by
  unfold decFixedPass
  exact foldlM_ext _ _ fs st (fun st f hf => by simp only [h f hf])

theorem varSpans_cons_cons (m : Memory) (enc scope : Nat) (f g : TypeField) (rest : List TypeField) :
    varSpans m enc scope (f :: g :: rest) =
      (f, u32At m (enc + f.sszOffset), u32At m (enc + g.sszOffset)) :: varSpans m enc scope (g :: rest) := rfl

theorem varSpans_single (m : Memory) (enc scope : Nat) (f : TypeField) :
    varSpans m enc scope [f] = [(f, u32At m (enc + f.sszOffset), scope)] := rfl

theorem varSpans_eq {m m' : Memory} (enc scope : Nat) :
    ∀ (l : List TypeField), (∀ f ∈ l, u32At m' (enc + f.sszOffset) = u32At m (enc + f.sszOffset)) →
      varSpans m' enc scope l = varSpans m enc scope l
  | [], _ => rfl
  | [f], h => by rw [varSpans_single, varSpans_single, h f (by simp)]
  | f :: g :: rest, h => by
    have ih := varSpans_eq enc scope (g :: rest) (fun x hx => h x (by simp [hx]))
    rw [varSpans_cons_cons, varSpans_cons_cons, ih, h f (by simp), h g (by simp)]

theorem varOff_le (D : Descriptor) (fs : List TypeField)
    (hoff : ∀ k (hk : k < fs.length), fs[k].sszOffset = ((fs.take k).map (EncodeComposes.fw D)).sum)
    (hfw : ∀ f ∈ fs, fieldVariable f = true → EncodeComposes.fw D f = 4) :
    ∀ f ∈ fs, fieldVariable f = true → f.sszOffset + 4 ≤ (fs.map (EncodeComposes.fw D)).sum := by
  intro f hf hv
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have h1 := hoff k hk
  have h2 := hfw _ hf hv
  have h3 := congrArg List.sum (List.take_append_drop (k + 1) (fs.map (EncodeComposes.fw D)))
  rw [List.sum_append, ← List.map_take, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append,
    List.sum_append] at h3
  simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h3
  omega

theorem decFields_mem {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) {v : Nat} {st0 : DState}
    (hF : FieldsAt D i s st v st0) (c : DecChild) (hc : Agree D m e pos0 F c) :
    decFields D' m' c (nodeRec D i) v scope e st0 = decFields D m c (nodeRec D i) v scope e st0 := by
  have hi : i < D.nodesCount := hp.1.1.1
  have hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok () := hp.1.1.2.2.1
  have hk := hF.1
  have hn := node_of_lt hi
  have hst0 : st0.pos = st.pos := by rcases hF.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hp0 : pos0 ≤ st.pos := hp.1.2.1
  have hpe : st.pos ≤ e := hp.1.1.2.2.2.1
  have hb' : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56 := ⟨hp.1.2.2.1, hp.1.2.2.2.1⟩
  have hF' : 2 * (D.nodesCount - i) ≤ F + 1 := by
    have := hp.2; unfold needW at this; split at this <;> omega
  obtain ⟨fs, hfs, _, hrec, _, hvar⟩ := EncodeComposes.container_facts D hN i _ hn hk
  have hfr := EncodeComposes.fieldRecs_eq D _ fs hfs
  have hfr' : fieldRecs D' (nodeRec D i) = fs :=
    EncodeComposes.fieldRecs_eq D' _ fs (by rw [fieldsOf_same hS]; exact hfs)
  have hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧
      (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨cn, hcn, hlt, hfv, _⟩ := hrec k hk'
    rw [EncodeComposes.nodeRec_of hcn, hfv]
    exact ⟨hlt, MerkleReaders.node_lt hcn, by simp⟩
  have hnode : ∀ f ∈ fs, nodeRec D' f.node = nodeRec D f.node :=
    fun f hf => nodeRec_same hS (hff f hf).2.1
  have hfw : ∀ f ∈ fs, fieldVariable f = true → EncodeComposes.fw D f = 4 := by
    intro f hf hv
    have h0 := (hff f hf).2.2.mp hv
    unfold EncodeComposes.fw EncodeComposes.headOf
    exact if_pos h0
  have hoff : ∀ k (hk : k < fs.length), fs[k].sszOffset = ((fs.take k).map (EncodeComposes.fw D)).sum := by
    intro k hk'
    obtain ⟨_, _, _, _, hso⟩ := hrec k hk'
    exact hso
  have hvo := varOff_le D fs hoff hfw
  obtain ⟨hpass, hpost⟩ := fixedPass_congr hN hE hb' i _ hn hk hwf fs hfs hff F hF' c hc v st0
    ⟨by rw [hst0]; exact hp0, by rw [hst0]; exact hpe⟩
  unfold decFields
  dsimp only
  rw [hfr', hfr, fixedPass_desc c v e fs st0 hnode, hpass]
  cases hst1 : decFixedPass D (decWalk D m e F) v e fs st0 with
  | error c' => rfl
  | ok st1 =>
    have hpp := DecodeRequests2.pass_pos (m := m) hN hE hp hF fs.length
      (by rw [hfr]) st1 (by rw [hfr, List.take_length]; exact hst1)
    rw [hfr, List.take_length] at hpp
    dsimp only
    have hu : ∀ f ∈ fs, fieldVariable f = true →
        u32At m' (st0.pos + f.sszOffset) = u32At m (st0.pos + f.sszOffset) := by
      intro f hf hv
      have := hvo f hf hv
      refine enc_u32 hb (by omega) (by omega)
    cases hfl : fs.filter fieldVariable with
    | nil => rfl
    | cons f0 rest =>
      dsimp only
      have hall : ∀ f ∈ f0 :: rest, u32At m' (st0.pos + f.sszOffset) = u32At m (st0.pos + f.sszOffset) := by
        intro f hf
        rw [← hfl] at hf
        have := List.mem_filter.mp hf
        exact hu f this.1 this.2
      rw [hall f0 (by simp), varSpans_eq st0.pos scope (f0 :: rest) hall]

/-! ## One step -/

theorem stepInner_mem {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) (c : DecChild)
    (hc : Agree D m e pos0 F c) :
    stepInner D' m' c e i s scope st = stepInner D m c e i s scope st := by
  have hi : i < D.nodesCount := hp.1.1.1
  have hform : FormOk D i s := hp.1.1.2.1
  have hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok () := hp.1.1.2.2.1
  have hp0 : pos0 ≤ st.pos := hp.1.2.1
  have hn := node_of_lt hi
  unfold stepInner
  dsimp only
  rw [nodeRec_same hS hi]
  by_cases hpl : s.form = formPlace
  · have hpl' : ¬ s.form ≠ formPlace := fun h => h hpl
    rw [if_neg hpl', if_neg hpl']
    by_cases hs : (nodeRec D i).sszSize = 0
    · rw [if_pos hs, if_pos hs]
      exact decPart_mem hS hN hE hb hi hwf hs c s.p s.b scope st hp0
    rw [if_neg hs, if_neg hs]
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk, if_pos hk]
      exact decFields_mem hS hN hE hb hp (v := s.p) (st0 := st) ⟨hk, rfl, Or.inr ⟨hpl, hs, rfl⟩⟩ c hc
    rw [if_neg hk, if_neg hk]
    by_cases hv : (nodeRec D i).kind = kindVector
    · rw [if_pos hv, if_pos hv]
      by_cases h1 : scope ≠ (nodeRec D i).sszSize
      · rw [if_pos h1, if_pos h1]
      rw [if_neg h1, if_neg h1]
      obtain ⟨_, hel⟩ := elem_order hN hn (Or.inl hv)
      rw [nodeRec_same hS hel]
    rw [if_neg hv, if_neg hv]
    exact decLeaf_mem hb _ s.p scope st hs hp0
  · rw [if_pos hpl, if_pos hpl]
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    by_cases hk : (nodeRec D i).kind = kindContainer
    · rw [if_pos hk, if_pos hk]
      exact decFields_mem hS hN hE hb hp (v := s.p) (st0 := { st with next := s.p + (nodeRec D i).valueFixed })
        ⟨hk, rfl, Or.inl ⟨hpl, rfl⟩⟩ c hc
    rw [if_neg hk, if_neg hk]
    exact decPart_mem hS hN hE hb hi hwf hs c (s.p + 8) s.p scope _ hp0

/-! ## The walks agree -/

/-- **The whole walk.** `D'`, `m'` against `D`, `m`: the same verdict, `pos`, `next` and the same
list of stores, for every fuel and every call that meets `CallOk` on the reference side. -/
theorem decWalk_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) :
    ∀ (F j : Nat) (t : SlotRef) (sc : Nat) (st : DState), CallOk D e pos0 F j t sc st →
      decWalk D' m' e F j t sc st = decWalk D m e F j t sc st := by
  intro F
  induction F with
  | zero => intro j t sc st _; rfl
  | succ F ih =>
    intro j t sc st h
    have hc : Agree D m e pos0 F (decWalk D' m' e F) := fun j' t' sc' st' h' => ih j' t' sc' st' h'
    rw [decWalk_succ, decWalk_succ]
    have h1 : decStep D' m' (decWalk D' m' e F) e j t sc st = decStep D m (decWalk D' m' e F) e j t sc st := by
      rw [decStep_eq', decStep_eq', stepInner_mem hS hN hE hb h _ hc]
    rw [h1]
    exact step_congr hN hE F j t sc st h _ hc

/-- The walks one level down agree on every call of the reference side's `CallOk`. -/
theorem walk_agreeOn {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) (F : Nat) :
    Agree D m e pos0 F (decWalk D' m' e F) :=
  fun j t sc st h => decWalk_agree hS hN hE hb F j t sc st h

/-- **One step, the body.** The body of a step of `decWalk` at fuel `F + 1` (`decStep` without
`decFinish`), its children the walks at fuel `F`. For the top call of `ssz_decode_value`, take
`F = childFuel D`. -/
theorem stepInner_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) :
    stepInner D' m' (decWalk D' m' e F) e i s scope st = stepInner D m (decWalk D m e F) e i s scope st := by
  have hc := walk_agreeOn hS hN hE hb F
  rw [stepInner_mem hS hN hE hb hp _ hc]
  have h2 := step_congr hN hE F i s scope st hp _ hc
  rw [decStep_eq', decStep_eq'] at h2
  exact decFinish_inj s h2

/-- One step with `decFinish`. -/
theorem decStep_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) :
    decStep D' m' (decWalk D' m' e F) e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  rw [decStep_eq', decStep_eq', stepInner_agree hS hN hE hb hp]

/-- Label 30 of a step (`decPart`), its children the walks at fuel `F`. -/
theorem decPart_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e)
    (hb' : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56) {i : Nat} (hi : i < D.nodesCount)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hs : (nodeRec D i).sszSize = 0) (F : Nat)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (hFc : (nodeRec D i).kind = kindContainer → 2 * (D.nodesCount - i) ≤ F)
    (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decPart D' m' (decWalk D' m' e F) i (nodeRec D i) r b scope e st =
      decPart D m (decWalk D m e F) i (nodeRec D i) r b scope e st := by
  have hc := walk_agreeOn hS hN hE hb F
  rw [decPart_mem hS hN hE hb hi hwf hs _ r b scope st hI.1]
  exact part_congr hN hE hb' i hi hwf hs F hF hFc _ hc r b scope hsc st hI

/-- Label 40 of a step (`decFields`), its children the walks at fuel `F`; `hF` says how the step
reaches label 40 (`FieldsAt`). -/
theorem decFields_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) {v : Nat} {st0 : DState}
    (hF : FieldsAt D i s st v st0) :
    decFields D' m' (decWalk D' m' e F) (nodeRec D i) v scope e st0 =
      decFields D m (decWalk D m e F) (nodeRec D i) v scope e st0 := by
  have hc := walk_agreeOn hS hN hE hb F
  have hi : i < D.nodesCount := hp.1.1.1
  have hst0 : st0.pos = st.pos := by rcases hF.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hF' : 2 * (D.nodesCount - i) ≤ F + 1 := by
    have := hp.2; unfold needW at this; split at this <;> omega
  rw [decFields_mem hS hN hE hb hp hF _ hc]
  refine fields_congr hN hE ⟨hp.1.2.2.1, hp.1.2.2.2.1⟩ i hi hp.1.1.2.2.1 hF.1 F hF' _ hc v scope hp.1.2.2.2.2
    st0 ⟨by rw [hst0]; exact hp.1.2.1, by rw [hst0]; exact hp.1.1.2.2.2.1⟩ ?_
  intro h0
  obtain ⟨_, hv, hrest⟩ := hF
  rcases hrest with ⟨_, rfl⟩ | ⟨_, hne, _⟩
  · rw [hv]
  · exact absurd h0 hne

/-- Labels 20 and 52 (`decFixedEntries`), its children the walks at fuel `F`. -/
theorem decFixedEntries_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e)
    (hb' : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hes : (nodeRec D n.element).sszSize ≠ 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (count a stride b : Nat) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decFixedEntries (decWalk D' m' e F) n.element count a stride b (nodeRec D n.element).sszSize st =
      decFixedEntries (decWalk D m e F) n.element count a stride b (nodeRec D n.element).sszSize st :=
  fixedEntries_congr hN hE hb' i n hn hk hwf hes F hF _ (walk_agreeOn hS hN hE hb F) count a stride b st hI

/-- Labels 60 to 67 (`decVarEntries`), its children the walks at fuel `F`. -/
theorem decVarEntries_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e)
    (hb' : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hes : (nodeRec D n.element).sszSize = 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decVarEntries m' (decWalk D' m' e F) n r b scope e st = decVarEntries m (decWalk D m e F) n r b scope e st := by
  have hi : i < D.nodesCount := MerkleReaders.node_lt hn
  rw [decVarEntries_mem hb _ n r b scope st hI.1 (fun hv => hE i hi n hn hv)]
  exact varEntries_congr hN hE hb' i n hn hk hwf hes F hF _ (walk_agreeOn hS hN hE hb F) r b scope hsc st hI

/-- Label 50 (`decElems`), its children the walks at fuel `F`. -/
theorem decElems_agree {D D' : Descriptor} {m m' : Memory} {e pos0 : Nat} (hS : DescSame D D')
    (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : EncSame m m' pos0 e)
    (hb' : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decElems D' m' (decWalk D' m' e F) n r b scope e st = decElems D m (decWalk D m e F) n r b scope e st := by
  have hi : i < D.nodesCount := MerkleReaders.node_lt hn
  obtain ⟨_, hel⟩ := elem_order hN hn hk
  rw [decElems_mem hS hb hel (fun hv => hE i hi n hn hv) _ r b scope st hI.1]
  have hc := walk_agreeOn hS hN hE hb F
  unfold decElems
  dsimp only
  by_cases hes : (nodeRec D n.element).sszSize ≠ 0
  · rw [if_pos hes, if_pos hes]
    by_cases h0 : scope = 0
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0]
    by_cases h1 : scope % (nodeRec D n.element).sszSize ≠ 0
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : n.length < scope / (nodeRec D n.element).sszSize
    · rw [if_pos h2, if_pos h2]
    rw [if_neg h2, if_neg h2]
    exact fixedEntries_congr hN hE hb' i n hn hk hwf hes F hF _ hc _ _ _ _ _
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
  · rw [if_neg hes, if_neg hes]
    have hes' : (nodeRec D n.element).sszSize = 0 := by omega
    by_cases h0 : n.kind ≠ kindVector ∧ scope = 0
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0]
    exact varEntries_congr hN hE hb' i n hn hk hwf hes' F hF _ hc r b scope hsc st hI

/-! ## From the two memories -/

/-- **From agreeing memories.** `m` and `m'` agree on the descriptor bytes of `d` (so
`descriptorAt m d` and `descriptorAt m' d` have the same view) and on the encoded bytes
`[pos0, e)`. The reference side is the call of `m`: its `CallOk` is `callOk_of_entry`. -/
theorem walk_agree_of_valid {m m' : Memory} {d e pos0 : Nat} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hdb : AgreeOn (Within pos0 (e - pos0)) m m')
    {F i : Nat} {s : SlotRef} {sc : Nat} {st : DState} (hp : CallOk (descriptorAt m d) e pos0 F i s sc st) :
    decWalk (descriptorAt m' d) m' e F i s sc st = decWalk (descriptorAt m d) m e F i s sc st := by
  have h1 : pos0 ≤ st.pos := hp.1.2.1
  have h2 : st.pos ≤ e := hp.1.1.2.2.2.1
  have h3 : e ≤ 2 ^ 56 := hp.1.2.2.2.1
  have h4 : 2 ^ 56 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  exact decWalk_agree (descSame_of_agree hdv hda) (allValid_of m d hdv) (noEmpty_of m d hdv)
    (sameBytes_of_agree hdb (by omega)) F i s sc st hp

/-- `stepInner_agree` from agreeing memories. -/
theorem stepInner_agree_of_valid {m m' : Memory} {d e pos0 : Nat} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hdb : AgreeOn (Within pos0 (e - pos0)) m m')
    {F i : Nat} {s : SlotRef} {sc : Nat} {st : DState} (hp : CallOk (descriptorAt m d) e pos0 (F + 1) i s sc st) :
    stepInner (descriptorAt m' d) m' (decWalk (descriptorAt m' d) m' e F) e i s sc st =
      stepInner (descriptorAt m d) m (decWalk (descriptorAt m d) m e F) e i s sc st := by
  have h1 : pos0 ≤ st.pos := hp.1.2.1
  have h2 : st.pos ≤ e := hp.1.1.2.2.2.1
  have h3 : e ≤ 2 ^ 56 := hp.1.2.2.2.1
  have h4 : 2 ^ 56 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  exact stepInner_agree (descSame_of_agree hdv hda) (allValid_of m d hdv) (noEmpty_of m d hdv)
    (sameBytes_of_agree hdb (by omega)) hp

end Ssz.Proofs.Reference.DecodeAgree
