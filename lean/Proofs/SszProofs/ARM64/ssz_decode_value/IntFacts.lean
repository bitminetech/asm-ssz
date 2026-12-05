import SszProofs.ARM64.ssz_decode_value.PathD
import SszProofs.Reference.DecodeRequests2

/-!
The three shared facts of the self call groups, proved: `errNZ : ErrNZ`,
`callStores : CallStores`, `baseLeI : BaseLe`.

- `ErrNZ` is the reference lemma `DecodeRequests2.walk_err_ne0`.
- `CallStores`: the reference lemma `DecodeRequests2.call_stores_hold` asks in addition that
  the stores made before the call lie in the value region (`WalkStoresIn m a st'`). That
  holds for every child call of the top step in write mode (`top_storesIn`): the top walk
  accepts (`DecodeEntry3.write_inside_entry`), the stores of every state at which the step
  calls a child stand in front of the stores of the accepted result (`wstep_ext`, one case
  for each `DecCall` constructor: the loop before the call is a prefix of the whole loop,
  and every later call and store only adds at the end), and `walkStoresIn_prefix` turns
  that into `WalkStoresIn`.
- `BaseLe` is the third part of the reference lemma `DecodeRequests.part_base_le`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Layout (SlotRef TypeField)
open Ssz.Reference (DState DecChild decWalk decStep decFinish nodeRec decFixedEntries decFixedPass decBodies
  decFields decPart decElems varSpans fieldRecs)
open Ssz.Proofs.Reference.CallSite.DecodeRel
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

/-! ## Stores only grow along one step -/

/-- When `R` accepts, its stores are those of `st` with more at the end. -/
def WExt (st : DState) (R : Except Nat DState) : Prop :=
  ∀ r, R = .ok r → ∃ ws, r.writes = st.writes ++ ws

theorem wext_trans {st st1 : DState} {R : Except Nat DState} (h1 : ∃ ws, st1.writes = st.writes ++ ws)
    (h : WExt st1 R) : WExt st R := by
  intro r hr
  obtain ⟨w1, e1⟩ := h1
  obtain ⟨w2, e2⟩ := h r hr
  exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

theorem wext_finish (s : SlotRef) {st : DState} {R : Except Nat DState} (h : WExt st R) :
    WExt st (decFinish s R) := by
  intro r hr
  cases R with
  | error c => simp [decFinish] at hr
  | ok r0 =>
    obtain ⟨ws, hws⟩ := h r0 rfl
    by_cases hn : s.form = Ssz.Layout.formNested
    · have e1 : decFinish s (.ok r0) = .ok (r0.store (s.p, Ssz.Layout.u64Bytes (r0.next - s.p))) := by
        simp [decFinish, hn]
      rw [e1] at hr
      have e2 := Except.ok.inj hr
      subst e2
      exact ⟨ws ++ [(s.p, Ssz.Layout.u64Bytes (r0.next - s.p))], by
        simp only [DState.store, hws, List.append_assoc]⟩
    · have e1 : decFinish s (.ok r0) = .ok r0 := by simp [decFinish, hn]
      rw [e1] at hr
      have e2 := Except.ok.inj hr
      subst e2
      exact ⟨ws, hws⟩

/-- A fold whose first part `l1` reaches `st'` and whose steps only add stores. -/
theorem wfold_ext {α : Type} (g : DState → α → Except Nat DState)
    (hg : ∀ st x st', g st x = .ok st' → ∃ ws, st'.writes = st.writes ++ ws)
    (l1 l2 : List α) (st st' : DState) (hpre : l1.foldlM g st = .ok st') : WExt st' ((l1 ++ l2).foldlM g st) := by
  intro r hr
  rw [List.foldlM_append, hpre] at hr
  exact Ssz.Proofs.Reference.DecodeRequests.foldlM_grows g hg l2 st' r hr

section
variable {D : Ssz.Layout.Descriptor} {m : Bytes} {e F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}

theorem walk_ext (j : Nat) (t : SlotRef) (sc : Nat) (st1 st2 : DState) (h : decWalk D m e F j t sc st1 = .ok st2) :
    ∃ ws, st2.writes = st1.writes ++ ws :=
  Ssz.Proofs.Reference.DecodeRequests.walk_grows D m e F j t sc st1 st2 h

theorem wbodies_ok (v : Nat) (sp : List (TypeField × Nat × Nat)) (st1 r : DState)
    (h : decBodies (decWalk D m e F) v sp st1 = .ok r) : ∃ ws, r.writes = st1.writes ++ ws := by
  unfold decBodies at h
  refine Ssz.Proofs.Reference.DecodeRequests.foldlM_grows _ (fun s0 q s1 hq => ?_) sp st1 r h
  obtain ⟨f, a, b⟩ := q
  exact walk_ext _ _ _ s0 s1 hq

/-- Container: from the state `st'` that pass 1 extends, the container's verdict extends it. -/
theorem wfields_ext (n : Ssz.Layout.TypeNode) (v : Nat) (st0 st' : DState)
    (hp : WExt st' (decFixedPass D (decWalk D m e F) v e (fieldRecs D n) st0)) :
    WExt st' (decFields D m (decWalk D m e F) n v scope e st0) := by
  intro r hr
  rw [fields_eq] at hr
  cases hq : decFixedPass D (decWalk D m e F) v e (fieldRecs D n) st0 with
  | error y => rw [hq] at hr; cases hr
  | ok st1 =>
    rw [hq] at hr
    have h1 := hp st1 hq
    dsimp only at hr
    split at hr
    · split at hr
      · cases hr
      · cases hr; exact h1
    · split at hr
      · cases hr
      · split at hr
        · cases hr
        · obtain ⟨w1, e1⟩ := h1
          obtain ⟨w2, e2⟩ := wbodies_ok _ _ st1 r hr
          exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

/-- **Prefix of a child call.** When the step accepts, its stores are those of the state at
which it calls any child (`DecCall`), with more at the end. -/
theorem wstep_ext {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : DecCall D m e F i s scope st j t sc st') : WExt st' (decStep D m (decWalk D m e F) e i s scope st) := by
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre =>
    unfold decStep; dsimp only
    rw [if_neg (fun h => h hpl), if_neg hs, if_neg hk, if_pos hv, if_neg (fun h => h hsc)]
    apply wext_finish
    unfold decFixedEntries at hpre ⊢
    obtain ⟨rest, hr⟩ := range_split k _ hkl
    rw [hr]
    exact wfold_ext _ (fun s0 x s1 h => walk_ext _ _ _ s0 s1 h) _ _ _ _ hpre
  | contPart hpl hs hk =>
    rw [step_part (Or.inr ⟨hpl, hs, rfl, rfl, rfl⟩)]
    unfold decPart; rw [if_pos hk]; dsimp only
    apply wext_finish
    intro r hr
    split at hr
    · cases hr
    · rename_i st1 h1
      cases hr
      obtain ⟨ws, hws⟩ := walk_ext _ _ _ _ _ h1
      exact ⟨ws ++ [Ssz.Reference.partRefWrite s.p st.next s.b 1], by
        simp only [DState.store, hws, List.append_assoc]⟩
  | fixedField v st0 hF k hkl hfv _ hpre =>
    rw [step_fields hF]
    apply wext_finish
    apply wfields_ext
    unfold decFixedPass at hpre ⊢
    rw [list_split (fieldRecs D (nodeRec D i)) k hkl]
    refine wfold_ext _ (fun s0 f s1 hq => ?_) _ _ _ _ hpre
    split at hq
    · split at hq
      · cases hq
      · cases hq; exact ⟨[], by simp⟩
    · exact walk_ext _ _ _ s0 s1 hq
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    rw [step_fields hF]
    apply wext_finish
    rw [fields_bodies _ _ v st0 st1 hpass f0 rest hfl hfirst hchk]
    unfold decBodies at hpre ⊢
    rw [list_split (varSpans m st0.pos scope (f0 :: rest)) k hkl]
    refine wfold_ext _ (fun s0 q s1 hq => ?_) _ _ _ _ hpre
    obtain ⟨f, a, b⟩ := q
    exact walk_ext _ _ _ s0 s1 hq
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    rw [step_part hP, part_elems _ hk1 hk2 hk3]
    apply wext_finish
    unfold decElems; dsimp only
    rw [if_pos hes, if_neg hsc0, if_neg (fun h => h hdiv), if_neg (Nat.not_lt.mpr hlen)]
    unfold decFixedEntries at hpre ⊢
    obtain ⟨rest, hr⟩ := range_split k _ hkl
    rw [hr]
    exact wfold_ext _ (fun s0 x s1 h => walk_ext _ _ _ s0 s1 h) _ _ _ _ hpre
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre =>
    rw [step_part hP, part_elems _ hk1 hk2 hk3]
    apply wext_finish
    unfold decElems; dsimp only
    rw [if_neg (fun h => h hes), if_neg hne, varEntries_eq, htab]; dsimp only
    rw [hchk]; dsimp only
    obtain ⟨rest, hr⟩ := range_split k count hkl
    rw [hr]
    exact wfold_ext _ (fun s0 x s1 h => walk_ext _ _ _ s0 s1 h) _ _ _ _ hpre

end

/-! ## The three facts -/

/-- Write mode: the stores made before any child call of the top step lie in the value
region. -/
theorem top_storesIn {m : Bytes} {a : Args} (he : entry m a) (hw : writes m a = true) {j : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (h : TopCall m a j t sc st') :
    Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn m a st' := by
  obtain ⟨hvf, r, hr, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.write_inside_entry m a he hw
  obtain ⟨ws, hws⟩ := wstep_ext h r hr
  exact Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_prefix m a he hw r (by rw [hvf]; exact hr) st' ws hws

/-- `ErrNZ`: a refusal code of the walk is not 0. -/
theorem errNZ : ErrNZ := fun D m en F i s sc st c h =>
  Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 D m en F i s sc st c h

/-- `CallStores`: the stores of the walk after a child call hold (write mode). -/
theorem callStores : CallStores := by
  intro m a he hw j t sc st' _ N st'' h _ hok m1 m2 h1 himg hkeep
  exact Ssz.Proofs.Reference.DecodeRequests2.call_stores_hold m a he hw h N hok (top_storesIn he hw h)
    m1 m2 h1 himg hkeep

/-- `BaseLe` (finding D1, now an entry part): `slot.b ≤ cursor.next` for a variable-size
value in place. -/
theorem baseLeI : BaseLe := fun m a he _ hpl hs =>
  (Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs).2.2

end Ssz.ARM64.ssz_decode_value
