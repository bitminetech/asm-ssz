import SszProofs.X86_64.ssz_decode_value.PathE16

/-! Group (e) on x86-64, label 67 and the nested loop at 68: the reference side.

- `en_nest_succ`, `en_nest_err_up`: one more turn of a fold; a refusal in turn `k` is the refusal of the
  whole fold.
- `en_chk_at`: accepted offset checks give `start ≤ stop` for every entry (`nestedStop`).
- `en_tab_fit`: an accepted table fits the encoding and the scope.
- `en_nested_eq`: the walk of a part of variable size elements after the offset checks is the fold of
  `nestedStep` from `nestedStart`.
- `en_nested_err`: the walk of the call refuses when turn `k` refuses.
- `en_hW`: in write mode the `PartRef` of label 67 is a store of the walk.
- `childInN`: in write mode the stores of the child of entry `k` are stores of the walk (`ChildIn`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

set_option maxRecDepth 100000

theorem en_nest_succ (f : DState → Nat → Except Nat DState) (s0 : DState) (k : Nat) :
    (List.range (k + 1)).foldlM f s0 = ((List.range k).foldlM f s0).bind (fun s => f s k) := by
  rw [List.range_succ, List.foldlM_append]
  cases (List.range k).foldlM f s0 with
  | error c => rfl
  | ok s =>
    show List.foldlM f s [k] = f s k
    cases h : f s k with
    | error c => simp only [List.foldlM_cons, h] <;> rfl
    | ok x => simp only [List.foldlM_cons, h] <;> rfl

theorem en_nest_ok_step (f : DState → Nat → Except Nat DState) (s0 : DState) (k : Nat) (stk r' : DState)
    (hw : (List.range k).foldlM f s0 = .ok stk) (hk : f stk k = .ok r') :
    (List.range (k + 1)).foldlM f s0 = .ok r' := by
  rw [en_nest_succ, hw]; exact hk

theorem en_nest_err_step (f : DState → Nat → Except Nat DState) (s0 : DState) (k : Nat) (stk : DState) (c : Nat)
    (hw : (List.range k).foldlM f s0 = .ok stk) (hk : f stk k = .error c) :
    (List.range (k + 1)).foldlM f s0 = .error c := by
  rw [en_nest_succ, hw]; exact hk

theorem en_nest_err_up (f : DState → Nat → Except Nat DState) (s0 : DState) (x : Nat) :
    ∀ d k, (List.range k).foldlM f s0 = .error x → (List.range (k + d)).foldlM f s0 = .error x
  | 0, _, h => h
  | d + 1, k, h => by
    rw [← Nat.add_assoc, en_nest_succ, en_nest_err_up f s0 x d k h]
    rfl

/-- One turn of `checkOffsets`. -/
def enChkF (m : Bytes) (t scope count : Nat) : Unit → Nat → Except Nat Unit := fun _ k =>
  if k + 1 < count then
    if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_UNORDERED else .ok ()
  else if scope < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_PAST_SCOPE else .ok ()

theorem en_chk_eq (m : Bytes) (t scope count : Nat) :
    checkOffsets m t scope count = (List.range count).foldlM (enChkF m t scope count) () := rfl

theorem en_chk_succ {F : Unit → Nat → Except Nat Unit} {k : Nat} (h : (List.range k).foldlM F () = .ok ()) :
    (List.range (k + 1)).foldlM F () = F () k := by
  rw [List.range_succ, List.foldlM_append, h]
  show List.foldlM F () [k] = F () k
  cases h : F () k with
  | error c => simp only [List.foldlM_cons, h] <;> rfl
  | ok x => simp only [List.foldlM_cons, h] <;> rfl

/-- Accepted offset checks: every entry starts at or before its stop. -/
theorem en_chk_at {m : Bytes} {t scope count k : Nat} (h : checkOffsets m t scope count = .ok ())
    (hk : k < count) : u32At m (t + 4 * k) ≤ nestedStop m t scope count k := by
  rw [en_chk_eq] at h
  have hsplit : List.range count = List.range (k + 1) ++ (List.range (count - (k + 1))).map (k + 1 + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hsplit, List.foldlM_append] at h
  have h1 : (List.range (k + 1)).foldlM (enChkF m t scope count) () = .ok () := by
    cases hc : (List.range (k + 1)).foldlM (enChkF m t scope count) () with
    | error c => rw [hc] at h; cases h
    | ok u => rfl
  have hk1 : (List.range k).foldlM (enChkF m t scope count) () = .ok () := by
    rw [List.range_succ, List.foldlM_append] at h1
    cases hc : (List.range k).foldlM (enChkF m t scope count) () with
    | error c => rw [hc] at h1; cases h1
    | ok u => rfl
  rw [en_chk_succ hk1] at h1
  unfold enChkF at h1
  unfold nestedStop
  by_cases hl : k + 1 < count
  · rw [if_pos hl] at h1 ⊢
    by_cases hu : u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k)
    · rw [if_pos hu] at h1; cases h1
    · omega
  · rw [if_neg hl] at h1 ⊢
    by_cases hu : scope < u32At m (t + 4 * k)
    · rw [if_pos hu] at h1; cases h1
    · omega

/-- An accepted table fits the encoding and the scope. -/
theorem en_tab_fit {m : Bytes} {n : TypeNode} {scope e t count : Nat}
    (h : varTable m n scope e t = .ok count) : t + 4 * count ≤ e ∧ 4 * count ≤ scope := by
  unfold varTable at h; dsimp only at h
  by_cases hk : n.kind = kindVector
  · rw [if_pos hk] at h
    by_cases h1 : scope < 4 * n.length
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : e < t + 4 * n.length
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : u32At m t ≠ 4 * n.length
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    cases h; omega
  · rw [if_neg hk] at h
    by_cases h1 : scope < 4
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : e < t + 4
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : u32At m t < 4
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    by_cases h4 : u32At m t % 4 ≠ 0
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h5 : scope < u32At m t
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    by_cases h6 : n.length < u32At m t / 4
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h7 : e < t + u32At m t
    · rw [if_pos h7] at h; cases h
    rw [if_neg h7] at h
    simp only [Except.ok.injEq] at h
    subst h
    omega

section
variable {m : Bytes} {a : Args}

/-- The walk of a part of variable size elements after the offset checks. -/
theorem en_nested_eq {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      (List.range count).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
        (nestedStart r b stp count) := by
  unfold decElems; dsimp only
  rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes), if_neg hne,
    Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, pe_pos hP, htab]
  dsimp only
  rw [hchk]

/-- The walk of the call refuses when turn `k` refuses. -/
theorem en_nested_err {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hpw : peWalk m a r b stp)
    (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) {k : Nat} {stk : DState} {c : Nat}
    (hkl : k < count)
    (hw : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok stk)
    (hk : nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count stk k = .error c) :
    walk m a = .error c := by
  rw [walk_step, hpw, en_nested_eq hP hes hne htab hchk]
  have h1 : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .error c := by
    exact en_nest_err_step _ _ _ _ _ hw hk
  have h2 := en_nest_err_up _ _ _ (count - (k + 1)) (k + 1) h1
  rw [show k + 1 + (count - (k + 1)) = count by omega] at h2
  rw [h2]; rfl

theorem en_step_prefix {c : Nat} {k : Nat} (st s' : DState)
    (h : nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) c st k = .ok s') :
    ∃ ws, s'.writes = st.writes ++ ws := by
  unfold nestedStep at h
  exact kid_prefix h

set_option maxHeartbeats 8000000 in
/-- In write mode the `PartRef` of label 67 is a store of the walk. -/
theorem en_hW {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hpw : peWalk m a r b stp)
    (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) :
    ∀ fin, walk m a = .ok fin → partRefWrite r stp.next b count ∈ fin.writes := by
  intro fin hfin
  have hfin' := hfin
  rw [walk_step, hpw, en_nested_eq hP hes hne htab hchk] at hfin'
  obtain ⟨stf, hstf, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ hfin'
  have hd : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf) := by
    rw [hpw, en_nested_eq hP hes hne htab hchk]; exact congrArg _ hstf
  have hg : ∀ s x s', nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count s x = .ok s' →
      ∃ ws, s'.writes = s.writes ++ ws := fun s x s' h' => en_step_prefix s s' h'
  have hk0 : (List.range 0).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok (nestedStart r b stp count) := rfl
  obtain ⟨ws, hws⟩ := fold_tail hg count 0 (nestedStart r b stp count) hk0
    (by rw [Nat.zero_add]; exact hstf)
  apply walk_mem hd hfin
  rw [hws]
  apply List.mem_append_left
  show partRefWrite r stp.next b count ∈ stp.writes ++ [partRefWrite r stp.next b count]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

set_option maxHeartbeats 8000000 in
/-- In write mode the stores of the child result of entry `k` are stores of the walk. -/
theorem childInN (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hpw : peWalk m a r b stp)
    (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) {k : Nat} (hk : k < count) {stk : DState}
    (hpre : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok stk) :
    ChildIn m a (nd m a).element ⟨stk.next, stk.next, formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk := by
  intro hw r' hkid p hp
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
  rw [← walk_eq] at hfin
  have hfin' := hfin
  rw [walk_step, hpw, en_nested_eq hP hes hne htab hchk] at hfin'
  obtain ⟨stf, hstf, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ hfin'
  have hd : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf) := by
    rw [hpw, en_nested_eq hP hes hne htab hchk]; exact congrArg _ hstf
  have hk1 : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok r' := by
    exact en_nest_ok_step _ _ _ _ _ hpre hkid
  have hg : ∀ s x s', nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count s x = .ok s' →
      ∃ ws, s'.writes = s.writes ++ ws := fun s x s' h' => en_step_prefix s s' h'
  have hfull : (List.range ((k + 1) + (count - (k + 1)))).foldlM
      (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count) (nestedStart r b stp count) =
      .ok stf := by
    rw [show (k + 1) + (count - (k + 1)) = count by omega]; exact hstf
  obtain ⟨ws, hws⟩ := fold_tail hg (count - (k + 1)) (k + 1) r' hk1 hfull
  obtain ⟨w, hwm, h1, h2⟩ := hp
  right
  refine ⟨hw, fin, hfin, ?_⟩
  exact ⟨w, walk_mem hd hfin w (by rw [hws]; exact List.mem_append_left _ hwm), h1, h2⟩

end

end Ssz.X86_64.ssz_decode_value
