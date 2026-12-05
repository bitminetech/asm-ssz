import SszProofs.ARM64.ssz_decode_value.PathE11

/-!
Group (e), label 67 and 68, the reference side and two cursor stores.

- `pe_nested_eq`: the walk of a part of variable-size elements after the offset checks is
  the fold of `nestedStep` from `nestedStart`.
- `nest_succ`, `nest_err_up`, `pe_nested_err`: one more turn of the fold; a refusal of turn
  `k` is the refusal of the call.
- `chk_at`: accepted offset checks give `start ≤ stop` for every entry (`nestedStop`).
- `pe_pos_store`: `CurAt` after the store of `cursor.pos`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState u32At decStep decFinish decElems DecChild nodeRec partRefWrite checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable nestedStep nestedStart nestedStop)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem nest_succ (f : DState → Nat → Except Nat DState) (s0 : DState) (k : Nat) :
    (List.range (k + 1)).foldlM f s0 = ((List.range k).foldlM f s0).bind (fun s => f s k) := by
  rw [List.range_succ, List.foldlM_append]
  cases (List.range k).foldlM f s0 with
  | error c => rfl
  | ok s =>
    show List.foldlM f s [k] = f s k
    cases h : f s k with
    | error c => simp only [List.foldlM_cons, h] <;> rfl
    | ok x => simp only [List.foldlM_cons, h] <;> rfl

theorem nest_err_up (f : DState → Nat → Except Nat DState) (s0 : DState) (x : Nat) :
    ∀ d k, (List.range k).foldlM f s0 = .error x → (List.range (k + d)).foldlM f s0 = .error x
  | 0, _, h => h
  | d + 1, k, h => by
    rw [← Nat.add_assoc, nest_succ, nest_err_up f s0 x d k h]
    rfl

/-- Accepted offset checks: every entry starts at or before its stop. -/
theorem chk_at {m : Bytes} {t scope count k : Nat} (h : checkOffsets m t scope count = .ok ()) (hk : k < count) :
    u32At m (t + 4 * k) ≤ nestedStop m t scope count k := by
  rw [chk_eq] at h
  have hsplit : List.range count = List.range (k + 1) ++ (List.range (count - (k + 1))).map (k + 1 + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hsplit, List.foldlM_append] at h
  have h1 : (List.range (k + 1)).foldlM (chkF m t scope count) () = .ok () := by
    cases hc : (List.range (k + 1)).foldlM (chkF m t scope count) () with
    | error c => rw [hc] at h; cases h
    | ok u => rfl
  have hk1 : (List.range k).foldlM (chkF m t scope count) () = .ok () := by
    rw [List.range_succ, List.foldlM_append] at h1
    cases hc : (List.range k).foldlM (chkF m t scope count) () with
    | error c => rw [hc] at h1; cases h1
    | ok u => rfl
  rw [chk_succ hk1] at h1
  unfold chkF at h1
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

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The walk of a part of variable-size elements after the offset checks. -/
theorem pe_nested_eq {r b : Nat} {stp : DState} (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hes : (en m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)) {count : Nat}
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
theorem pe_nested_err {r b : Nat} {stp : DState} (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hwalk : peWalk m a r b stp)
    (hes : (en m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) {k : Nat} {stk : DState} {c : Nat}
    (hkl : k < count)
    (hw : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok stk)
    (hk : nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count stk k = .error c) :
    wv m a = .error c := by
  rw [wv_eq, hwalk, pe_nested_eq hP hes hne htab hchk]
  have h1 : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .error c := by
    rw [nest_succ, hw]; exact hk
  have h2 := nest_err_up _ _ _ (count - (k + 1)) (k + 1) h1
  rw [show k + 1 + (count - (k + 1)) = count by omega] at h2
  rw [h2]; rfl

/-- `CurAt` after the store of `cursor.pos`. -/
theorem pe_pos_store (he : entry m a) (A : Adm e m a) {t u : State} {st : DState} {x : Nat} (hx : x < 2 ^ 64)
    (cur : CurAt m a t st) (si : StoresIn m a st)
    (hm : u.mem = t.mem.write64 (BitVec.ofNat 64 a.cursor + 0#64) (BitVec.ofNat 64 x)) :
    CurAt m a u { st with pos := x } := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have out : ∀ p, ¬Ssz.Layout.Within a.cursor 8 p → u.mem.read8 p = t.mem.read8 p := fun p hp => by
    rw [hm, read8_write64_out]
    intro hw; apply hp; unfold Ssz.Layout.Within; unfold Within at hw; bv_omega
  refine ⟨?_, ?_, fun hw => ?_⟩
  · show u64At _ a.cursor = x
    rw [u64At_read64 _ u.mem (fun _ => rfl), hm, BitVec.add_zero, read64_write64_same, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx]
  · show u64At _ (a.cursor + 8) = st.next % 2 ^ 64
    rw [← cur.next]
    exact u64At_congr fun i hi => out _ (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · intro p y hl
    rw [← cur.stores hw p y hl]
    obtain ⟨hp64, hv⟩ := si hw p y hl
    have hnc := (vr_facts he A hw hv).2.2.2.2.1
    simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
    rw [out _ (fun h => hnc (by
      unfold Ssz.Layout.Within at h ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at *; omega))]

/-- In write mode the `PartRef` of label 67 lies below 2^64 and in the value region. -/
theorem pe_nested_hr (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hwalk : peWalk m a r b stp)
    (hes : (en m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)) {count : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()) :
    writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
  intro hw
  have hstep : wv m a = decFinish (slotRef m a)
      ((List.range count).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
        (nestedStart r b stp count)) := by
    rw [wv_eq, hwalk, pe_nested_eq hP hes hne htab hchk]
  have hpw : (partRefWrite r stp.next b count).2.size = 16 := pe_pr_size _ _
  obtain ⟨h1, h2⟩ := pe_final_mem he hw hstep
    (fun s h => fold_prefix _ (fun _ _ _ h' => by unfold nestedStep at h'; exact kid_prefix h') _ _ _ h)
    (w := partRefWrite r stp.next b count)
    (by show _ ∈ stp.writes ++ [_]; exact List.mem_append_right _ (List.mem_singleton_self _))
  rw [hpw] at h1 h2
  exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
    fun j hj => h2 j hj⟩

end

end Ssz.ARM64.ssz_decode_value
