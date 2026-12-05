import SszProofs.RISCV64.ssz_encode_value.Body

/-! The step bound: the instructions of one call, with its recursive calls, are at most
`stepsFor (encodedLength) (levels)`.

Each child call costs its own `stepsFor` and at most 256 more instructions. Its type has
fewer levels, so with `U = 256 × 3^(levels − 1)` a child of `s` bytes costs at most
`U × (s + 2)`. A child in place has at least one byte (fixed size), and a nested child
owns its 4 offset bytes, so the children cost at most `3U` per byte of the encoding. -/

namespace Ssz.RISCV64.ssz_encode_value

open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.Machine (Bytes)

set_option maxHeartbeats 4000000

theorem levels_pos {m : Bytes} {a : Args} (he : entry m a) : 1 ≤ levels m a := by
  obtain ⟨hv, hsv⟩ := entry_parts he
  obtain ⟨n', x, -, hx, -⟩ := hv.2.2.2.2.2.2.2.2.1 _ hsv.1
  have hx' : Builder.info (D m a) (D m a).fuel (nodeIndex m a) = some x := hx
  unfold levels Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  rw [hx']; exact Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos _ _ _ _ hx

/-- The steps one level of children may spend per byte: `256 × 3^(levels − 1)`. -/
def U (C : Call) : Nat := 256 * 3 ^ (levels C.m C.a - 1)

theorem sum_le {s n : Nat} {f g : Nat → Nat} (h : ∀ j, s ≤ j → j < s + n → f j ≤ g j) :
    ((List.range' s n).map f).sum ≤ ((List.range' s n).map g).sum := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have h1 := h s (le_refl _) (by omega)
    have h2 := ih (s := s + 1) (fun j a b => h j (by omega) (by omega))
    omega

theorem sum_tele {s n : Nat} {F d : Nat → Nat} (h : ∀ j, s ≤ j → j < s + n → F (j + 1) = F j + d j) :
    ((List.range' s n).map d).sum + F s = F (s + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    have h1 := h s (le_refl _) (by omega)
    have h2 := ih (s := s + 1) (fun j a b => h j (by omega) (by omega))
    rw [show s + (n + 1) = s + 1 + n by omega]; omega

theorem sum_add {s n : Nat} {f g : Nat → Nat} :
    ((List.range' s n).map (fun j => f j + g j)).sum = ((List.range' s n).map f).sum + ((List.range' s n).map g).sum := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => simp only [List.range'_succ, List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul {s n K : Nat} {d : Nat → Nat} :
    ((List.range' s n).map (fun j => K * d j)).sum = K * ((List.range' s n).map d).sum := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => simp only [List.range'_succ, List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_const {s n K : Nat} : ((List.range' s n).map fun _ => K).sum = K * n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => simp only [List.range'_succ, List.map_cons, List.sum_cons, ih]; ring

section
variable {C : Call} (href : entry C.m C.a)
include href

theorem bound_U : stepBound C.m C.a = 3 * U C * (encodedLength C.m C.a + 1) := by
  have h := levels_pos href
  unfold stepBound stepsFor U
  obtain ⟨l, hl⟩ : ∃ l, levels C.m C.a = l + 1 := ⟨levels C.m C.a - 1, by omega⟩
  rw [hl, Nat.add_sub_cancel, Nat.pow_succ]; ring

theorem U_ge : 256 ≤ U C := by
  unfold U; have := Nat.one_le_pow (levels C.m C.a - 1) 3 (by decide); omega

/-- One child call and at most 256 more instructions. -/
theorem child_le {lc s K : Nat} (hlc : lc + 1 ≤ levels C.m C.a) (hK : K ≤ 256) :
    K + stepsFor s lc ≤ U C * (s + 2) := by
  have h3 : 3 ^ lc ≤ 3 ^ (levels C.m C.a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hT1 := Nat.one_le_pow (levels C.m C.a - 1) 3 (by decide)
  unfold stepsFor U
  generalize 3 ^ (levels C.m C.a - 1) = T at *
  generalize 3 ^ lc = P at *
  nlinarith

/-- A child in place (at least one byte). -/
theorem child_fix {lc s K : Nat} (hlc : lc + 1 ≤ levels C.m C.a) (hK : K ≤ 256) (hs : 1 ≤ s) :
    K + stepsFor s lc ≤ 3 * U C * s := by
  have := child_le href (s := s) hlc hK
  have : U C * (s + 2) ≤ 3 * U C * s := by nlinarith
  omega

/-- A nested child with its 4 offset bytes. -/
theorem child_var {lc s K : Nat} (hlc : lc + 1 ≤ levels C.m C.a) (hK : K ≤ 256) :
    K + stepsFor s lc ≤ 3 * U C * (s + 4) := by
  have := child_le href (s := s) hlc hK
  have : U C * (s + 2) ≤ 3 * U C * (s + 4) := by nlinarith
  omega

end

/-! ## Label 60 -/

section
variable {C : Call} (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a)
include href hb

theorem comp_le (hs : (nodeRec (D C.m C.a) e0).sszSize ≠ 0) (hbk : ¬(nodeRec (D C.m C.a) e0).kind ≤ kindBoolean) :
    steps65 C e0 a 0 c ≤ 3 * U C * encodedLength C.m C.a + 1 := by
  obtain ⟨hv, hsv⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hv.2.2.2.2.2.2.2.2.1
  have hne : (D C.m C.a).NoEmptyVector := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hstep := step_elems (child := FW C) hb .empty
  have hfin : elemPre (D C.m C.a) (FW C) e0 a c .empty = Wfin C := by
    rw [Wfin, hstep, elems_comp _ hs hbk]; rfl
  let d : Nat → Nat := fun j => cbLen C e0 (elemSlot (D C.m C.a) e0 a j)
  have per : ∀ j, 0 ≤ j → j < 0 + c →
      15 + stepsFor (d j) (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0) ≤ 3 * U C * d j ∧
      (elemPre (D C.m C.a) (FW C) e0 a (j + 1) .empty).size = (elemPre (D C.m C.a) (FW C) e0 a j .empty).size + d j := by
    intro j _ hj
    have hpc : ParentCall C.m C.a e0 (elemSlot (D C.m C.a) e0 a j) (elemPre (D C.m C.a) (FW C) e0 a j .empty) :=
      .elemFixed hb hs hbk (by omega)
    obtain ⟨cb, ok, hok, hwalk, -, hlv, hfx, -⟩ := child_walk href hpc
    have hcb' : encodeValue (descriptorAt C.m C.a.desc) C.m e0 (elemSlot (D C.m C.a) e0 a j) =
        Ssz.Proofs.Reference.EncodeComposes.verdict true cb := by
      rw [hok.1, hfx hs]
    have hd : d j = cb.size := congrArg ByteArray.size hok.2.2.2
    obtain ⟨hcsv, -⟩ := child_slot href hpc
    obtain ⟨en, hen⟩ := node_of_encode hcb'
    have hs' : en.sszSize ≠ 0 := by rw [← Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]; exact hs
    have hsz := fixed_size hN hne hen hs' hcsv.2.1
    have hcbsz : cb.size = en.sszSize := (congrArg ByteArray.size hok.2.2.2).symm.trans hsz
    have hpos : 1 ≤ cb.size := by rw [hcbsz]; omega
    have hwalk' : FW C e0 (elemSlot (D C.m C.a) e0 a j) (elemPre (D C.m C.a) (FW C) e0 a j .empty) =
        elemPre (D C.m C.a) (FW C) e0 a j .empty ++ cb := hwalk
    have hlv' : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0 + 1 ≤ levels C.m C.a := hlv
    refine ⟨by rw [hd]; exact child_fix href (K := 15) (s := cb.size) hlv' (by decide) hpos, ?_⟩
    rw [elemPre_succ, hwalk', ByteArray.size_append, hd]
  have hsum := sum_le (s := 0) (n := c) (f := fun j => 15 + stepsFor (d j)
    (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0)) (g := fun j => 3 * U C * d j)
    (fun j h1 h2 => (per j h1 h2).1)
  have htel := sum_tele (s := 0) (n := c) (F := fun j => (elemPre (D C.m C.a) (FW C) e0 a j .empty).size) (d := d)
    (fun j h1 h2 => (per j h1 h2).2)
  rw [sum_mul] at hsum
  have h0 : (elemPre (D C.m C.a) (FW C) e0 a 0 .empty).size = 0 := rfl
  simp only [Nat.zero_add, h0, Nat.add_zero, hfin, ← len_fin href] at htel
  unfold steps65
  rw [Nat.sub_zero]
  rw [htel] at hsum
  exact Nat.add_le_add_right hsum 1

theorem var_le (hs : (nodeRec (D C.m C.a) e0).sszSize = 0) (w : Bool) :
    steps70 C e0 a 0 c w ≤ 3 * U C * encodedLength C.m C.a + 1 := by
  have hstep := step_elems (child := FW C) hb .empty
  have hfin : W70 C e0 c a c = Wfin C := by
    rw [Wfin, hstep, elems_nest _ hs]; rfl
  let d : Nat → Nat := fun j => cbLen C e0 (nestSlot C.m a j)
  have per : ∀ j, 0 ≤ j → j < 0 + c →
      step70 C e0 a j w ≤ 3 * U C * (d j + 4) ∧ (W70 C e0 c a (j + 1)).size = (W70 C e0 c a j).size + d j := by
    intro j _ hj
    have hpc : ParentCall C.m C.a e0 (nestSlot C.m a j) (nestPre C.m (FW C) e0 c a j .empty) :=
      .elemVar hb hs (by omega)
    obtain ⟨cb, ok, hok, hwalk, -, hlv, -, -⟩ := child_walk href hpc
    have hd : d j = cb.size := congrArg ByteArray.size hok.2.2.2
    have hge : 4 * c ≤ (W70 C e0 c a j).size := nestBefore_ge (D C.m C.a) C.m e0 c a j
    have hW1 : W70 C e0 c a (j + 1) = FW C e0 (nestSlot C.m a j) (nestPre C.m (FW C) e0 c a j .empty) := by
      rw [nestPre_eq]
      show nestBefore _ _ _ _ _ (j + 1) _ = _
      rw [nestBefore_succ]; unfold nestStep; simp
    have hwalk' : FW C e0 (nestSlot C.m a j) (nestPre C.m (FW C) e0 c a j .empty) =
        nestPre C.m (FW C) e0 c a j .empty ++ cb := hwalk
    have hlv' : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0 + 1 ≤ levels C.m C.a := hlv
    have hK : (if w then 35 else 26) ≤ 256 := by split <;> decide
    refine ⟨?_, ?_⟩
    · unfold step70
      have hd' : cbLen C e0 (nestSlot C.m a j) = cb.size := hd
      rw [hd', hd]
      exact child_var href (K := if w then 35 else 26) (s := cb.size) hlv' hK
    · rw [hW1, hwalk', ByteArray.size_append, nestPre_eq, patch_size' (W70 C e0 c a j) (4 * j) _ (by omega), hd]
  have hsum := sum_le (s := 0) (n := c) (f := fun j => step70 C e0 a j w) (g := fun j => 3 * U C * (d j + 4))
    (fun j h1 h2 => (per j h1 h2).1)
  have htel := sum_tele (s := 0) (n := c) (F := fun j => (W70 C e0 c a j).size) (d := d)
    (fun j h1 h2 => (per j h1 h2).2)
  rw [sum_mul, sum_add] at hsum
  have h4 : ((List.range' 0 c).map fun _ => 4).sum = 4 * c := by
    rw [sum_const]
  rw [h4] at hsum
  simp only [Nat.zero_add, W70_zero, hfin, ← len_fin href] at htel
  unfold steps70
  rw [Nat.sub_zero]
  have : 3 * U C * (((List.range' 0 c).map d).sum + 4 * c) = 3 * U C * encodedLength C.m C.a := by
    rw [← htel]
  omega

theorem steps60_le : steps60 C e0 c a ≤ 3 * U C * encodedLength C.m C.a + 14 := by
  have hU := U_ge href
  unfold steps60
  by_cases hs : (nodeRec (D C.m C.a) e0).sszSize = 0
  · rw [if_pos hs]
    have := var_le href hb hs (writes C.m C.a)
    omega
  rw [if_neg hs]
  by_cases hk : (nodeRec (D C.m C.a) e0).kind ≤ kindBoolean
  · rw [if_pos hk]
    have hstep := step_elems (child := FW C) hb .empty
    have hW : Wfin C = .empty ++ bytesAt C.m a (c * (nodeRec (D C.m C.a) e0).sszSize) := by
      rw [Wfin, hstep]; simp [encElems, hs, hk]
    have hL : encodedLength C.m C.a = c * (nodeRec (D C.m C.a) e0).sszSize := by
      rw [len_fin href, hW, ByteArray.size_append, bytesAt_size]; simp
    unfold copySteps
    rw [← hL]
    have : 7 * encodedLength C.m C.a ≤ 3 * U C * encodedLength C.m C.a := by nlinarith
    split <;> omega
  · rw [if_neg hk]
    have := comp_le href hb hs hk
    omega

end


/-! ## Label 40 -/

theorem P2_ge' (C : Call) (v k : Nat) : (encFixedPass (FW C) v (fsOf C) .empty).size ≤ (P2 C v k).size := by
  have hc : ∀ j t o, o.size ≤ (FW C j t o).size := fun j t o => walk_size _ _ _ _ _ _
  show _ ≤ (varBefore (FW C) v (fsOf C) k .empty).size
  unfold varBefore
  exact fold_mono _ (fun o f => by
    unfold varStep; split
    · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
    · exact Nat.le_refl _) _ _

theorem P2_zero (C : Call) (v : Nat) : (P2 C v 0).size = (P1 C v (fsOf C).length).size := by
  show (varBefore (FW C) v (fsOf C) 0 .empty).size = (fixedPre (FW C) v (fsOf C) (fsOf C).length .empty).size
  unfold varBefore fixedPre
  rw [List.take_zero, List.take_length]; rfl

section
variable {C : Call} (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include href hb

theorem P2_fin : P2 C v (fsOf C).length = Wfin C := by
  rw [Wfin, (step_fields hb .empty).1, Ssz.Proofs.Reference.EncodeWalk.fields_passes]
  show varBefore (FW C) v (fsOf C) (fsOf C).length .empty = _
  unfold varBefore encVarPass
  rw [List.take_length]; rfl

theorem fields_le (w : Bool) :
    stepsP1 C v 0 (fsOf C).length + stepsP2 C v 0 (fsOf C).length w ≤ 3 * U C * encodedLength C.m C.a + 2 := by
  obtain ⟨hv, hsv⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hv.2.2.2.2.2.2.2.2.1
  have hne : (D C.m C.a).NoEmptyVector := hv.2.2.2.2.2.2.2.2.2.2.2.1
  let cbk : Nat → Nat := fun k => cbLen C (fld C k).node (fieldSlot v (fld C k))
  let a1 : Nat → Nat := fun k => if fieldVariable (fld C k) = true then 4 else cbk k
  let b1 : Nat → Nat := fun k => if fieldVariable (fld C k) = true then cbk k else 0
  have per : ∀ k, 0 ≤ k → k < 0 + (fsOf C).length →
      step1 C v k + step2 C v k w ≤ 3 * U C * (a1 k + b1 k) ∧
      (P1 C v (k + 1)).size = (P1 C v k).size + a1 k ∧
      (P2 C v (k + 1)).size = (P2 C v k).size + b1 k := by
    intro k _ hk'
    have hk : k < (fsOf C).length := by omega
    obtain ⟨cnode, hcn, hflag⟩ := field_node hN hsv.1 hb hk
    have hsucc1 : P1 C v (k + 1) = fixedStep (FW C) v (P1 C v k) (fld C k) := by
      rw [fld_eq hk]; exact fixedPre_succ _ _ _ _ hk _
    have hsucc2 : P2 C v (k + 1) = varStep (FW C) v 0 (P2 C v k) (fld C k) := by
      show varBefore _ _ _ (k + 1) _ = _
      rw [varBefore_succ _ _ _ _ hk, ← fld_eq hk]; rfl
    by_cases hvar : fieldVariable (fld C k) = true
    · have h1 := hvar; rw [fld_eq hk] at h1
      have hpc : ParentCall C.m C.a (fld C k).node (fieldSlot v (fld C k))
          (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) := by
        rw [← varPre_eq]
        have := EncCall.fieldVar (D := D C.m C.a) (m := C.m) (child := FW C) (i := nodeIndex C.m C.a)
          (s := slotRef C.m C.a) (out := .empty) hb hk h1
        rw [← fld_eq hk] at this; exact this
      obtain ⟨cb, ok, hok, hwalk, -, hlv, -, -⟩ := child_walk href hpc
      have hd : cbk k = cb.size := congrArg ByteArray.size hok.2.2.2
      have hhole : (fld C k).sszOffset + 4 ≤ (P2 C v k).size := by
        have h2 := pass1_hole_entry href hb hk h1
        have h3 := P2_ge' C v k
        rw [fld_eq hk]; exact Nat.le_trans h2 h3
      have hwalk' : FW C (fld C k).node (fieldSlot v (fld C k))
          (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) =
          patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size ++ cb := hwalk
      have hlv' : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) (fld C k).node + 1 ≤
          levels C.m C.a := hlv
      refine ⟨?_, ?_, ?_⟩
      · have ha : a1 k = 4 := by simp only [a1, if_pos hvar]
        have hb1 : b1 k = cb.size := by simp only [b1, if_pos hvar, hd]
        rw [ha, hb1, Nat.add_comm 4 cb.size]
        unfold step1 step2; rw [if_pos hvar, if_pos hvar]
        have := child_var href (K := 100) (s := cb.size) hlv' (by decide)
        have hd' : cbLen C (fld C k).node (fieldSlot v (fld C k)) = cb.size := hd
        rw [hd']
        split <;> omega
      · have ha : a1 k = 4 := by simp only [a1, if_pos hvar]
        have h4 : (holeBytes 4).size = 4 := by unfold holeBytes; simp [ByteArray.size]
        rw [ha, hsucc1]; unfold fixedStep; rw [if_pos hvar, ByteArray.size_append, h4]
      · have hb1 : b1 k = cb.size := by simp only [b1, if_pos hvar, hd]
        rw [hb1, hsucc2]; unfold varStep; rw [if_pos hvar]
        simp only [Nat.zero_add, Nat.sub_zero]
        rw [hwalk', ByteArray.size_append, patch_size' (P2 C v k) _ _ hhole]
    · have hv0 : fieldVariable (fld C k) = false := by simpa using hvar
      have h0 := hv0; rw [fld_eq hk] at h0
      have hpc : ParentCall C.m C.a (fld C k).node (fieldSlot v (fld C k)) (P1 C v k) := by
        rw [fld_eq hk]; exact .fieldFixed hb hk h0
      obtain ⟨cb, ok, hok, hwalk, -, hlv, hfx, -⟩ := child_walk href hpc
      have hd : cbk k = cb.size := congrArg ByteArray.size hok.2.2.2
      have hcs : cnode.sszSize ≠ 0 := by
        intro hz; rw [hflag] at h0; simp [hz] at h0
      have hokT : ok = true := hfx (by rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of (by rw [fld_eq hk]; exact hcn)]; exact hcs)
      obtain ⟨hcsv, -⟩ := child_slot href hpc
      rw [fld_eq hk] at hcsv
      have hsz := fixed_size hN hne hcn hcs hcsv.2.1
      have hcbsz : cb.size = cnode.sszSize := by
        have h2 := congrArg ByteArray.size hok.2.2.2
        rw [fld_eq hk] at h2
        exact h2.symm.trans hsz
      have hpos : 1 ≤ cb.size := by rw [hcbsz]; omega
      have hwalk' : FW C (fld C k).node (fieldSlot v (fld C k)) (P1 C v k) = P1 C v k ++ cb := hwalk
      have hlv' : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) (fld C k).node + 1 ≤
          levels C.m C.a := hlv
      have ha : a1 k = cb.size := by simp only [a1, if_neg hvar, hd]
      have hb1 : b1 k = 0 := by simp only [b1, if_neg hvar]
      refine ⟨?_, ?_, ?_⟩
      · rw [ha, hb1, Nat.add_zero]
        unfold step1 step2; rw [if_neg hvar, if_neg hvar]
        have := child_fix href (K := 40) (s := cb.size) hlv' (by decide) hpos
        have hd' : cbLen C (fld C k).node (fieldSlot v (fld C k)) = cb.size := hd
        rw [hd']
        omega
      · rw [ha, hsucc1]; unfold fixedStep; rw [if_neg hvar, hwalk', ByteArray.size_append]
      · rw [hb1, hsucc2, Nat.add_zero]; unfold varStep; rw [if_neg hvar]
  have hsum := sum_le (s := 0) (n := (fsOf C).length) (f := fun k => step1 C v k + step2 C v k w)
    (g := fun k => 3 * U C * (a1 k + b1 k)) (fun k h1 h2 => (per k h1 h2).1)
  have t1 := sum_tele (s := 0) (n := (fsOf C).length) (F := fun k => (P1 C v k).size) (d := a1)
    (fun k h1 h2 => (per k h1 h2).2.1)
  have t2 := sum_tele (s := 0) (n := (fsOf C).length) (F := fun k => (P2 C v k).size) (d := b1)
    (fun k h1 h2 => (per k h1 h2).2.2)
  rw [sum_add, sum_mul, sum_add] at hsum
  have hP10 : (P1 C v 0).size = 0 := rfl
  simp only [Nat.zero_add, hP10, Nat.add_zero] at t1 t2
  rw [P2_zero, P2_fin href hb, ← len_fin href] at t2
  unfold stepsP1 stepsP2
  rw [Nat.sub_zero]
  have hL : ((List.range' 0 (fsOf C).length).map a1).sum + ((List.range' 0 (fsOf C).length).map b1).sum =
      encodedLength C.m C.a := by omega
  rw [hL] at hsum
  have e1 : ((List.range' 0 (fsOf C).length).map (fun j => step1 C v j)).sum =
      ((List.range' 0 (fsOf C).length).map (step1 C v)).sum := rfl
  omega

theorem steps40_le : steps40 C v ≤ 3 * U C * encodedLength C.m C.a + 10 := by
  have := fields_le href hb (writes C.m C.a)
  unfold steps40; omega

end

/-! ## The whole call -/

section
variable {C : Call} (href : entry C.m C.a)
include href

theorem copy_le {n : Nat} (hn : n ≤ encodedLength C.m C.a) (w : Bool) :
    copySteps w n ≤ 6 + 3 * U C * encodedLength C.m C.a := by
  have hU := U_ge href
  have : 7 * n ≤ 3 * U C * encodedLength C.m C.a := by nlinarith
  unfold copySteps; split <;> omega

theorem stepsPart_le {r b : Nat}
    (hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b) :
    stepsPart C r b ≤ 3 * U C * encodedLength C.m C.a + 29 := by
  obtain ⟨hbody, hW⟩ := part_walk href hp
  unfold stepsPart
  by_cases h9 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
  · rw [if_pos h9]
    have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (b + partOffset C.m r) := by
      rw [hbody]; unfold partBody; rw [if_pos h9]
    have := steps40_le href hb; omega
  rw [if_neg h9]
  by_cases h4 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindByteList
  · rw [if_pos h4]
    have hW' : Wfin C = .empty ++ bytesAt C.m (b + partOffset C.m r) (partCount C.m r) := by
      rw [hW]; unfold encPart; dsimp only; rw [if_neg h9, if_pos h4]
    have hL : partCount C.m r ≤ encodedLength C.m C.a := by
      rw [len_fin href, hW', ByteArray.size_append, bytesAt_size]; simp
    have := copy_le href hL (writes C.m C.a); omega
  rw [if_neg h4]
  by_cases h6 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindBitList
  · rw [if_pos h6]
    have hW' : Wfin C = markDelimiter (.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8))
        (partCount C.m r) := by
      rw [hW]; unfold encPart; dsimp only; rw [if_neg h9, if_neg h4, if_pos h6]
    have hL : (partCount C.m r + 7) / 8 ≤ encodedLength C.m C.a := by
      rw [len_fin href, hW']
      have := delim_size (.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8)) (partCount C.m r)
      rw [ByteArray.size_append, bytesAt_size] at this; simpa using this
    have h1 := copy_le href hL (writes C.m C.a)
    have h2 : delimSteps (writes C.m C.a) (partCount C.m r) ≤ 11 := by
      unfold delimSteps; split <;> split <;> omega
    omega
  rw [if_neg h6]
  have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
      .elems (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (partCount C.m r) (b + partOffset C.m r) := by
    rw [hbody]; unfold partBody; rw [if_neg h9, if_neg h4, if_neg h6]
  have := steps60_le href hb; omega

theorem stepsBody_le : stepsBody C ≤ 3 * U C * encodedLength C.m C.a + 34 := by
  unfold stepsBody
  by_cases hf : (slotRef C.m C.a).form ≠ formPlace
  · rw [if_pos hf]
    by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
    · rw [if_pos hk]
      have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (slotRef C.m C.a).p := by
        unfold encBody; rw [if_pos hf, if_pos hk]
      have := steps40_le href hb; omega
    · rw [if_neg hk]
      have := stepsPart_le href (Or.inl ⟨hf, hk, rfl, rfl⟩); omega
  rw [if_neg hf]
  have hf0 : (slotRef C.m C.a).form = formPlace := not_not.mp hf
  by_cases hs : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize = 0
  · rw [if_pos hs]
    have := stepsPart_le href (Or.inr ⟨hf0, hs, rfl, rfl⟩); omega
  rw [if_neg hs]
  by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
  · rw [if_pos hk]
    have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (slotRef C.m C.a).p := by
      unfold encBody; rw [if_neg hf, if_neg hs, if_pos hk]
    have := steps40_le href hb; omega
  rw [if_neg hk]
  by_cases hv : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindVector
  · rw [if_pos hv]
    have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
        .elems (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length
          (slotRef C.m C.a).p := by
      unfold encBody; rw [if_neg hf, if_neg hs, if_neg hk, if_pos hv]
    have := steps60_le href hb; omega
  rw [if_neg hv]
  obtain ⟨hW, -⟩ := leaf_facts href hf0 hs hk hv
  have hL : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ≤ encodedLength C.m C.a := by
    rw [len_fin href, hW, ByteArray.size_append, bytesAt_size]; simp
  have := copy_le href hL (writes C.m C.a); omega

theorem steps_ok : 37 + stepsBody C ≤ stepBound C.m C.a := by
  rw [bound_U href, Nat.mul_add, Nat.mul_one]
  have := stepsBody_le href
  have := U_ge href
  omega

end

end Ssz.RISCV64.ssz_encode_value
