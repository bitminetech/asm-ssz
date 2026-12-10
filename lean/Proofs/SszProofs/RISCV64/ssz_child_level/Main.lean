import SszProofs.RISCV64.ssz_child_level.Whole

/-! `ssz_child_level` on RISC-V: the general contract machine (`MachineL`), `equal` (the
guarantees of every run) and `public_trace`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.RISCV64.FrameMacros (slot enterWrites)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The instruction bound: at most 400 outside the scan loops and the call, 5 per size header the
variable mode steps over (at most `index`), 6 per field record the positions scan passes (at most
the field count of `level.a`), and the 320 of `ssz_value_level`. -/
def stepBound : Bytes → Args → Nat := fun m a =>
  400 + 5 * u64At m a.index + 6 * u64At m (u64At m (a.level + 16) + 8)

/-- The RISC-V contract machine of `ssz_child_level`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_child_level args bound readable writable

theorem u64At_eq_of {m₁ m₂ : Bytes} {x : Nat} (h : ∀ i, i < 8 → m₁ (ofN (x + i)) = m₂ (ofN (x + i))) :
    u64At m₁ x = u64At m₂ x := ssz_value_level.u64At_agree h

/-- The walk words of `level` at the call. -/
theorem walk_words {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) :
    u64At (mcOf e a P m) (a.level + 64) = (childLevel (D m a) m (L m a) (idx m a)).2.1 ∧
      u64At (mcOf e a P m) (a.level + 72) = (childLevel (D m a) m (L m a) (idx m a)).2.2 := by
  have F := facts g.ent g.adm
  have lF := F.lF
  have hw := child_walk g.ent
  have hr : ∀ x, u64At (mcOf e a P m) x = ((writes e.cpu.mem (Wmid a P e m)).read64 (ofN x)).toNat :=
    fun x => Ssz.RISCV64.ContractBridge.u64At_read64 _ _ (fun _ => rfl) x
  have hP := g.pub
  rw [hw]
  by_cases hm : (L m a).mode = modeVariable
  · rw [if_pos hm]
    have hmP : P.mode = modeVariable := by rw [← hP]; show (lvOf m a).mode = _; rw [lvOf_eq]; exact hm
    have hidx : P.idx = idx m a := by rw [← hP]; exact idxOf_eq m a
    have hsp0 : P.sp0 = sp0Of m a := by rw [← hP]; rfl
    have hlt := (slot_ref g.ent ng).2.2.2.2.1
    have hsp0' : sp0Of m a < 2 ^ 64 := by rw [(slot_ref g.ent ng).2.1]; exact hlt
    have ap : ∀ (j k : Nat), j ≤ 16 → k ≤ 16 → j ≠ k → j % 8 = 0 → k % 8 = 0 → ∀ i < 8,
        8 ≤ (ofN a.level + ofN (64 + j) + ofN i - (ofN a.level + ofN (64 + k))).toNat := by
      intro j k hj hk hjk hj8 hk8 i hi; bv_omega
    have aps : ∀ (k : Nat), k = 0 ∨ k = 8 → ∀ w ∈ slotW P, ∀ i < 8,
        8 ≤ (ofN a.level + ofN (64 + k) + ofN i - w.1).toNat := by
      intro k hk w hw i hi
      by_contra hc
      obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
      have hs : Machine.stack bound e (w.1 + ofN j) := by
        have big := F.sp
        have V := pubv g
        simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
        unfold Machine.stack bound
        rw [V.1] at hw
        generalize e.cpu.reg 2 = sp at big hw
        rcases hw with rfl | rfl | rfl <;> bv_omega
      rw [← he] at hs
      have hwb : Ssz.Contract.L0.walkBytes a.level (ofN a.level + ofN (64 + k) + ofN i) := by
        unfold Ssz.Contract.L0.walkBytes Within; rw [ofN_add, ofN_add, toNat_of (by omega)]; omega
      exact (g.adm.stackApart _ hs).2.2 (Or.inr hwb)
    have hW : Wmid a P e m = (enterWrites e.cpu ++ []) ++ (ofN a.level + 0x40, ofN P.idx) ::
        ((ofN a.level + 0x48, ofN P.sp0) :: slotW P) := by
      simp only [Wmid, walkW, if_pos hmP, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hW2 : Wmid a P e m = (enterWrites e.cpu ++ [(ofN a.level + 0x40, ofN P.idx)]) ++
        (ofN a.level + 0x48, ofN P.sp0) :: slotW P := by
      simp only [Wmid, walkW, if_pos hmP, List.append_assoc, List.cons_append, List.nil_append]
    constructor
    · rw [hr, hW, show ofN (a.level + 64) = ofN a.level + 0x40 from (ofN_add _ _).symm,
        Ssz.RISCV64.Mem.writes_read64_at, toNat_of (by rw [hidx]; exact u64_lt _ _), hidx]
      intro w hw i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ap 0 8 (by omega) (by omega) (by omega) rfl rfl i hi
      · exact aps 0 (Or.inl rfl) w hw i hi
    · rw [hr, hW2, show ofN (a.level + 72) = ofN a.level + 0x48 from (ofN_add _ _).symm,
        Ssz.RISCV64.Mem.writes_read64_at, toNat_of (by rw [hsp0]; exact hsp0'), hsp0]
      exact aps 8 (Or.inr rfl)
  · rw [if_neg hm]
    have hmP : P.mode ≠ modeVariable := by rw [← hP]; show (lvOf m a).mode ≠ _; rw [lvOf_eq]; exact hm
    have out : ∀ k, k = 64 ∨ k = 72 → u64At (mcOf e a P m) (a.level + k) = u64At m (a.level + k) := by
      intro k hk
      apply u64At_eq_of
      intro i hi
      unfold mcOf
      rw [Ssz.RISCV64.Mem.writes_read8_outside, g.adm.memory]
      intro w hw
      by_contra hc
      obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
      have hst := wmid_chg g w hw j hj
      rw [← he] at hst
      have hrd : readable m a (ofN (a.level + k + i)) := Or.inr (Or.inl (by
        unfold Within levelSize; rw [toNat_of (by omega)]; omega))
      rcases hst with h | h
      · exact (g.adm.stackApart _ h).2.1 hrd
      · -- no walk store outside variable mode
        simp only [Wmid, walkW, if_neg hmP, List.append_nil, List.mem_append] at hw
        rcases hw with hw | hw
        · simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
          obtain ⟨k', hk', rfl⟩ := hw
          have hs : Machine.stack bound e (slot (e.cpu.reg 2) k' + ofN j) := by
            have big := F.sp
            unfold Machine.stack bound slot
            generalize e.cpu.reg 2 = sp at big
            bv_omega
          rw [← he] at hs
          exact (g.adm.stackApart _ hs).2.1 hrd
        · have hs : Machine.stack bound e (w.1 + ofN j) := by
            have big := F.sp
            have V := pubv g
            simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
            unfold Machine.stack bound
            rw [V.1] at hw
            generalize e.cpu.reg 2 = sp at big hw
            rcases hw with rfl | rfl | rfl <;> bv_omega
          rw [← he] at hs
          exact (g.adm.stackApart _ hs).2.1 hrd
    exact ⟨out 64 (Or.inl rfl), out 72 (Or.inr rfl)⟩

theorem good_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Good e.base e m a (pubOf e m a) := ⟨rfl, ent, adm, rfl, safe_of ent adm⟩

/-- At a gap, the stores of ENTER touch only the stack region. -/
theorem gap_mem {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (F : Facts e m a) (hs : ¬Machine.stack bound e p) :
    (writes e.cpu.mem (enterWrites e.cpu)).read8 p = m p := by
  rw [Ssz.RISCV64.Mem.writes_read8_outside, adm.memory]
  intro w hw
  by_contra hc
  obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k', hk', rfl⟩ := hw
  have hst : Machine.stack bound e (slot (e.cpu.reg 2) k' + ofN j) := by
    have big := F.sp
    unfold Machine.stack bound slot
    generalize e.cpu.reg 2 = sp at big
    bv_omega
  rw [he] at hs
  exact hs hst

theorem hok_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (ng : ¬IsGap m a) :
    (pubOf e m a).mode ≠ modePositions ∨ (pubOf e m a).hit < (pubOf e m a).len := by
  by_cases hm : (lvOf m a).mode = modePositions
  · right
    have hm' : (L m a).mode = modePositions := by rw [lvOf_eq] at hm; exact hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -⟩ := pos_vals ent hm'
    exact Nat.lt_of_le_of_ne hle (fun h => ng ⟨hm, h⟩)
  · left; exact hm

/-- The hit and the field count are at most the count word of `level.a`. -/
theorem hit_le {m : Bytes} {a : Args} (ent : entry m a) :
    hitOf m a ≤ u64At m (u64At m (a.level + 16) + 8) := by
  by_cases hm : (lvOf m a).mode = modePositions
  · have hm' : (L m a).mode = modePositions := by rw [lvOf_eq] at hm; exact hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -⟩ := pos_vals ent hm'
    have : lenOf m a = u64At m (u64At m (a.level + 16) + 8) := by
      unfold lenOf; simp only [hm, ↓reduceIte]
      rw [lvOf_eq]; rfl
    omega
  · unfold hitOf; simp only [hm, ↓reduceIte]; omega

theorem len_le {m : Bytes} {a : Args} :
    lenOf m a ≤ u64At m (u64At m (a.level + 16) + 8) := by
  by_cases hm : (lvOf m a).mode = modePositions
  · unfold lenOf; simp only [hm, ↓reduceIte]
    rw [lvOf_eq]; exact le_refl _
  · unfold lenOf; simp only [hm, ↓reduceIte]; omega

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns `SSZ_OK` with `child` as
`childLevel` gives it and the walk fields of `level` as it moves them (or `SSZ_PATH_INTO_GAP`
with `child` and the walk fields untouched at a position that holds no field), writes only
`child` and the walk fields, reads only readable or writable bytes, changes nothing else outside
its stack region, calls only `ssz_value_level`, stays in 128 stack bytes and `stepBound`
instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  have g := good_of ent adm'
  have F := facts ent adm'
  have apL : ∀ p, Within a.level levelSize p → ¬Within a.child levelSize p := by
    have ap := ent.2.2.2.2.2.2.2.2.2.2.1
    intro p h1 h2; unfold Apart at ap; unfold Within levelSize at h1 h2; simp only [levelSize] at ap; omega
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  have hlen' := hit_le ent
  by_cases hgap : IsGap m a
  · -- The gap exit.
    obtain ⟨A, n, hn, H⟩ := wholeGap e.base a (pubOf e m a) hgap.1 hgap.2
    obtain ⟨hq, t, ⟨evs, hrun, hacc, hlen, hcalls⟩, E⟩ := H e m g
    have hcg : childGap (D m a) (L m a) (idx m a) = true := (childGap_iff ent).mpr hgap
    have hr : childLevel (D m a) m (L m a) (idx m a) = (emptyLevel, (L m a).walkI, (L m a).walkV) :=
      Ssz.Proofs.Reference.ChildSlot.childLevel_gap _ _ _ _ hcg
    have hmem : ∀ p, ¬Machine.stack bound e p → t.mem.read8 p = m p := by
      intro p hs; rw [E.mem]; exact gap_mem adm' F hs
    have hnS : ∀ p, (readable m a p ∨ writable m a p) → ¬Machine.stack bound e p := by
      intro p hp hs
      rcases hp with h | h
      · exact (adm'.stackApart _ hs).2.1 h
      · exact (adm'.stackApart _ hs).2.2 h
    refine ⟨?_, ?_⟩
    · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
      exact ⟨fn, _, ex⟩
    · intro fn r ex
      obtain ⟨hf, hr'⟩ := Machine.exec_unique ex hrun
      subst hr'
      have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := by
        intro x hx; exact hq x (by rw [← hacc]; exact hx)
      have st0 : (t.reg 10).toNat = 27 := by rw [E.a0]; rfl
      have wd : ∀ k, k = 64 ∨ k = 72 → u64At (fun p => t.mem.read8 p) (a.level + k) = u64At m (a.level + k) := by
        intro k hk
        apply u64At_eq_of
        intro i hi
        exact hmem _ (hnS _ (Or.inl (Or.inr (Or.inl (by
          unfold Within levelSize; rw [toNat_of (by omega)]; omega)))))
      refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
        refine ⟨fun _ => ⟨st0, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h => absurd (hcg.symm.trans h) (by decide)⟩
        · intro p hp
          exact hmem p (hnS p (Or.inr (Or.inl hp)))
        · rw [hr]; exact u64_lt _ _
        · rw [hr, wd 64 (Or.inl rfl)]; rfl
        · rw [hr]; exact u64_lt _ _
        · rw [hr, wd 72 (Or.inr rfl)]; rfl
      · intro p hw hs
        show t.mem.read8 p = m p
        exact hmem p hs
      · intro _ p hp
        show t.mem.read8 p = m p
        exact hmem p (hnS p (Or.inl (Or.inr (Or.inl hp))))
      · intro c hc
        have hc' : c ∈ Machine.calls e.base evs := hc
        rw [hcalls] at hc'
        simp at hc'
      · exact Machine.stackUse_le _ _ _
      · show evs.length ≤ 400 + 5 * u64At m a.index + 6 * u64At m (u64At m (a.level + 16) + 8)
        have := len_le (m := m) (a := a)
        have hh : (pubOf e m a).len = lenOf m a := rfl
        have hh2 : (pubOf e m a).hit = (pubOf e m a).len := hgap.2
        rw [hlen]
        omega
      · show fn.cpu.pc = _ ∧ _
        rw [hf]
        exact ⟨E.pc, E.sp, E.saved⟩
  obtain ⟨A, n, hn, H⟩ := whole e.base a (pubOf e m a) (hok_of ent hgap)
  obtain ⟨hq, t, ⟨evs, hrun, hacc, hlen, hcalls⟩, E⟩ := H e m g
  obtain ⟨w64, w72⟩ := walk_words g hgap
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
    exact ⟨fn, _, ex⟩
  · intro fn r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := by
      intro x hx; exact hq x (by rw [← hacc]; exact hx)
    have hCh : ∀ p, ¬Within a.child levelSize p → t.mem.read8 p = mcOf e a (pubOf e m a) m p := E.rest
    have word : ∀ k, k = 64 ∨ k = 72 → u64At (fun p => t.mem.read8 p) (a.level + k) =
        u64At (mcOf e a (pubOf e m a) m) (a.level + k) := by
      intro k hk
      apply u64At_eq_of
      intro i hi
      exact hCh _ (apL _ (by unfold Within levelSize; rw [toNat_of (by omega)]; omega))
    have st0 : (t.reg 10).toNat = 0 := by rw [E.a0]; rfl
    have hcf : childGap (D m a) (L m a) (idx m a) = false := by
      cases h : childGap (D m a) (L m a) (idx m a)
      · rfl
      · exact absurd ((childGap_iff ent).mp h) hgap
    refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
      refine ⟨fun h => absurd (h.symm.trans hcf) (by decide), fun _ => ⟨st0, E.child, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · rw [← w64]; exact u64_lt _ _
      · rw [word 64 (Or.inl rfl), w64]
      · rw [← w72]; exact u64_lt _ _
      · rw [word 72 (Or.inr rfl), w72]
    · intro p hw hs
      show t.mem.read8 p = m p
      rw [hCh p (fun h => hw (Or.inl h)), mc_out g]
      rintro (h | h)
      · exact hs h
      · exact hw (Or.inr h)
    · intro h; exact absurd st0 h
    · intro c hc
      have hc' : c ∈ Machine.calls e.base evs := hc
      rw [hcalls] at hc'
      simp only [List.mem_singleton] at hc'
      subst hc'; exact List.mem_singleton.mpr rfl
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ 400 + 5 * u64At m a.index + 6 * u64At m (u64At m (a.level + 16) + 8)
      have hi : (pubOf e m a).idx = u64At m a.index := idxOf_eq m a
      have hh : (pubOf e m a).hit = hitOf m a := rfl
      rw [hlen]
      unfold preSteps midSteps at hn
      rw [hi, hh] at hn
      omega
    · show fn.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨E.pc, E.sp, E.saved⟩

theorem walk_congr {m₁ m₂ : Bytes} : ∀ k v, (∀ x ∈ walkList m₁ k v, u64At m₁ x = u64At m₂ x) →
    walkList m₁ k v = walkList m₂ k v ∧ walkEnd m₁ k v = walkEnd m₂ k v
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, v, h => by
    have hv := h v (by simp [walkList])
    obtain ⟨h1, h2⟩ := walk_congr k (v + u64At m₁ v) (fun x hx => h x (by simp [walkList, hx]))
    rw [hv] at h1 h2
    exact ⟨by simp only [walkList]; rw [hv, h1], by simp only [walkEnd]; rw [hv, h2]⟩

/-- Memories that agree on the readable bytes, with the same `sp`, have the same public values. -/
theorem pub_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent : entry m₁ a) (adm : Adm e₁ m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    pubOf e₁ m₁ a = pubOf e₂ m₂ a := by
  have U : ∀ x, ReadOk m₁ a x → u64At m₁ x = u64At m₂ x :=
    fun x h => u64At_eq_of fun i hi => agree _ (h.rd i hi)
  have g₁ := good_of ent adm
  have S := g₁.safe
  have rl : ∀ k, k ≤ 88 → k % 8 = 0 → u64At m₁ (a.level + k) = u64At m₂ (a.level + k) :=
    fun k hk hk8 => U _ (rd_level ent hk hk8)
  have hlv : lvOf m₁ a = lvOf m₂ a := by
    rw [lvOf_eq, lvOf_eq]
    have l0 : u64At m₁ a.level = u64At m₂ a.level := by simpa using rl 0 (by omega) rfl
    simp only [levelAt, l0, rl 8 (by omega) rfl, rl 16 (by omega) rfl, rl 24 (by omega) rfl, rl 32 (by omega) rfl,
      rl 40 (by omega) rfl, rl 48 (by omega) rfl, rl 56 (by omega) rfl, rl 64 (by omega) rfl, rl 72 (by omega) rfl]
  have hix : idxOf m₁ a = idxOf m₂ a := by rw [idxOf_eq, idxOf_eq]; exact U _ (rd_index ent)
  have hi0 : i0Of m₁ a = i0Of m₂ a := by unfold i0Of; rw [hlv, hix]
  have hv0 : v0Of m₁ a = v0Of m₂ a := by unfold v0Of; rw [hlv, hix]
  have hF : IsF m₁ a ↔ IsF m₂ a := by unfold IsF; rw [hlv]
  -- The walk.
  have hwalk : (lvOf m₁ a).mode = modeVariable → vsOf m₁ a = vsOf m₂ a ∧ endOf m₁ a = endOf m₂ a := by
    intro hm
    have hvs : vsOf m₁ a = walkList m₁ (idxOf m₁ a - i0Of m₁ a) (v0Of m₁ a) := by unfold vsOf; rw [if_pos hm]
    obtain ⟨w1, w2⟩ := walk_congr (m₂ := m₂) _ _ fun x hx => U x (S.walk hm x (by
      show x ∈ vsOf m₁ a; rw [hvs]; exact hx))
    constructor
    · unfold vsOf; rw [if_pos hm, ← hlv, if_pos hm, w1, hix, hi0, hv0]
    · unfold endOf; rw [w2, hix, hi0, hv0]
  have hvsE : vsOf m₁ a = vsOf m₂ a := by
    by_cases hm : (lvOf m₁ a).mode = modeVariable
    · exact (hwalk hm).1
    · unfold vsOf; rw [if_neg hm, ← hlv, if_neg hm]
  -- Fields mode.
  have hel : elemOf m₁ a = elemOf m₂ a := by
    unfold elemOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h), ← hlv]; exact U _ (S.elem h.1 h.2)
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h'))]
  have hfl : fldsOf m₁ a = fldsOf m₂ a := by
    unfold fldsOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h)]; exact U _ (S.ctx8 h.1 h.2)
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h'))]
  have hlen : lenOf m₁ a = lenOf m₂ a := by
    unfold lenOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
      rw [← hlv]
      exact U _ (S.len h)
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
  have hB : fldsOf m₁ a + 32 * elemOf m₁ a = fldsOf m₂ a + 32 * elemOf m₂ a := by rw [hfl, hel]
  have hhit : hitOf m₁ a = hitOf m₂ a ∧ psOf m₁ a = psOf m₂ a := by
    unfold hitOf psOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
      rw [← hB, ← hlen, ← hix]
      have hps1 : psOf m₁ a = posAddrs m₁ (fldsOf m₁ a + 32 * elemOf m₁ a) (lenOf m₁ a) (idxOf m₁ a) 0 := by
        unfold psOf; simp only [h, ↓reduceIte]
      exact posScan_congr m₁ m₂ _ _ _ _ 0 rfl fun r hr => U _ (S.scan h r (by
        show r ∈ psOf m₁ a; rw [hps1]; exact hr))
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte, and_self]
  have hridx : ridxOf m₁ a = ridxOf m₂ a := by
    unfold ridxOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]; exact hhit.1
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]; exact hix
  have hG : IsGap m₁ a ↔ IsGap m₂ a := by unfold IsGap; rw [hlv, hhit.1, hlen]
  have hH : HasRec m₁ a ↔ HasRec m₂ a := by unfold HasRec; rw [hF, hG]
  have hno : nodesOf m₁ a = nodesOf m₂ a := by
    unfold nodesOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h)]; exact U _ (S.ctx0 h.1.1 h.1.2 h.2)
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hfr : frOf m₁ a = frOf m₂ a := by unfold frOf; rw [hfl, hel, hridx]
  have hfr1 : frOf m₁ a = (pubOf e₁ m₁ a).flds + 32 * ((pubOf e₁ m₁ a).elem + (pubOf e₁ m₁ a).ridx) := by
    unfold frOf; rfl
  have hmo : moOf m₁ a = moOf m₂ a := by
    unfold moOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h), ← hfr, hfr1]; exact U _ (S.fld8 h.1.1 h.1.2 h.2)
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hfn : fnodeOf m₁ a = fnodeOf m₂ a := by
    unfold fnodeOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h), ← hfr, hfr1]; exact U _ (S.fld0 h.1.1 h.1.2 h.2)
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hnd : nodeOf m₁ a = nodeOf m₂ a := by
    unfold nodeOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h), hno, hfn]
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h')), hlv]
  have hs0 : sp0Of m₁ a = sp0Of m₂ a := by
    unfold sp0Of
    by_cases h1 : (lvOf m₁ a).mode = modeFixed
    · rw [if_pos h1, ← hlv, if_pos h1, hix]
    · by_cases h2 : (lvOf m₁ a).mode = modeVariable
      · rw [if_neg h1, if_pos h2, ← hlv, if_neg h1, if_pos h2]; exact (hwalk h2).2
      · rw [if_neg h1, if_neg h2, ← hlv, if_neg h1, if_neg h2, hmo]
  have hsb : sbOf m₁ a = sbOf m₂ a := by
    unfold sbOf
    by_cases h1 : (lvOf m₁ a).mode = modeFixed
    · rw [if_pos h1, ← hlv, if_pos h1, hix]
    · by_cases h2 : (lvOf m₁ a).mode = modeVariable
      · rw [if_neg h1, if_pos h2, ← hlv, if_neg h1, if_pos h2]; exact (hwalk h2).2
      · rw [if_neg h1, if_neg h2, ← hlv, if_neg h1, if_neg h2]
  have hsf : sformOf m₁ a = sformOf m₂ a := by unfold sformOf; rw [hlv]
  unfold pubOf
  by_cases hg : IsGap m₁ a
  · rw [if_pos hg, if_pos (hG.mp hg)]
    rw [hsp, hix, hlv, hi0, hv0, hvsE, hlen, hhit.1, hhit.2, hridx, hel, hfl, hno, hmo, hfn, hnd, hs0, hsb, hsf]
  · have hvp : vpOf m₁ a.ctx (nodeOf m₁ a) (sp0Of m₁ a % 2 ^ 64) (sformOf m₁ a) =
        vpOf m₂ a.ctx (nodeOf m₁ a) (sp0Of m₁ a % 2 ^ 64) (sformOf m₁ a) :=
      vpOf_congr (vp_shared g₁ hg) fun x hx => u64At_eq_of fun i hi => agree _ (Or.inl (hx i hi))
    rw [if_neg hg, if_neg (fun h' => hg (hG.mpr h')), hvp]
    rw [hsp, hix, hlv, hi0, hv0, hvsE, hlen, hhit.1, hhit.2, hridx, hel, hfl, hno, hmo, hfn, hnd, hs0, hsb, hsf]

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have adm₁' : Adm e₁ m₁ a := adm₁
  have adm₂' : Adm e₂ m₂ a := adm₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hP : pubOf e₁ m₁ a = pubOf e₂ m₂ a := pub_agree ent₁ adm₁' (fun p hp => agree p hp (fun h => h)) hsp
  have g₂ : Good e₁.base e₂ m₂ a (pubOf e₁ m₁ a) := by
    rw [hP, hb]; exact good_of ent₂ adm₂'
  by_cases hg : IsGap m₁ a
  · obtain ⟨A, n, -, H⟩ := wholeGap e₁.base a (pubOf e₁ m₁ a) hg.1 hg.2
    obtain ⟨-, t₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := H e₁ m₁ (good_of ent₁ adm₁')
    obtain ⟨-, t₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := H e₂ m₂ g₂
    rw [hb] at run₂
    obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
    obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
    have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
      show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
      rw [acc₁, acc₂]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
      exact Footprint.dataBytes_congr hacc hsp hb
    · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
      exact Footprint.dataBytes_congr hacc hsp hb
    · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
      rw [← hb, calls₁, calls₂]
    · show evs₁.length = evs₂.length
      rw [len₁, len₂]
  · obtain ⟨A, n, -, H⟩ := whole e₁.base a (pubOf e₁ m₁ a) (hok_of ent₁ hg)
    obtain ⟨-, t₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := H e₁ m₁ (good_of ent₁ adm₁')
    obtain ⟨-, t₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := H e₂ m₂ g₂
    rw [hb] at run₂
    obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
    obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
    have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
      show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
      rw [acc₁, acc₂]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
      exact Footprint.dataBytes_congr hacc hsp hb
    · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
      exact Footprint.dataBytes_congr hacc hsp hb
    · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
      rw [← hb, calls₁, calls₂]
    · show evs₁.length = evs₂.length
      rw [len₁, len₂]

/-- `equal` against the old machine (`Machine.Admissible`, return address outside the
image), from the general one. -/
theorem equal_machine0 :
    spec.Equal .riscv64 stepBound (MachineL.machine0 Image.ssz_child_level args bound readable writable) :=
  MachineL.equal_restrict equal

theorem public_trace_machine0 :
    spec.PublicTrace (MachineL.machine0 Image.ssz_child_level args bound readable writable) :=
  MachineL.publicTrace_restrict public_trace

end Ssz.RISCV64.ssz_child_level
