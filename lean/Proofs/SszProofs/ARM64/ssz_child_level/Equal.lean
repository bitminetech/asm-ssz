import SszProofs.ARM64.ssz_child_level.FootOf
import SszProofs.ARM64.Projection
import SszProofs.Reference.ValueLevelWalk

/-!
`ssz_child_level` on ARM64 against its contract `Ssz.Contract.ChildLevel.spec`
under the ARM64 `Machine` (`machine`), with the instruction bound
`110 + 6 × index`: `Ssz.ARM64.ssz_child_level.equal`.

The callee's result comes from its run lemma (`vrun` through `from_bl`) and its
contract entry at the BL (`Frame.calleeFrame`); the walk fields of `level` from
the memory at the BL.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits HoldsU64 HoldsLevel modeVariable)
open Ssz.Reference (walkFrom valueLevel childLevel childGap)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound: 120, 6 per walked value (variable mode) and 8 per field record
of the container node (POSITIONS mode). -/
def stepBound (m : Crypto.Baseline.Memory) (a : Args) : Nat :=
  120 + 6 * idx m a + 8 * u64At m ((D m a).nodeAddr a.node + 8)

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem memBl_memW (adm : Adm e m a) {p : BitVec 64} (hs : ¬stack e p) :
    (memBl e.state).read8 p = (memW e.state).read8 p := by
  unfold memBl
  rw [read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 16 (by omega) (by simpa using h))),
    read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 8 (by omega) (by simpa using h))),
    read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 0 (by omega) (by simpa using h)))]

/-- The callee writes only the child. -/
theorem callee_keeps {u f : State} (at_ : AtCall e u)
    (out : Ssz.ARM64.ssz_value_level.VOut e.base e.sha (callState u blOff) f
      (Ssz.ARM64.ssz_value_level.GV (callState u blOff)))
    {p : BitVec 64} (hp : ¬Within (cH e.state) 80 p) : f.mem.read8 p = (memBl e.state).read8 p := by
  rw [out.ctx.same p (fun h => hp (by
    unfold Ssz.ARM64.ssz_value_level.WL Ssz.ARM64.ssz_value_level.Lv at h
    rwa [callState_reg _ _ _ (by decide), at_.x3] at h)), cs_mem, at_.mem]

/-- A level byte after the call. -/
theorem level_after {u f : State} (he : entry m a) (adm : Adm e m a) (at_ : AtCall e u)
    (out : Ssz.ARM64.ssz_value_level.VOut e.base e.sha (callState u blOff) f
      (Ssz.ARM64.ssz_value_level.GV (callState u blOff)))
    {p : BitVec 64} (hp : Ssz.Layout.Within a.level 96 p) : f.mem.read8 p = (memW e.state).read8 p := by
  have hr : readable m a p := Or.inr (Or.inl hp)
  rw [callee_keeps at_ out (fun h => apart_within_child he (child_within he adm h) hp), memBl_memW adm (notStack adm (Or.inl hr))]
where
  apart_within_child (he : entry m a) {q : BitVec 64} (h1 : Ssz.Layout.Within a.child 96 q)
      (h2 : Ssz.Layout.Within a.level 96 q) : False :=
    Ssz.ARM64.ssz_value_level.apart_within he.2.2.2.2.2.2.2.2.2.2.1 h2 h1

/-- The walk field at `level + c` after the call. -/
theorem walk_after {u f : State} (he : entry m a) (adm : Adm e m a) (at_ : AtCall e u)
    (out : Ssz.ARM64.ssz_value_level.VOut e.base e.sha (callState u blOff) f
      (Ssz.ARM64.ssz_value_level.GV (callState u blOff))) (c : Nat) (hc : c + 8 ≤ 96) :
    u64At (fun p => f.mem.read8 p) (a.level + c) = ((memW e.state).read64 (cL e.state + BitVec.ofNat 64 c)).toNat := by
  have hf := lvl_fit he
  rw [u64At_read64 _ f.mem (fun _ => rfl), BitVec.ofNat_add, ← cL_eq adm]
  congr 1
  apply read64_congr
  intro i hi
  apply level_after he adm at_ out
  rw [cL_eq adm, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

theorem calleeName_vl (adm : Adm e m a) : calleeName e (e.base + BitVec.ofNat 64 128) = "ssz_value_level" := by
  unfold calleeName
  rw [if_neg (hsha_of adm)]
  simp [functions]

/-- The walk fields after the call. -/
theorem walk_result {u f : State} (he : entry m a) (adm : Adm e m a) (at_ : AtCall e u)
    (out : Ssz.ARM64.ssz_value_level.VOut e.base e.sha (callState u blOff) f
      (Ssz.ARM64.ssz_value_level.GV (callState u blOff))) :
    HoldsU64 (fun p => f.mem.read8 p) (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1 ∧
      HoldsU64 (fun p => f.mem.read8 p) (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2 := by
  unfold HoldsU64
  rw [walk_after he adm at_ out 64 (by omega), walk_after he adm at_ out 72 (by omega)]
  by_cases hm : (L m a).mode = modeVariable
  · have h2 := (var_iff he adm).mpr hm
    have h1 : ¬cM e.state = 1#64 := by rw [h2]; decide
    have hk := he.2.2.2.2.2.2.2.1
    have hw := ((MerkleWalkBounds.ChildLevel.child_nowrap m a he).2.2 hm (idx m a) hk).1
    have mw : memW e.state = ((m0 e.state).write64 (cL e.state + 64#64) (cI e.state)).write64 (cL e.state + 72#64)
        (varV (m0 e.state) (cL e.state) (cI e.state)) := by
      unfold memW; rw [if_neg h1, if_pos h2]
    have r64 : (memW e.state).read64 (cL e.state + BitVec.ofNat 64 64) = cI e.state := by
      rw [mw, read64_write64_sep _ _ _ _ (sep8_offsets (cL e.state) 72 64 (by omega) (by norm_num) (by norm_num))]
      exact read64_write64_same _ _ _
    have r72 : (memW e.state).read64 (cL e.state + BitVec.ofNat 64 72) = varV (m0 e.state) (cL e.state) (cI e.state) := by
      rw [mw]; exact read64_write64_same _ _ _
    rw [r64, r72, varV_eq he adm hm, cI_eq he adm, Ref.var_snd he hm,
      toNat_ofNat_lt (show idx m a < 2 ^ 64 from lt64 _), toNat_ofNat_lt hw]
    exact ⟨⟨lt64 _, rfl⟩, ⟨hw, rfl⟩⟩
  · have mw : memW e.state = m0 e.state := by
      unfold memW; split_ifs with h1 h2
      · rfl
      · exact absurd ((var_iff he adm).mp h2) hm
      · rfl
    rw [mw, rdL he adm 64 (by omega), rdL he adm 72 (by omega), Ref.nonvar_snd hm, toNat_ofNat_lt (lt64 _),
      toNat_ofNat_lt (lt64 _)]
    exact ⟨⟨lt64 _, rfl⟩, ⟨lt64 _, rfl⟩⟩

theorem modeTr_len (base : BitVec 64) (s : State) :
    (modeTr base s).length ≤ 23 + (if cM s = 2#64 then 6 * nOf (m0 s) (cL s) (cI s) else 0) +
      (if cM s = 4#64 then 8 * ((m0 s).read64 (cN (m0 s) (cL s) + 8#64)).toNat else 0) := by
  have hs := scanTr_length base (S0 s) (m0 s) (cI s) ((m0 s).read64 (cN (m0 s) (cL s) + 8#64)).toNat
    (r0Of (m0 s) (cL s) (cC s))
  unfold modeTr
  split_ifs with h1 h2 h4 <;>
    simp only [fieldsTrace, varTr, contTr, varEnd, posTr, posPre, contHead, contTail, List.length_append,
      List.length_cons, List.length_nil, loopTr_length] <;> (try split) <;> simp <;> omega

theorem walk_gap {f : State} (he : entry m a) (adm : Adm e m a) (hf : f.mem = m0 e.state) (c : Nat)
    (hc : c + 8 ≤ 96) : u64At (fun p => f.mem.read8 p) (a.level + c) = u64At m (a.level + c) := by
  have hfit := lvl_fit he
  rw [u64At_read64 _ f.mem (fun _ => rfl), BitVec.ofNat_add, ← cL_eq adm, hf, rdL he adm c hc,
    toNat_ofNat_lt (lt64 _)]

theorem steps_le {u : State} (he : entry m a) (adm : Adm e m a) :
    (trC e.base e.state u).length ≤ stepBound m a := by
  have h1 := modeTr_len e.base e.state
  have h2 := Ssz.ARM64.ssz_value_level.trOf_len e.base (callState u blOff)
  have hn : (if cM e.state = 2#64 then 6 * nOf (m0 e.state) (cL e.state) (cI e.state) else 0) ≤ 6 * idx m a := by
    split_ifs with h
    · obtain ⟨i0, _, hn, _⟩ := var_start he adm ((var_iff he adm).mp h)
      rw [hn]; omega
    · omega
  have hp : (if cM e.state = 4#64 then 8 * ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64)).toNat else 0) ≤
      8 * u64At m ((D m a).nodeAddr a.node + 8) := by
    split_ifs with h
    · rw [(pos_vals he adm ((pos_iff he adm).mp h)).len]
    · omega
  unfold trC preTr stepBound
  simp only [List.length_append, List.length_cons, enterTrace, proTrace, argTrace, leaveTrace, List.length_nil]
  omega

theorem steps_gap (he : entry m a) (adm : Adm e m a) (h4 : cM e.state = 4#64) :
    (gapTr e.base e.state ++ leaveTrace e.base 940 (S0 e.state) 128).length ≤ stepBound m a := by
  have h1 := modeTr_len e.base e.state
  have hp : (if cM e.state = 4#64 then 8 * ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64)).toNat else 0) ≤
      8 * u64At m ((D m a).nodeAddr a.node + 8) := by
    rw [if_pos h4, (pos_vals he adm ((pos_iff he adm).mp h4)).len]
  have hn : (if cM e.state = 2#64 then 6 * nOf (m0 e.state) (cL e.state) (cI e.state) else 0) = 0 := by
    rw [if_neg (by rw [h4]; decide)]
  unfold gapTr stepBound
  simp only [List.length_append, List.length_cons, enterTrace, proTrace, leaveTrace, List.length_nil]
  omega

end

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm'
  have adm := adm_of adm'
  by_cases hg : childGap (D m a) (L m a) (idx m a) = true
  · -- POSITIONS mode, no field at the position
    have hm := childGap_mode hg
    have h4 : cM e.state = 4#64 := (pos_iff he adm).mpr hm
    have hnone : posIdx e.state = none := (pos_vals he adm hm).gap.mpr hg
    obtain ⟨fin, walk, fm, fsp, fpc, fregs, f18, f0⟩ := run_gap he adm h4 hnone
    refine ⟨⟨fin, _, gapTr e.base e.state ++ leaveTrace e.base 940 (S0 e.state) 128, walk.1, rfl⟩, ?_⟩
    intro f' run hexec
    obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
    have AC := gap_good (base := e.base) (tgt := e.base + BitVec.ofNat 64 128) (mfoot he adm)
    have x0 : (f'.readReg64 (x 0)).toNat = 27 := by rw [f0]; rfl
    have keep : ∀ p, ¬stack e p → f'.mem.read8 p = m p := fun p hs => by rw [fm]; exact m0_byte adm hs
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · erw [project_status, project_after]
      refine ⟨fun _ => ⟨x0, ?_, ?_, ?_⟩, fun h => by rw [hg] at h; cases h⟩
      · intro p hp
        exact keep p (writable_notStack adm (Or.inl hp))
      · rw [ChildSlot.childLevel_gap _ m _ _ hg]
        unfold HoldsU64
        exact ⟨lt64 (a.level + 64), walk_gap he adm fm 64 (by omega)⟩
      · rw [ChildSlot.childLevel_gap _ m _ _ hg]
        unfold HoldsU64
        exact ⟨lt64 (a.level + 72), walk_gap he adm fm 72 (by omega)⟩
    · intro p hp
      erw [project_writes] at hp
      obtain ⟨ev, hev, -, acc, hacc, hw, hpa, hs, -⟩ := data_of hp
      rcases ((AC ev hev).acc acc hacc).1 hw p (Ssz.ARM64.ssz_value_level.mem_addr_within hpa) with h | h
      · exact absurd h hs
      · exact h
    · intro p hp
      erw [project_reads] at hp
      obtain ⟨ev, hev, -, acc, hacc, hw, hpa, hs, -⟩ := data_of hp
      rcases ((AC ev hev).acc acc hacc).2 hw p (Ssz.ARM64.ssz_value_level.mem_addr_within hpa) with h | h
      · exact absurd h hs
      · exact h
    · intro p h1 h2
      erw [project_after]
      exact keep p h2
    · intro _ p hp
      erw [project_after]
      exact keep p (notStack adm (Or.inl (Or.inr (Or.inl hp))))
    · intro c hc
      erw [project_calls] at hc
      simp only [calls, List.mem_filterMap, List.mem_filter] at hc
      obtain ⟨ev, ⟨hev, _⟩, hname⟩ := hc
      rcases (AC ev hev).target with h | h
      · rw [h] at hname; cases hname
      · rw [h] at hname
        simp only [Option.map_some, Option.some.injEq] at hname
        rw [← hname, calleeName_vl adm]
        simp [spec]
    · erw [project_stack]
      apply foldl_max_le _ _ _ (Nat.zero_le _)
      intro v hv
      simp only [List.mem_map, List.mem_filter] at hv
      obtain ⟨ev, ⟨hev, _⟩, rfl⟩ := hv
      exact (AC ev hev).low
    · erw [project_steps]; exact steps_gap he adm h4
    · refine ⟨fpc, fsp, fun k h1 h2 => fregs k h1 (by omega), f18⟩
  · have hg' : childGap (D m a) (L m a) (idx m a) = false := by simpa using hg
    obtain ⟨u, f, fin, at_, walk, out, fm, fsp, fpc, fregs, f18, f0⟩ := run_of he adm hg' (found_of he adm hg')
    refine ⟨⟨fin, _, trC e.base e.state u, walk.1, rfl⟩, ?_⟩
    intro f' run hexec
    obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
    obtain ⟨he', hval, hread⟩ := callee_frame he adm hg'
    have adm2 := callee_adm he adm hg' at_
    have good := Ssz.ARM64.ssz_value_level.trOf_good (base := e.base) (Ssz.ARM64.ssz_value_level.okR_of he' adm2)
    have slotStack : ∀ p, Ssz.Layout.Within (slotOf e.state) 32 p → stack e p := by
      intro p hp
      have hS := S0_toNat adm
      have r := room adm
      unfold stack Ssz.Layout.Within slotOf at *
      rw [adm.stackBytes]; omega
    have AC := trC_good (mfoot he adm)
      (by simp only [callState, setPC_sp]; rw [sp_writeReg64_gpr, at_.ctx.sp])
      (fun p hp => by
        rcases hread p hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (slotStack p h))
      (fun p hp => by
        unfold Ssz.ARM64.ssz_value_level.Lv at hp
        rw [callState_reg _ _ _ (by decide), at_.x3] at hp
        exact Or.inr (Or.inl (child_within he adm hp))) good
    have x0 : (f'.readReg64 (x 0)).toNat = 0 := by rw [f0]; rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- result
      erw [project_status, project_after, fm]
      refine ⟨fun h => (by rw [hg'] at h; cases h), fun _ => ⟨x0, ?_, (walk_result he adm at_ out).1, (walk_result he adm at_ out).2⟩⟩
      · have h := Ssz.ARM64.ssz_value_level.holds_of he' adm2 (Ssz.ARM64.ssz_value_level.level_fits he') out.lv
        have hk := ValueLevelWalk.kind_ne_zero (mcOf e.state) _ he'.1.1
        have hw : Ssz.ARM64.ssz_value_level.W (mcOf e.state) (bArgs m a e.state) = (childLevel (D m a) m (L m a) (idx m a)).1 := by
          unfold Ssz.ARM64.ssz_value_level.W
          exact (ValueLevelWalk.valueLevelWalk_eq _ hk (ValueLevelWalk.spineOk (mcOf e.state) _ he'.1.1) _ _ _).trans hval
        rw [hw] at h
        exact h
    · intro p hp
      erw [project_writes] at hp
      obtain ⟨ev, hev, -, acc, hacc, hw, hpa, hs, -⟩ := data_of hp
      rcases ((AC ev hev).acc acc hacc).1 hw p (Ssz.ARM64.ssz_value_level.mem_addr_within hpa) with h | h
      · exact absurd h hs
      · exact h
    · intro p hp
      erw [project_reads] at hp
      obtain ⟨ev, hev, -, acc, hacc, hw, hpa, hs, -⟩ := data_of hp
      rcases ((AC ev hev).acc acc hacc).2 hw p (Ssz.ARM64.ssz_value_level.mem_addr_within hpa) with h | h
      · exact absurd h hs
      · exact h
    · intro p h1 h2
      erw [project_after, fm]
      beta_reduce
      rw [callee_keeps at_ out (fun h => h1 (Or.inl (child_within he adm h)))]
      exact memBl_byte he adm h2 (fun h => h1 (Or.inr h))
    · intro hs
      erw [project_status, x0] at hs
      exact absurd rfl hs
    · intro c hc
      erw [project_calls] at hc
      simp only [calls, List.mem_filterMap, List.mem_filter] at hc
      obtain ⟨ev, ⟨hev, _⟩, hname⟩ := hc
      rcases (AC ev hev).target with h | h
      · rw [h] at hname; cases hname
      · rw [h] at hname
        simp only [Option.map_some, Option.some.injEq] at hname
        rw [← hname, calleeName_vl adm]
        simp [spec]
    · erw [project_stack]
      apply foldl_max_le _ _ _ (Nat.zero_le _)
      intro v hv
      simp only [List.mem_map, List.mem_filter] at hv
      obtain ⟨ev, ⟨hev, _⟩, rfl⟩ := hv
      exact (AC ev hev).low
    · erw [project_steps]; exact steps_le he adm
    · refine ⟨fpc, fsp, fun k h1 h2 => fregs k h1 (by omega), f18⟩

end Ssz.ARM64.ssz_child_level
