import SszProofs.ARM64.ssz_build_proof.Final

/-!
`ssz_build_proof` on ARM64 against its contract `Ssz.Contract.BuildProof.spec` under
`machineA` (the shared ARM64 machine at text offset 3376 with the text loaded at a multiple
of 8, for the zero table SETUP_CTX passes as `ctx.zero`).

The run: ENTER and the checks (`early`); SETUP_CTX (`start`); pass 0 from label 30
(`pass_run`: `enter31` and the level induction `levels` on `proofLevels`, which pass 0 runs
with no node written); label 70 (`pass70`): the branch size check, the header, pass 1 the
same way; label 79 and the RET with the branch the reference gives (`branch_nodes`).

The step bound: 260 own instructions and twice the bound of a pass, `valueFuel × levelB`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound of `ssz_build_proof`. -/
def stepBound (m : Bytes) (a : Args) : Nat :=
  260 + 2 * (Ssz.Layout.valueFuel (descriptorAt m a.type) * levelB)

/-- The reference level of the caller's value. -/
abbrev topL (m : Bytes) (a : Args) : Level :=
  refL m a (descriptorAt m a.type).root (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- One pass from label 30. -/
theorem pass_run (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P : Nat} {t : State}
    (h : At30 e m a P t) :
    Goal e m a P (78 + Ssz.Layout.valueFuel (descriptorAt m a.type) * levelB) t []
      (Ssz.Reference.proofLevels (descriptorAt m a.type) m (Ssz.Layout.valueFuel (descriptorAt m a.type))
        (topL m a) (index m a) (dN m a)) := by
  obtain ⟨g, L, s, G, l, a31⟩ := enter31 he A big h
  have hl := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_root_le m a.type he.1.1
  have hn := (BuildProofCall.top_valid he).1
  have h12 : Builder.maxLevels = 12 := rfl
  have hlev : levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root ≤
      Ssz.Layout.valueFuel (descriptorAt m a.type) := by
    unfold Ssz.Layout.valueFuel; omega
  have q := levels he A big b8 h0 _ _ _ _ _ 0 [] g a31 hlev
  rw [Nat.sub_zero] at q
  exact Goal.pre ⟨L, s, G, l⟩ q

/-- The whole run from the entry to the RET. -/
theorem run_all (he : entry m a) (A : Adm e m a) (b8 : e.base.toNat % 8 = 0) :
    ∃ fn L, Rest e m a (stepBound m a) e.state fn L := by
  rcases early he A with ⟨fn, L, R⟩ | ⟨u, v, L, sv, gv, lv, S⟩
  · exact ⟨fn, L, R.mono (by unfold stepBound; omega)⟩
  have big := S.big
  have h2 := S.two
  have h0 : index m a ≠ 0 := by omega
  obtain ⟨t, st, a30⟩ := start he A S
  have p0 : Piece e m a 48 e.state t := ⟨L ++ setTr e.base e.state, sv.trans st, gv.append (good_set he A big), by
    simp only [List.length_append, setTr, List.length_cons, List.length_nil]; omega⟩
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.type he.1.1
  have hL : Ssz.Reference.valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlotRef m a.type a.value) = topL m a :=
    Ssz.Proofs.Reference.ValueLevelWalk.valueLevelWalk_eq _ hk (Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.type he.1.1) _ _ _
  have hso : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = true := by
    unfold scratchNeed; exact decide_eq_true (by omega)
  have hW : walkRef m a = Ssz.Reference.buildProofWalk (descriptorAt m a.type) m (topL m a) (index m a) true
      (branchSize m a.branch) := by
    unfold walkRef; rw [hL, hso]
  have hwalk : walkRef m a =
      match Ssz.Reference.proofLevels (descriptorAt m a.type) m (Ssz.Layout.valueFuel (descriptorAt m a.type))
          (topL m a) (index m a) (dN m a) with
      | .error c => .error c
      | .ok nodes => if branchSize m a.branch < 24 + 32 * dN m a then .error Status.BUFFER_TOO_SMALL
          else .ok nodes.reverse := by
    rw [hW]; unfold Ssz.Reference.buildProofWalk
    rw [if_neg h0, if_neg (by omega)]
    rfl
  have G0 := pass_run he A big b8 h0 a30
  have sb : 48 + (78 + Ssz.Layout.valueFuel (descriptorAt m a.type) * levelB) + 13 +
      (78 + Ssz.Layout.valueFuel (descriptorAt m a.type) * levelB) + 2 + 9 ≤ stepBound m a := by
    unfold stepBound; omega
  cases hr : Ssz.Reference.proofLevels (descriptorAt m a.type) m (Ssz.Layout.valueFuel (descriptorAt m a.type))
      (topL m a) (index m a) (dN m a) with
  | error c =>
    rw [hr] at G0 hwalk
    obtain ⟨g, p, cg, ra⟩ := G0
    obtain ⟨fn, L', R⟩ := refuse_at A cg ra (res_error he hwalk)
    obtain ⟨L'', R'⟩ := Rest.pre (p0.trans p) R
    exact ⟨fn, L'', R'.mono (by omega)⟩
  | ok nodes =>
    rw [hr] at G0 hwalk
    dsimp only at hwalk
    obtain ⟨lv, w, i, s, g, p, cg, pcg⟩ := G0
    rcases pass70 he A big h0 cg pcg with ⟨h10, _⟩ | ⟨_, hb, v1, p1, c1, pc1⟩ | ⟨_, hb, v1, p1, a30'⟩
    · exact absurd h10 (by decide)
    · rw [if_pos hb] at hwalk
      obtain ⟨fn, L', R⟩ := refuse_wall A c1 pc1 (by decide) (by decide) i4424 i4428 (by decide) (res_error he hwalk _)
      obtain ⟨L'', R'⟩ := Rest.pre ((p0.trans p).trans p1) R
      exact ⟨fn, L'', R'.mono (by omega)⟩
    · rw [if_neg (by omega)] at hwalk
      have G1 := pass_run he A big b8 h0 a30'
      rw [hr] at G1
      obtain ⟨lv', w', i', s', g', p', cg', pcg'⟩ := G1
      rcases pass70 he A big h0 cg' pcg' with ⟨_, v2, p2, c2, pc2, m2⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have hmb : (fun p => v2.mem.read8 p) = (fun p => g'.mem.read8 p) := by rw [m2]
        have hlen : nodes.length = dN m a := by have := cg'.len rfl; simpa using this
        have hnodes : Written m a (fun p => v2.mem.read8 p) nodes := by
          rw [hmb]; have := cg'.nodes rfl; simpa using this
        obtain ⟨h8, h16, _⟩ := cg'.head rfl
        rw [← hmb] at h8 h16
        have hres : result m a ((0x0000#16 : BitVec 16).zeroExtend 64).toNat (fun p => v2.mem.read8 p) := by
          have q := (Ssz.Proofs.Reference.BuildProofWalk.BuildProof.result_iff_walk m a 0
            (fun p => v2.mem.read8 p) he).mpr
          have hwr := hwalk
          unfold walkRef at hwr
          rw [hwr] at q
          apply q
          refine ⟨rfl, ?_, h8, by rw [List.length_reverse, hlen]; exact h16, branch_nodes hlen hnodes h8 h16⟩
          show u64At (fun p => v2.mem.read8 p) a.branch = u64At m a.branch
          have bf := br_fit he
          apply u64At_same
          intro j hj
          rw [m2]
          exact cg'.readable_byte he A big (Or.inr (Or.inr (Or.inr (Or.inr (within_addr _ _ _ hj (by omega))))))
        obtain ⟨fn, L', R⟩ := refuse_wall A c2 pc2 (by decide) (by decide) i4416 i4420 (by decide) hres
        obtain ⟨L'', R'⟩ := Rest.pre ((((p0.trans p).trans p1).trans p').trans p2) R
        exact ⟨fn, L'', R'.mono (by omega)⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)

/-- `Spec.Equal` at one admissible entry. -/
theorem equalAt_bp (he : spec.entry m a)
    (adm : machineA.admissible e m a) :
    EqualAt spec stepBound machineA e m a := by
  obtain ⟨A, b8⟩ := adm_of adm
  obtain ⟨fn, L, R⟩ := run_all he A b8
  refine ⟨⟨fn, _, L, R.walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique R.walk.1
  subst h1 h2 hrun
  refine ⟨?_, R.back⟩
  exact
    { result := by erw [project_status, project_after]; exact R.res
      writes := fun p hp => by erw [project_writes] at hp; exact R.good.wr p hp
      reads := fun p hp => by erw [project_reads] at hp; exact R.good.rd p hp
      unchanged := fun p hw hs => by erw [project_after]; exact R.kept p hw hs
      rollback := fun _ p hp => hp.elim
      calls := fun c hc => by erw [project_calls] at hc; exact R.good.cl c hc
      stack := by erw [project_stack]; exact stackUse_le R.good.st
      steps := by erw [project_steps]; exact R.len }

end

/-- **`ssz_build_proof` meets its contract on ARM64** on `machineA`, the shared machine with
an 8 byte aligned load address. -/
theorem equal : spec.Equal .arm64 stepBound machineA :=
  fun _ _ _ he adm => equalAt_bp he adm

end Ssz.ARM64.ssz_build_proof
