import SszProofs.RISCV64.ssz_subtree_root.End

/-! `ssz_subtree_root` on RISC-V: the step of the joint induction (`MerkleRec.subStep`), and the
`equal` theorems of the three recursive Merkle helpers with no hypothesis. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun subtreeWalk subtreeLeaves)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Bounds

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The entry state is the start of `pre`. -/
theorem st0 (ent : entry m a) (adm : Adm b e m a) : St Tr e.base e.cpu 0x1410 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (23, e.cpu.reg 23), (24, e.cpu.reg 24), (25, e.cpu.reg 25), (26, e.cpu.reg 26),
      (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.range), (13, ofN a.work), (14, ofN a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩, ⟨by decide, by rw [← F.r14]; rfl⟩⟩) x v hx
  simpa using this

theorem steps_le (mmv T L dpv hp : Nat) (hm : mmv ≤ 2 ^ 64) (hT : T ≤ L + (64 * (hp + 64) + 400)) (hd : dpv ≤ 64) :
    mmv * T + dpv * (19 + hp) ≤ 2 ^ 64 * (L + (64 * (hp + 64) + 400)) + (2 ^ 64 + 64) * (hp + 64) := by
  have h1 : mmv * T ≤ 2 ^ 64 * (L + (64 * (hp + 64) + 400)) := Nat.mul_le_mul hm hT
  have h2 : dpv * (19 + hp) ≤ (2 ^ 64 + 64) * (hp + 64) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The result through the frontier loop. -/
theorem res_walk {F0 : Frontier} {h0 : ByteArray} {Fu : Frontier} {hu : ByteArray} {p : Bool} {hv : ByteArray}
    (hlt : lo m a < cnt m a)
    (hL : leafLoop (leafF m a) (lo m a) (mm m a) (mm m a) Fu hu = leafLoop (leafF m a) (lo m a) (mm m a) 0 F0 h0)
    (hC : closeRun Fu (mm m a) (dp m a) (dp m a) p hv = closeRun Fu (mm m a) (dp m a) 0 false hu) :
    subtreeWalk (leafF m a) (cnt m a) (lo m a) (dp m a) F0 h0 = if p then hv else Fu (dp m a) := by
  have e1 : leafLoop (leafF m a) (lo m a) (mm m a) (mm m a) Fu hu = (Fu, hu) := by
    rw [leafLoop, if_neg (Nat.lt_irrefl _)]
  have e2 : closeRun Fu (mm m a) (dp m a) (dp m a) p hv = (p, hv) := by
    rw [closeRun, if_neg (Nat.lt_irrefl _)]
  rw [e1] at hL
  rw [e2] at hC
  unfold subtreeWalk
  rw [if_neg (by omega)]
  show (if (closeRun (leafLoop (leafF m a) (lo m a) (mm m a) 0 F0 h0).1 (mm m a) (dp m a) 0 false
      (leafLoop (leafF m a) (lo m a) (mm m a) 0 F0 h0).2).1 then _ else _) = _
  rw [← hL]
  show (if (closeRun Fu (mm m a) (dp m a) 0 false hu).1 then (closeRun Fu (mm m a) (dp m a) 0 false hu).2
    else Fu (dp m a)) = _
  rw [← hC]

end

open Ssz.RISCV64.ssz_subtree_root in
/-- **The step of `ssz_subtree_root`.** -/
theorem _root_.Ssz.RISCV64.MerkleRec.subStep : SubStep := by
  intro b m a ent hb1 hb2 eqL e adm
  have adm' : Adm b e m a := adm
  obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
  have hss := stack_sub_hash .riscv64 hl1
  have hb : 128 + 576 ≤ b := by
    simp only [frameSub, hpStack] at hss
    have : Ssz.Contract.SubtreeRoot.D m a = descriptorAt m a.desc := rfl
    unfold lvS at hb1; rw [this] at hss; omega
  have F := facts ent adm'
  obtain ⟨A0, R0⟩ := pre ent adm' (by omega)
  obtain ⟨s, g0, st⟩ := R0.1 adm'.placed e.cpu (st0 ent adm')
  have key : ∃ u A n cs, Seg e.base e.cpu.mem s 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n + 19 + 14 ≤ sbSub m a ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
    by_cases hle : cnt m a ≤ lo m a
    · obtain ⟨u, A, g, q, hu⟩ := pathZero ent adm' (by omega) hle st
      refine ⟨u, A, 13, [], g, q, ?_, fun c hc => absurd hc List.not_mem_nil, hu⟩
      show 13 + 19 + 14 ≤ subSteps consts KK (lvS m a)
      have e1 : consts.sub = 400 := rfl
      unfold subSteps; omega
    · have hlt : lo m a < cnt m a := by omega
      obtain ⟨u1, A1, n1, g1, q1', hn1, h1⟩ := pathSetup ent adm' (by omega) hlt st
      obtain ⟨u2, A2, n2, cs2, g2, q2', hn2, hc2, h2⟩ := leafLoopRun ent adm' hb hlt eqL (mm m a) 0 u1 (by omega) h1
      obtain ⟨u3, A3, g3, q3', h3⟩ := exitLoop ent adm' (by omega) hlt h2
      obtain ⟨u4, p, A4, n4, cs4, g4, q4', hn4, hc4, h4⟩ := closeLoop ent adm' hb hlt (dp m a) 0 false u3 (by omega) h3
      obtain ⟨u5, A5, n5, g5, q5', hn5, h5, hroot⟩ := pathEnd ent adm' (by omega) h4
      refine ⟨u5, A1 ++ A2 ++ A3 ++ A4 ++ A5, n1 + n2 + 3 + n4 + n5, [] ++ cs2 ++ [] ++ cs4 ++ [],
        (((g1.trans g2).trans g3).trans g4).trans g5, ?_, ?_, ?_, ⟨h5.pc, h5.sp, h5.r8, h5.r27, h5.slots, h5.auth,
        h5.chg, ?_⟩⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (((hx | hx) | hx) | hx) | hx
        · exact q1' x hx
        · exact q2' x hx
        · exact q3' x hx
        · exact q4' x hx
        · exact q5' x hx
      · have hT : turnSteps m a ≤ leafSteps consts KK (lvS m a) + (64 * (ssz_hash_pair.steps + 64) + 400) := by
          unfold turnSteps; omega
        have hs := steps_le (mm m a) (turnSteps m a) (leafSteps consts KK (lvS m a)) (dp m a) ssz_hash_pair.steps
          (by have := mm_lt ent; omega) hT F.d64
        show n1 + n2 + 3 + n4 + n5 + 19 + 14 ≤ subSteps consts KK (lvS m a)
        have e1 : consts.sub = 400 := rfl
        have e2 : consts.loop = 64 * (ssz_hash_pair.steps + 64) + 400 := rfl
        have e3 : consts.hp = ssz_hash_pair.steps := rfl
        have e4 : consts.hash = 64 := rfl
        have e5 : KK = 2 ^ 64 := rfl
        unfold subSteps
        generalize leafSteps consts KK (lvS m a) = L at hs ⊢
        rw [e1, e2, e3, e4, e5]
        have hn2' : n2 ≤ mm m a * turnSteps m a := by simpa using hn2
        have hn4' : n4 ≤ dp m a * (19 + ssz_hash_pair.steps) := by simpa using hn4
        omega
      · intro c hc
        simp only [List.mem_append, List.nil_append, List.append_nil] at hc
        rcases hc with hc | hc
        · exact hc2 c hc
        · exact hc4 c hc
      · refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a 0 _ (Fm m a u1.mem)
          (Hm m a u1.mem)).mpr ⟨rfl, ?_, h5.walk, h5.ws⟩
        rw [hroot]
        exact (res_walk hlt h2.inv h4.inv).symm
  obtain ⟨u, A, n, cs, g, q, hn, hc, hu⟩ := key
  obtain ⟨t, d, qf, E, chg⟩ := finish adm' (by omega) hu
  have D := ((g0.trans g).done d)
  refine equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hb2 ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q x hx
    · exact qf x hx
  · omega
  · intro c hcm
    simp only [List.nil_append, List.append_nil] at hcm
    exact hc c hcm
  · exact E.res.1

end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_root
/-- **`ssz_level_root` equals its contract** on RISC-V, with no hypothesis. -/
theorem equal : Ssz.Contract.LevelRoot.spec.Equal .riscv64 MerkleRec.sbRoot
    (MerkleRec.Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_root MerkleRec.subStep
end Ssz.RISCV64.ssz_level_root

namespace Ssz.RISCV64.ssz_subtree_root
/-- **`ssz_subtree_root` equals its contract** on RISC-V, with no hypothesis. -/
theorem equal : Ssz.Contract.SubtreeRoot.spec.Equal .riscv64 MerkleRec.sbSub
    (MerkleRec.Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_sub MerkleRec.subStep
end Ssz.RISCV64.ssz_subtree_root

namespace Ssz.RISCV64.ssz_level_leaf
/-- **`ssz_level_leaf` equals its contract** on RISC-V, with no hypothesis. -/
theorem equal : Ssz.Contract.LevelLeaf.spec.Equal .riscv64 MerkleRec.sbLeaf
    (MerkleRec.Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  MerkleRec.equal_leaf MerkleRec.subStep
end Ssz.RISCV64.ssz_level_leaf
