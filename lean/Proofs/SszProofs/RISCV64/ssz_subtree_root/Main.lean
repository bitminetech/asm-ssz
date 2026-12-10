import SszProofs.RISCV64.ssz_subtree_root.End

/-! `ssz_subtree_root` on RISC-V: the step of the joint induction (`MerkleRec.subStep`), and the
`equal` theorems of the three recursive Merkle helpers with no hypothesis. -/

open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.RISCV64.MachineL (EqualAt)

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
theorem st0 (ent : entry m a) (adm : Adm b e m a) : St Tr e.base e.cpu 0x4b0 [] (view0 a e.cpu) e.cpu := by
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

/-- The step budget of `step`, hidden from `omega`. -/
@[irreducible] def budget (KL HP : Nat) : Nat :=
  800 + 2 ^ 64 * (KL + (64 * (HP + 64) + 400)) + (2 ^ 64 + 64) * (HP + 64)

theorem budget_ge (KL HP : Nat) : 800 ≤ budget KL HP := by unfold budget; omega

theorem budget_main (KL HP mmv dpv T n1 n2 n4 n5 S : Nat) (hm : mmv ≤ 2 ^ 64) (hd : dpv ≤ 64)
    (hT : T ≤ KL + (64 * (HP + 64) + 400)) (h1 : n1 + n5 + 3 + 19 + 14 ≤ 800) (h2 : n2 ≤ mmv * T)
    (h4 : n4 ≤ dpv * (19 + HP)) (hS : budget KL HP ≤ S) : n1 + n2 + 3 + n4 + n5 + 19 + 14 ≤ S := by
  unfold budget at hS
  have := steps_le mmv T KL dpv HP hm hT hd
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
theorem step {b : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hb : 128 + 576 ≤ b)
    (hbs : b ≤ spec.stackBound .riscv64 m a)
    {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat}
    (eqL : ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbL (Leaf.machine (b - 128)) mc ac)
    {KL : Nat} (hKL : ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), ac.desc = a.desc → ac.node = a.node →
      AgreeOn (descriptorBytes m a.desc) m mc → sbL mc ac ≤ KL)
    {sbS : Bytes → Args → Nat}
    (hsb : 800 + 2 ^ 64 * (KL + (64 * (ssz_hash_pair.steps + 64) + 400)) +
      (2 ^ 64 + 64) * (ssz_hash_pair.steps + 64) ≤ sbS m a) :
    EqualAt spec .riscv64 sbS (Sub.machine b) m a := by
  intro e adm
  have hB : budget KL ssz_hash_pair.steps ≤ sbS m a := by unfold budget; exact hsb
  clear hsb
  have adm' : Adm b e m a := adm
  have eqLL : LeafEq sbL KL b m a := ⟨eqL, hKL⟩
  have F := facts ent adm'
  obtain ⟨A0, R0⟩ := pre ent adm' (by omega)
  obtain ⟨s, g0, st⟩ := R0.1 adm'.placed e.cpu (st0 ent adm')
  have key : ∃ u A n cs, Seg e.base e.cpu.mem s 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n + 19 + 14 ≤ sbS m a ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
    by_cases hle : cnt m a ≤ lo m a
    · obtain ⟨u, A, g, q, hu, -⟩ := pathZero ent adm' (by omega) hle st
      refine ⟨u, A, 13, [], g, q, ?_, fun c hc => absurd hc List.not_mem_nil, hu⟩
      have := budget_ge KL ssz_hash_pair.steps
      omega
    · have hlt : lo m a < cnt m a := by omega
      obtain ⟨u1, A1, n1, g1, q1', hn1, h1⟩ := pathSetup ent adm' (by omega) hlt st
      obtain ⟨u2, A2, n2, cs2, g2, q2', hn2, hc2, h2⟩ := leafLoopRun ent adm' hb hlt eqLL (mm m a) 0 u1 (by omega) h1
      obtain ⟨u3, A3, g3, q3', h3, -⟩ := exitLoop ent adm' (by omega) hlt h2
      obtain ⟨u4, p, A4, n4, cs4, g4, q4', hn4, hc4, h4⟩ := closeLoop ent adm' hb hlt (dp m a) 0 false u3 (by omega) h3
      obtain ⟨u5, A5, n5, g5, q5', hn5, h5, hroot, -⟩ := pathEnd ent adm' (by omega) h4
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
      · have hT : turnSteps KL ≤ KL + (64 * (ssz_hash_pair.steps + 64) + 400) := by
          unfold turnSteps; omega
        have hn2' : n2 ≤ mm m a * turnSteps KL := by simpa using hn2
        have hn4' : n4 ≤ dp m a * (19 + ssz_hash_pair.steps) := by simpa using hn4
        exact budget_main KL ssz_hash_pair.steps (mm m a) (dp m a) (turnSteps KL) n1 n2 n4 n5 _
          (by have := mm_lt ent; omega) F.d64 hT (by omega) hn2' hn4' hB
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
  obtain ⟨t, d, qf, E, chg, -⟩ := finish adm' (by omega) hu
  have D := ((g0.trans g).done d)
  refine equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hbs ⟨E.pc, E.sp, E.saved⟩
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

