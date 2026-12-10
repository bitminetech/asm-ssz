import SszProofs.RISCV64.ssz_build_proof.Passes
import SszProofs.RISCV64.ssz_build_proof.Fin

/-! `ssz_build_proof` on RISC-V: both passes (`runOk`), the step bound, the contract machine at the
contract's stack bound (6688 bytes) and `equal`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: the head, two passes of at most `valueFuel + 1` levels, LEAVE. -/
def stepBound : Bytes → Args → Nat := fun m a => 1100 + 2 * ((valueFuel (descriptorAt m a.type) + 1) * LC)

/-- The RISC-V contract machine of `ssz_build_proof`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_build_proof args bound readable writable

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The result of `SSZ_OK` after pass 1. -/
theorem result_ok (ent : entry m a) (adm : Adm b e m a) {nodes : List ByteArray} (hw : walk m a = .ok nodes.reverse)
    {M : Memory} (inv : Inv b e m a M) (hl : nodes.length = dD m a) (hn : Written m a M nodes)
    (hoff : u64At (fun p => M.read8 p) (a.branch + 8) = 24)
    (hcnt : u64At (fun p => M.read8 p) (a.branch + 16) = dD m a) :
    result m a 0 (fun p => M.read8 p) := by
  have := (Ssz.Proofs.Reference.BuildProofWalk.BuildProof.result_iff_walk m a 0 (fun p => M.read8 p) ent).mpr
  apply this
  unfold walk at hw
  rw [hw]
  have rb := rd_branch ent
  refine ⟨rfl, ?_, ⟨by omega, hoff⟩, ⟨by rw [List.length_reverse]; have := dD_lt m a; omega,
    by rw [hcnt, List.length_reverse, hl]⟩, branch_nodes hl hn hoff hcnt⟩
  apply Ssz.RISCV64.ssz_value_level.u64At_agree
  intro i hi
  have := inv.keep (ofN (a.branch + i)) (Or.inl (rb.rd i hi))
  simpa [addr] using this

set_option maxHeartbeats 4000000 in
/-- The run when the index is at least 2 and the scratch check passes, to LEAVE. -/
theorem runOk (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hbig : ¬scr m a < nScr m a) :
    ∃ u A n cs st, Seg e.base e.cpu.mem e.cpu 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n + 13 ≤ stepBound m a ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ st < 2 ^ 64 ∧ AtL b e m a st u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have dl := dD_lt m a
  have hW := walk_eq ent h0 h1 hbig
  obtain ⟨u0, A0, g0, q0, h30⟩ := start ent adm (by omega) h0 h1 hbig
  have R0 := passRun ent adm hb hbig h30
  have hSB : 4 * dD m a + 57 + 2 * (337 + (valueFuel (descriptorAt m a.type) + 1) * LC) + 40 ≤ stepBound m a := by
    unfold stepBound; omega
  cases hr : passL m a with
  | error c =>
    rw [hr] at R0
    obtain ⟨t, A1, n1, cs1, g1, q1, hn1, hc1, hc64, ex⟩ := R0
    rw [hr] at hW
    exact ⟨t, A0 ++ A1, 4 * dD m a + 57 + n1, [] ++ cs1, c, g0.trans g1,
      fun x hx => (List.mem_append.mp hx).elim (q0 x) (q1 x), by omega,
      fun c' hc => by rw [List.nil_append] at hc; exact hc1 c' hc, hc64, ex.atL (result_err ent hW _)⟩
  | ok nodes =>
    rw [hr] at R0
    obtain ⟨t, A1, n1, cs1, g1, q1, hn1, hc1, pc1, ⟨lv, w, i, s, cr1⟩, -⟩ := R0
    rw [hr] at hW
    dsimp only at hW
    by_cases hsm : branchSize m a.branch < 24 + 32 * dD m a
    · rw [if_pos hsm] at hW
      obtain ⟨t2, A2, g2, q2, ex⟩ := seg70_small ent adm (by omega) cr1 pc1 hsm
      exact ⟨t2, A0 ++ A1 ++ A2, 4 * dD m a + 57 + n1 + 8, [] ++ cs1 ++ [], 1, (g0.trans g1).trans g2,
        fun x hx => by
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact q0 x hx
          · exact q1 x hx
          · exact q2 x hx, by omega,
        fun c' hc => by simp only [List.nil_append, List.append_nil] at hc; exact hc1 c' hc, by decide,
        ex.atL (result_err ent hW _)⟩
    · rw [if_neg hsm] at hW
      obtain ⟨t2, A2, g2, q2, h30'⟩ := seg70_next ent adm (by omega) hs cr1 pc1 hsm
      have R1 := passRun ent adm hb hbig h30'
      rw [hr] at R1
      obtain ⟨t3, A3, n3, cs3, g3, q3, hn3, hc3, pc3, ⟨lv', w', i', s', cr3⟩, hl3⟩ := R1
      obtain ⟨t4, A4, g4, q4, ex, hm4⟩ := seg70_ok adm (by omega) cr3 pc3
      have hl : nodes.length = dD m a := by simpa using hl3 rfl
      obtain ⟨e1, e2, -⟩ := cr3.head rfl
      have hn : Written m a t3.mem nodes := by simpa using cr3.nodes rfl
      refine ⟨t4, A0 ++ A1 ++ A2 ++ A3 ++ A4, 4 * dD m a + 57 + n1 + 12 + n3 + 4,
        [] ++ cs1 ++ [] ++ cs3 ++ [], 0, (((g0.trans g1).trans g2).trans g3).trans g4, ?_, ?_, ?_, by decide,
        ex.atL ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (((hx | hx) | hx) | hx) | hx
        · exact q0 x hx
        · exact q1 x hx
        · exact q2 x hx
        · exact q3 x hx
        · exact q4 x hx
      · unfold stepBound; omega
      · intro c' hc
        simp only [List.nil_append, List.append_nil, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hc1 c' hc
        · exact hc3 c' hc
      · rw [hm4]
        exact result_ok ent adm hW cr3.inv hl hn e1 e2

end

/-- From an `AtL` state at the end of a run, the guarantees. -/
theorem close {e : Env} {m : Bytes} {a : Args} (adm : Adm bound e m a) {u : CPU} {A : List Access} {n : Nat}
    {cs : List String} {st : Nat} (g : Seg e.base e.cpu.mem e.cpu 0 u 0 A n cs) (q : ∀ x ∈ A, Q bound e m a x)
    (hn : n + 13 ≤ stepBound m a) (hc : ∀ c ∈ cs, c ∈ spec.callees) (hst : st < 2 ^ 64) (hu : AtL bound e m a st u) :
    (∃ f run, machine.exec e f run) ∧ ∀ f run, machine.exec e f run →
      spec.Guarantees .riscv64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  have hb : 208 ≤ bound := by unfold bound; omega
  obtain ⟨t, d, qf, E, chg⟩ := finish adm hb hst hu
  exact ssz_hash_tree_root.equalAt_of_done' adm (g.done d)
    (fun x hx => (List.mem_append.mp hx).elim (q x) (qf x)) hn
    (fun c hc' => by rw [List.append_nil] at hc'; exact hc c hc') E.res (fun _ h => h) chg (le_refl _)
    ⟨E.pc, E.sp, E.saved⟩

/-- Section 8, all groups: from every admissible entry that meets the contract's entry conditions,
the modeled call terminates, and every run returns `NOT_A_GINDEX` for index 0,
`ROOT_HAS_NO_BRANCH` for index 1, `BUFFER_TOO_SMALL` when the scratch or the branch is too small,
the path refusal of pass 0, else `SSZ_OK` with `branch` holding `offset` 24, `count` and the nodes
of the branch from the node up (`BuildProof.result`); it writes only `branch` and `scratch`, reads
only readable or writable bytes (and image bytes, which the trace drops), changes nothing else
outside its stack region, calls only the declared callees, stays in 6688 stack bytes and
`stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm bound e m a := adm
  have hb : 208 ≤ bound := by unfold bound; omega
  have hSB : 100 ≤ stepBound m a := by unfold stepBound; omega
  by_cases h0 : index m a = 0
  · obtain ⟨u, A, g, q, hu⟩ := pathZero ent adm' hb h0
    exact close adm' g q (by omega) (fun c hc => absurd hc List.not_mem_nil) (by decide) hu
  by_cases h1 : index m a = 1
  · obtain ⟨u, A, g, q, hu⟩ := pathOne ent adm' hb h0 h1
    exact close adm' g q (by omega) (fun c hc => absurd hc List.not_mem_nil) (by decide) hu
  by_cases hsm : scr m a < nScr m a
  · obtain ⟨u, A, g, q, hu⟩ := pathSmall ent adm' hb h0 h1 hsm
    exact close adm' g q (by omega) (fun c hc => absurd hc List.not_mem_nil) (by decide) hu
  obtain ⟨u, A, n, cs, st, g, q, hn, hc, hst, hu⟩ := runOk ent adm' (le_refl _) h0 h1 hsm
  exact close adm' g q hn hc hst hu

end Ssz.RISCV64.ssz_build_proof
