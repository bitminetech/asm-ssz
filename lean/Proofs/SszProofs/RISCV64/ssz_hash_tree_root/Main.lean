import SszProofs.RISCV64.ssz_hash_tree_root.Paths

/-! `ssz_hash_tree_root` on RISC-V: the general contract machine (`MachineL`) at the contract's
stack bound (6752 bytes) and `equal`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.RISCV64.Seg (Seg Done)

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: 400 instructions of its own and of `ssz_value_level`, and one
`ssz_level_root` at nesting at most 12. -/
def stepBound : Bytes → Args → Nat := fun _ _ => 400 + lrSteps

/-- The RISC-V contract machine of `ssz_hash_tree_root`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_hash_tree_root args bound readable writable

section
variable {Args' : Type}

/-- `MerkleRec.equalAt_of_done` for a contract with no state bytes: any status. -/
theorem equalAt_of_done' {spec' : Ssz.Contract.Spec Args'} {sb : Bytes → Args' → Nat} {r : Routine}
    {argsOf : Args' → List Nat} {b : Nat} {m : Bytes} {a : Args'} {e : Env}
    (adm : Admissible r (argsOf a) b (spec'.readable m a) (spec'.writable m a) e m)
    {t : CPU} {A : List Access} {n : Nat} {cs : List String} (d : Done e.base e.cpu t A n cs)
    (q : ∀ x ∈ A, Footprint.Ok b e (spec'.readable m a) (spec'.writable m a) x) (hn : n ≤ sb m a)
    (hc : ∀ c ∈ cs, c ∈ spec'.callees) (hres : spec'.result m a (t.reg 10).toNat (fun p => t.mem.read8 p))
    (hroll : ∀ p, ¬spec'.state m a p) (chg : Chg b e (spec'.writable m a) m t.mem)
    (hst : b ≤ spec'.stackBound .riscv64 m a)
    (ret : t.pc = e.cpu.reg 1 ∧ t.reg 2 = e.cpu.reg 2 ∧ ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x) :
    (∃ f run, (MachineL.machine r argsOf b spec'.readable spec'.writable).exec e f run) ∧
      ∀ f run, (MachineL.machine r argsOf b spec'.readable spec'.writable).exec e f run →
        spec'.Guarantees .riscv64 sb ((MachineL.machine r argsOf b spec'.readable spec'.writable).stack e) m a run ∧
          (MachineL.machine r argsOf b spec'.readable spec'.writable).returned e f := by
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := d
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm hrun
    exact ⟨fn, _, ex⟩
  · intro fn run ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok b e (spec'.readable m a) (spec'.writable m a) x := by
      intro x hx; exact q x (by rw [← hacc]; exact hx)
    refine ⟨⟨hres, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hw hs
      show t.mem.read8 p = m p
      by_contra hne
      rcases chg p hne with h | h
      · exact hs h
      · exact hw h
    · intro _ p hp; exact absurd hp (hroll p)
    · intro c hc'
      have hc'' : c ∈ Machine.calls e.base evs := hc'
      rw [hcalls] at hc''
      exact hc c hc''
    · exact Nat.le_trans (Machine.stackUse_le _ _ _) hst
    · show evs.length ≤ sb m a
      rw [hlen]; exact hn
    · show fn.cpu.pc = _ ∧ _
      rw [hf]; exact ret

end

/-- The run when the check passes, to LEAVE. -/
theorem runOk (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm bound e m a) (hbig : ¬scr m a < nScr m a) :
    ∃ u A n cs, Seg e.base e.cpu.mem e.cpu 0 u 0 A n cs ∧ (∀ x ∈ A, Q bound e m a x) ∧ n ≤ 387 + lrSteps ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ AtL bound e m a 0 u := by
  have hb : 128 ≤ bound := by unfold bound; omega
  obtain ⟨s, A0, g0, q0, st⟩ := toCall1 ent adm hb hbig
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, P, hl⟩ := call1 ent adm hb hbig st
  have h : After1 bound e m a s out := ⟨st, P, hl⟩
  obtain ⟨A2, R2⟩ := mid ent adm hb hbig h
  obtain ⟨t, g2, st2⟩ := R2.1 P.placed out (st1 h)
  obtain ⟨out2, A3, n3, cs3, g3, q3', hn3, hc3, P2, -, hres⟩ :=
    call2 rootS progS subS leafS ent adm (by unfold bound; omega) (by unfold bound; omega) hbig h st2
  obtain ⟨u, A4, g4, q4', hu⟩ := pathOk ent adm hb hbig h st2 P2 hres
  refine ⟨u, A0 ++ A1 ++ A2 ++ A3 ++ A4, 55 + n1 + 8 + n3 + 2, [] ++ cs1 ++ [] ++ cs3 ++ [],
    (((g0.trans g1).trans (Seg.lift P.auth g2)).trans g3).trans g4, ?_, ?_, ?_, hu⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact q0 x hx
    · exact q1' x hx
    · exact R2.2 x hx
    · exact q3' x hx
    · exact q4' x hx
  · omega
  · intro c hc
    simp only [List.mem_append, List.nil_append, List.append_nil] at hc
    rcases hc with hc | hc
    · exact hc1 c hc
    · exact hc3 c hc

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns `BUFFER_TOO_SMALL` when the
scratch is below the root node's `scratch`, else `SSZ_OK` with `root` holding the hash tree
root (`HashTreeRoot.result`); writes only `root` and the scratch, reads only readable or
writable bytes (and image bytes, which the trace drops), changes nothing else outside its stack
region, calls only the declared callees, stays in 6752 stack bytes and `stepBound`
instructions, and returns under the LP64D ABI. -/
theorem equalWith (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep) :
    spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm bound e m a := adm
  have hb : 128 ≤ bound := by unfold bound; omega
  have hst : bound ≤ spec.stackBound .riscv64 m a := le_refl _
  have hroll : ∀ p, ¬spec.state m a p := fun _ h => h
  by_cases hsm : scr m a < nScr m a
  · obtain ⟨u, A, g, q, hu⟩ := pathSmall ent adm' hb hsm
    obtain ⟨t, d, qf, E, chg⟩ := finish adm' hb (by decide) hu
    have D := g.done d
    refine equalAt_of_done' adm' D ?_ ?_ ?_ E.res hroll chg hst ⟨E.pc, E.sp, E.saved⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact q x hx
      · exact qf x hx
    · show 25 + 13 ≤ 400 + lrSteps; omega
    · intro c hc; exact absurd hc List.not_mem_nil
  · obtain ⟨u, A, n, cs, g, q, hn, hc, hu⟩ := runOk rootS progS subS leafS ent adm' hsm
    obtain ⟨t, d, qf, E, chg⟩ := finish adm' hb (by decide) hu
    have D := g.done d
    refine equalAt_of_done' adm' D ?_ ?_ ?_ E.res hroll chg hst ⟨E.pc, E.sp, E.saved⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact q x hx
      · exact qf x hx
    · show n + 13 ≤ 400 + lrSteps; omega
    · intro c hcs
      rw [List.append_nil] at hcs
      exact hc c hcs

end Ssz.RISCV64.ssz_hash_tree_root
