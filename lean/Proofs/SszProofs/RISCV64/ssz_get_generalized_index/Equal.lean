import SszProofs.RISCV64.ssz_get_generalized_index.Entry
import SszProofs.RISCV64.ssz_get_generalized_index.WalkSim
import SszProofs.RISCV64.Footprint

/-! `Ssz.RISCV64.ssz_get_generalized_index.equal`: the RISC-V `ssz_get_generalized_index`
meets its contract (`Ssz.Contract.GetGeneralizedIndex.spec`) under the RISC-V contract machine. -/

namespace Ssz.RISCV64.ssz_get_generalized_index

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.GetGeneralizedIndex
open Ssz.RISCV64.GG
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.FrameMacros (slot InTop)
open Ssz.RISCV64.Footprint (Ok ok_fetch ok_read ok_write)

set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

theorem readQ_facts {m : Bytes} {a : Args} (ent : entry m a) (b : Addr) (q : Nat)
    (hq : ReadQ (pubOf b m a) q) : q + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, readable m a (BitVec.ofNat 64 (q + i)) := by
  obtain ⟨⟨-, dF, -⟩, ⟨-, pO, -, pS, pF⟩, -⟩ := ent
  unfold Fits at dF pF
  rcases hq with h | h | h
  · refine ⟨by unfold pubOf Pub.D at h; simp only at h; omega, fun i hi => .inl ?_⟩
    unfold descriptorBytes Within; rw [toNat_ofNat_of (by unfold pubOf Pub.D at h; simp only at h; omega)]
    unfold pubOf Pub.D at h; simp only at h; omega
  · refine ⟨by unfold pubOf at h; simp only at h; omega, fun i hi => .inr (.inl ?_)⟩
    unfold Within; rw [toNat_ofNat_of (by unfold pubOf at h; simp only at h; omega)]
    unfold pubOf at h; simp only at h; omega
  · unfold pubOf Pub.p0 Pub.cnt at h; simp only at h
    refine ⟨by omega, fun i hi => .inr (.inr ?_)⟩
    unfold Within; rw [toNat_ofNat_of (by omega)]; omega

theorem link_m {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Link (pubOf e.base m a) (e.cpu.reg 2) e :=
  link_of adm m (fun _ _ => rfl) (fun q hq => (readQ_facts ent e.base q hq).2)
    (fun q hq => (readQ_facts ent e.base q hq).1) ent.2.2.1.1 ent.2.2.1.2

/-- Each access of the call is allowed by the contract footprint. -/
theorem acc_ok {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) (x : Access)
    (h : AccG (pubOf e.base m a) (e.cpu.reg 2) x) : Ok stackB e (readable m a) (writable m a) x := by
  have big : 96 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; unfold stackB at this; omega
  rcases h with h | ⟨k, hk, rfl | rfl⟩ | rfl
  · cases x with
    | fetch => exact ok_fetch _ _
    | read p w =>
      obtain ⟨rfl, q, hq, rfl⟩ := h
      apply ok_read; intro i hi _ _; left
      rw [← BitVec.ofNat_add]; exact (readQ_facts ent e.base q hq).2 i hi
    | write => exact h.elim
  · apply ok_write; intro i hi hs _
    exact absurd (stack_top (Ssz.RISCV64.FrameMacros.slot_top _ (by omega) (by simpa [Width.bytes] using hi) big)) hs
  · apply ok_read; intro i hi hs _
    exact absurd (stack_top (Ssz.RISCV64.FrameMacros.slot_top _ (by omega) (by simpa [Width.bytes] using hi) big)) hs
  · apply ok_write; intro i hi _ _
    have gF := ent.2.2.1.2
    show Within a.gindex 8 _
    unfold Within Fits at *; simp only [pubOf, Width.bytes] at *; bv_omega

theorem gix_apart {g : Nat} (gF : g + 8 ≤ 2 ^ 64) {p : Addr} (h : ¬Within g 8 p) :
    8 ≤ (p - (BitVec.ofNat 64 g + 0x0)).toNat := by
  unfold Within at h
  bv_omega

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns the reference status
(the generalized index of the path, or the refusal of its first fault) with the
index in `gindex` on success, writes only `gindex`, reads only the descriptor and
the path, changes nothing else outside its stack region, calls nothing, stays in 96
stack bytes and in `stepBound` instructions (a function of the path length), and
returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have hg := good_of e.base ent
  obtain ⟨A, n, hn, hacc, hix, H⟩ := whole (pubOf e.base m a) (e.cpu.reg 2) hg
  obtain ⟨out, evs, run, acc, len, calls, ret, r10, mem⟩ := H e (link_m ent adm)
  have big : 96 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; unfold stackB at this; omega
  have gF : a.gindex + 8 ≤ 2 ^ 64 := ent.2.2.1.2
  refine ⟨?_, ?_⟩
  · obtain ⟨fin, ex, -⟩ := MachineL.exec_of_runCall adm run
    exact ⟨fin, _, ex⟩
  · intro fin r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex run
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Ok stackB e (readable m a) (writable m a) x := by
      intro x hx
      exact acc_ok ent adm x (hacc x (by rw [← acc]; exact hx))
    refine ⟨⟨?_, Ssz.RISCV64.Footprint.writes_of fp, Ssz.RISCV64.Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show spec.result m a (out.reg 10).toNat (fun p => out.mem.read8 p)
      rw [Ssz.Proofs.Reference.GindexWalk.result_iff_walk m a ent.1]
      have sim := runA_sim (descriptorAt m a.type) (pathSteps m a.path) (start (pubOf e.base m a))
        ⟨(descriptorAt m a.type).root, 1, false, false⟩ ⟨rfl, rfl, rfl, fun _ => rfl⟩ (fun _ => Nat.le_refl 1)
        (fun x hx => by
          simp only [pathSteps, List.mem_map, List.mem_range] at hx
          obtain ⟨k, _, rfl⟩ := hx
          exact u64_lt _ _)
      have r10' : out.reg 10 = BitVec.ofNat 64
          (statusA (runA (descriptorAt m a.type) (start (pubOf e.base m a)) (pathSteps m a.path))) := r10
      have mem' : out.mem = memA (pubOf e.base m a) (mE e)
          (runA (descriptorAt m a.type) (start (pubOf e.base m a)) (pathSteps m a.path)) := mem
      have hix' : ∀ st, runA (descriptorAt m a.type) (start (pubOf e.base m a)) (pathSteps m a.path) = .ok st →
          st.index < 2 ^ 64 := hix
      have herr := runA_err (descriptorAt m a.type) (pathSteps m a.path) (start (pubOf e.base m a))
      unfold gindexWalk
      revert sim r10' mem' hix' herr
      cases runA (descriptorAt m a.type) (start (pubOf e.base m a)) (pathSteps m a.path) <;>
        cases gindexRun (descriptorAt m a.type) ⟨(descriptorAt m a.type).root, 1, false, false⟩ (pathSteps m a.path) <;>
        intro sim r10' mem' hix' herr <;> simp only [SimRes] at sim
      · subst sim
        simp only
        rw [r10', statusA, toNat_ofNat_of (by have := herr _ rfl; omega)]
      · next a' r' =>
        obtain ⟨-, -, ho, hi⟩ := sim
        by_cases hov : r'.over = true
        · dsimp only
          rw [if_pos hov]
          have ha : a'.over = true := by rw [ho, hov]
          show (out.reg 10).toNat = Status.GINDEX_TOO_LARGE
          rw [r10']; simp [statusA, ha, Status.GINDEX_TOO_LARGE]
        · have hov' : r'.over = false := by simpa using hov
          dsimp only
          rw [if_neg hov]
          have ha : a'.over = false := by rw [ho, hov']
          show (out.reg 10).toNat = Status.OK ∧ u64At (fun p => out.mem.read8 p) a.gindex = r'.index
          refine ⟨by rw [r10']; simp [statusA, ha, Status.OK], ?_⟩
          rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ out.mem (fun _ => rfl), mem']
          simp only [memA, ha, Bool.false_eq_true, if_false]
          have z : (BitVec.ofNat 64 (pubOf e.base m a).gix + 0x0 : Addr) = BitVec.ofNat 64 a.gindex := by
            simp only [pubOf]; bv_omega
          rw [z, Ssz.RISCV64.Bytes.read64_write64, toNat_ofNat_of (hix' a' rfl), hi hov']
    · intro p hw hs
      show out.mem.read8 p = m p
      have h1 : (mE e).read8 p = m p := by
        unfold mE; rw [Ssz.RISCV64.FrameMacros.enter_read8 _ _ big _ hs]; exact adm.memory p
      rw [mem]
      unfold memA
      split
      · exact h1
      · split
        · exact h1
        · exact (Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (gix_apart gF hw)).trans h1
    · intro _ p hp; exact hp.elim
    · intro c hc
      change c ∈ Machine.calls e.base evs at hc
      rw [calls] at hc; cases hc
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ stepBound m a
      rw [len]; exact hn
    · show fin.cpu.pc = _ ∧ _
      rw [hf]; exact ret

end Ssz.RISCV64.ssz_get_generalized_index
