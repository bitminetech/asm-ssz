import SszProofs.RISCV64.ssz_decode_value.Stk

/-! The end of a call: LEAVE 96 at 0x1cca, and `EqualAt` from a run that reaches it.

- `equalAt_of_done`: the generic finish of `MerkleRec.equalAt_of_done` with the rollback
  of a refusal in place of status 0.
- `leaveDone`: from a state at 0x1cca whose frame holds the saved registers, LEAVE and
  `ret` end the run with the ABI restored.
- `equalAt_of_end`: from a segment of the whole run up to 0x1cca, every part of
  `EqualAt` for this entry. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes calleeSaved)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg)

local notation "ofN" => BitVec.ofNat 64

theorem span_ge : 0x1ce4 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

/-- One entry's `EqualAt` part from its whole run, with the rollback of a refusal. -/
theorem equalAt_of_done {B : Nat} {m : Bytes} {a : Args} {e : Env} (adm : AdmB B e m a)
    {t : CPU} {A : List Access} {n : Nat} {cs : List String} (d : Done e.base e.cpu t A n cs)
    (q : ∀ x ∈ A, Footprint.Ok B e (readable m a) (writable m a) x) (hn : n ≤ stepBound m a)
    (hc : ∀ c ∈ cs, c = "ssz_decode_value") (hres : result m a (t.reg 10).toNat (fun p => t.mem.read8 p))
    (hrb : (t.reg 10).toNat ≠ 0 → ∀ p, state m a p → t.mem.read8 p = m p)
    (chg : MerkleRec.Chg B e (writable m a) m t.mem) (hB : B ≤ frameBytes * rank m a)
    (ret : t.pc = e.cpu.reg 1 ∧ t.reg 2 = e.cpu.reg 2 ∧ ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x) :
    (∃ f run, (machineB B).exec e f run) ∧
      ∀ f run, (machineB B).exec e f run →
        spec.Guarantees .riscv64 stepBound ((machineB B).stack e) m a run ∧ (machineB B).returned e f := by
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := d
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm hrun
    exact ⟨fn, _, ex⟩
  · intro fn run ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok B e (readable m a) (writable m a) x := by
      intro x hx; exact q x (by rw [← hacc]; exact hx)
    refine ⟨⟨hres, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hw hs
      show t.mem.read8 p = m p
      by_contra hne
      rcases chg p hne with h | h
      · exact hs h
      · exact hw h
    · intro h p hp; exact hrb h p hp
    · intro c hc'
      have hc'' : c ∈ Machine.calls e.base evs := hc'
      rw [hcalls] at hc''
      rw [hc c hc'']; exact List.mem_singleton.mpr rfl
    · exact Nat.le_trans (Machine.stackUse_le _ _ _) (by rw [stackBound_eq]; exact hB)
    · show evs.length ≤ stepBound m a
      rw [hlen]; exact hn
    · show fn.cpu.pc = _ ∧ _
      rw [hf]; exact ret

theorem listed_leave : ∀ k, k < 11 → localAt (0x1cca + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (192 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_78a
  | 1, _ => exact at_78c
  | 2, _ => exact at_78e
  | 3, _ => exact at_790
  | 4, _ => exact at_792
  | 5, _ => exact at_794
  | 6, _ => exact at_796
  | 7, _ => exact at_798
  | 8, _ => exact at_79a
  | 9, _ => exact at_79c
  | 10, _ => exact at_79e

section
variable {C : Call} (g : Good C)
include g

theorem Good.canRTop {j : Nat} (h0 : 0 < j) (hj : j ≤ 96) : C.e.cpu.mem.canRead (sp0 C - ofN j) 1 = true := by
  apply (g.adm.stackPerm _ _).1
  unfold Machine.stack
  have hs := g.spBig; have hf := g.frameB; unfold frameBytes at hf
  have e : C.e.cpu.reg 2 - (sp0 C - ofN j) = ofN j := by
    apply BitVec.eq_of_toNat_eq
    have := (C.e.cpu.reg 2).isLt
    unfold sp0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, toNat_ofN_small (by omega)]
  omega

/-- LEAVE 96 and `ret` from 0x1cca. -/
theorem leaveDone {u : CPU} (auth : Auth C.e.cpu.mem u.mem) (pc : u.pc = C.e.base + ofN 0x1cca)
    (sp : u.reg 2 = sp1 C) (fr : ∀ k < 11, u.mem.read64 (slot (sp0 C) k) = C.e.cpu.reg (savedReg k))
    (r8 : u.reg 8 = C.e.cpu.reg 8) (r27 : u.reg 27 = C.e.cpu.reg 27) :
    ∃ t A, Done C.e.base u t A 13 [] ∧ (∀ x ∈ A, Q C x) ∧ t.pc = C.e.cpu.reg 1 ∧ t.reg 2 = C.e.cpu.reg 2 ∧
      (∀ x ∈ calleeSaved, t.reg x = C.e.cpu.reg x) ∧ t.reg 10 = u.reg 10 ∧ t.mem = u.mem := by
  have placed : Placed C.e.base C.e.cpu.mem := g.adm.placed
  have hs := g.spBig
  obtain ⟨t, d, tpc, t2, tk, tx, tm⟩ := FrameMacros.leave (N := 0x1cca) (F := 192) (sp0 C) placed auth pc
    (by have := span_ge; omega) (by decide) (by decide) (by decide) (by omega) g.spAl sp listed_leave
    at_7a0 at_7a2 (fun j h0 hj => g.canRTop h0 hj)
  refine ⟨t, _, d, ?_, ?_, t2, ?_, ?_, tm⟩
  · intro x hx
    unfold FrameMacros.leaveAcc at hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_range', List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨j, hj, hx | hx⟩ | hx | hx
    · subst hx; exact Footprint.ok_fetch _ _
    · subst hx
      refine Footprint.ok_read _ _ fun i hi hst _ => absurd ?_ hst
      unfold Machine.stack slot
      have hf := g.frameB; unfold frameBytes at hf
      have e : C.e.cpu.reg 2 - (sp0 C - ofN (96 - 8 * j) + ofN i) = ofN (96 - 8 * j - i) := by
        apply BitVec.eq_of_toNat_eq
        have := (C.e.cpu.reg 2).isLt
        unfold sp0
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [Width.bytes] at hi
        omega
      rw [e, toNat_ofN_small (by omega)]
      simp only [Width.bytes] at hi
      omega
    · subst hx; exact Footprint.ok_fetch _ _
    · subst hx; exact Footprint.ok_fetch _ _
  · rw [tpc, fr 0 (by decide)]
    exact MerkleRec.aligned_return _ g.adm.raEven
  · intro x hx
    simp only [calleeSaved, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tx 8 (by decide) (by decide), r8]
    · exact (tk 1 (by decide)).trans (fr 1 (by decide))
    · exact (tk 2 (by decide)).trans (fr 2 (by decide))
    · exact (tk 3 (by decide)).trans (fr 3 (by decide))
    · exact (tk 4 (by decide)).trans (fr 4 (by decide))
    · exact (tk 5 (by decide)).trans (fr 5 (by decide))
    · exact (tk 6 (by decide)).trans (fr 6 (by decide))
    · exact (tk 7 (by decide)).trans (fr 7 (by decide))
    · exact (tk 8 (by decide)).trans (fr 8 (by decide))
    · exact (tk 9 (by decide)).trans (fr 9 (by decide))
    · exact (tk 10 (by decide)).trans (fr 10 (by decide))
    · rw [tx 27 (by decide) (by decide), r27]
  · exact tx 10 (by decide) (by decide)

end

end Ssz.RISCV64.ssz_decode_value
