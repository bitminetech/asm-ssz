import SszProofs.RISCV64.ssz_serialize_size.ToCall
import SszProofs.RISCV64.ssz_serialize_size.Fin

/-! The `BUFFER_TOO_SMALL` run: the size check fails, `li a0, 1` and LEAVE. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)

local notation "ofN" => BitVec.ofNat 64

theorem aligned_ret (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The state at the return. -/
structure Ends (e : Env) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r

/-- The frame slots after ENTER and any stores away from them. -/
theorem saved_regs {e : Env} {t : CPU} {M : Memory} (big : 96 ≤ (e.cpu.reg 2).toNat)
    (hk : ∀ k, k < 11 → t.reg (savedReg k) = M.read64 (slot (e.cpu.reg 2) k))
    (hM : ∀ k, k < 11 → M.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k))
    (h8 : t.reg 8 = e.cpu.reg 8) (h27 : t.reg 27 = e.cpu.reg 27) :
    ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r := by
  intro r hr
  simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h8
  · rw [show (9 : Reg) = savedReg 1 from rfl, hk 1 (by omega), hM 1 (by omega)]
  · rw [show (18 : Reg) = savedReg 2 from rfl, hk 2 (by omega), hM 2 (by omega)]
  · rw [show (19 : Reg) = savedReg 3 from rfl, hk 3 (by omega), hM 3 (by omega)]
  · rw [show (20 : Reg) = savedReg 4 from rfl, hk 4 (by omega), hM 4 (by omega)]
  · rw [show (21 : Reg) = savedReg 5 from rfl, hk 5 (by omega), hM 5 (by omega)]
  · rw [show (22 : Reg) = savedReg 6 from rfl, hk 6 (by omega), hM 6 (by omega)]
  · rw [show (23 : Reg) = savedReg 7 from rfl, hk 7 (by omega), hM 7 (by omega)]
  · rw [show (24 : Reg) = savedReg 8 from rfl, hk 8 (by omega), hM 8 (by omega)]
  · rw [show (25 : Reg) = savedReg 9 from rfl, hk 9 (by omega), hM 9 (by omega)]
  · rw [show (26 : Reg) = savedReg 10 from rfl, hk 10 (by omega), hM 10 (by omega)]
  · exact h27

/-- The run when the scratch is too small. -/
theorem runSmall {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.scr < P.nScr) :
    ∃ t evs, runCall base e.cpu 0 evs.length = some (t, evs) ∧ (∀ x ∈ Machine.accesses evs, Q e m a x) ∧
      evs.length ≤ 38 ∧ Machine.calls base evs = [] ∧ Ends e t ∧ t.reg 10 = 1 ∧
      t.mem = writes e.cpu.mem (enterWrites e.cpu) := by
  obtain ⟨A, n, hn, H⟩ := smallRun base a P hp
  obtain ⟨R, QA⟩ := H e m g
  have F := facts g.ent g.adm
  have V := pubv g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finSmall placed seg.auth st.pc P.sp (st.known 2 _ rfl) big spA canR
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := seg.done dT
  have hM : ∀ k, k < 11 → s.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
    intro k hk; rw [st.mem]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by rw [← V.1]; omega) hk
  rw [V.1] at tk tpc t2
  refine ⟨t, evs, by rw [hlen]; exact hrun, fun x hx => ?_, by omega, by rw [hcalls]; rfl, ⟨?_, t2, ?_⟩, t10,
    by rw [tm, st.mem]; rfl⟩
  · rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc] at hx
    rcases List.mem_append.mp hx with h | h
    · exact QA x h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · exact Footprint.ok_fetch _ _
      · simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
        · exact Footprint.ok_fetch _ _
        · apply Footprint.ok_read
          intro i hi hs
          have hi' : i < 8 := hi
          exact absurd (by unfold Machine.stack bound slot; rw [← V.1]; generalize P.sp = sp at big; bv_omega) hs
        · exact Footprint.ok_fetch _ _
        · exact Footprint.ok_fetch _ _
  · rw [tpc, hM 0 (by omega)]; exact aligned_ret _ g.adm.raEven
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) tk hM ?_ ?_
    · rw [tx 8 (by decide) (by decide) (by decide), st.frame 8 rfl]
    · rw [tx 27 (by decide) (by decide) (by decide), st.frame 27 rfl]

end Ssz.RISCV64.ssz_serialize_size
