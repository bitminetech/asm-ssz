import SszProofs.RISCV64.ssz_deserialize.ContractRun
import SszProofs.RISCV64.ssz_deserialize.WritePost

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.SailRun (Placed)
open Ssz.RISCV64.Seg (Done)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)
open Ssz.RISCV64.Bytes (Auth)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000

/-- The final return loads the saved registers and keeps the already proved result memory. -/
theorem finishRestored {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {u : CPU}
    (g : Good base e m a P) (C : CallFacts e m a P)
    (auth : Auth e.cpu.mem u.mem) (pc : u.pc = base + ofN 0x203c) (sp : u.reg 2 = spc P)
    (r8 : u.reg 8 = e.cpu.reg 8) (r27 : u.reg 27 = e.cpu.reg 27)
    (slots : ∀ k, k < 11 → u.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k)) :
    ∃ t, Done base u t (leaveAcc base 0x203c P.sp) 13 [] ∧
      (∀ x ∈ leaveAcc base 0x203c P.sp, Q e m a x) ∧ Ends e t ∧
      t.reg 10 = u.reg 10 ∧ t.mem = u.mem := by
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have big : 160 ≤ P.sp.toNat := by have := C.spR; unfold bound at this; omega
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 4384 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g C]; exact ⟨h1, h2⟩
  have cr : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - ofN j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = s at *; bv_omega)
      (by generalize P.sp = s at *; bv_omega))).1
  obtain ⟨t, tail, tpc, t2, tk, tx, tm⟩ := leaveRun placed auth pc P.sp sp big C.spA cr
  refine ⟨t, tail, ?_, ⟨?_, t2.trans C.sp, ?_⟩, tx 10 (by decide) (by decide), tm⟩
  · intro x hx
    simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
    · exact Footprint.ok_fetch _ _
    · apply Footprint.ok_read
      intro i hi hs
      have hi' : i < 8 := hi
      exact absurd (stkN _ (by unfold slot; generalize P.sp = s at *; bv_omega)
        (by unfold slot; generalize P.sp = s at *; bv_omega)) hs
    · exact Footprint.ok_fetch _ _
    · exact Footprint.ok_fetch _ _
  · rw [tpc, slots 0 (by omega)]
    exact aligned_ret _ adm.raEven
  · have hbig : 96 ≤ (e.cpu.reg 2).toNat := by rw [← C.sp]; omega
    refine saved_regs (M := u.mem) hbig ?_ ?_ (by rw [tx 8 (by decide) (by decide), r8])
      (by rw [tx 27 (by decide) (by decide), r27])
    · intro k hk; rw [← C.sp]; exact tk k hk
    · intro k hk; rw [← C.sp]; exact slots k hk

end Ssz.RISCV64.ssz_deserialize
