import SszProofs.RISCV64.ssz_deserialize_size.Sem
import SszProofs.RISCV64.ssz_deserialize_size.Dec

/-! The runs that call the callee for a fixed-size root. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt regsOf regsOf_weaken Away)
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState Verdict deSlot_fixed deSlot_var)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Size bytes are apart from the frame slots. -/
theorem sep_of {sp : Addr} {z : Nat} (hz : z + 8 ≤ 2 ^ 64) (big : 160 ≤ sp.toNat)
    (ns : ∀ j < 8, ¬(0 < (sp - ofN (z + j)).toNat ∧ (sp - ofN (z + j)).toNat ≤ 4384)) :
    ∀ k < 11, ∀ i < 8, 8 ≤ (slot sp k + ofN i - (ofN z + 0)).toNat := by
  intro k hk i hi
  by_contra hc
  apply ns ((slot sp k + ofN i - (ofN z + 0)).toNat) (by omega)
  unfold slot
  generalize hd : (sp - ofN (96 - 8 * k) + ofN i - (ofN z + 0)).toNat = d at *
  have : ofN (z + d) = sp - ofN (96 - 8 * k) + ofN i := by
    rw [← hd]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; bv_omega
  rw [this]; bv_omega

theorem reg_ofN (x : Addr) : x = ofN x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_of x.isLt]

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn : List (Addr × Addr)} {J : Nat}
  {out : CPU} {trace : List Event} {e' : Env}

/-- The final result of a run that called the callee. -/
theorem mkRunOut {A : List Access} {n L1 k nF : Nat} {t : CPU} {AF : List Access} {c' : Nat} {sz : Option Nat}
    (hn : n ≤ L1) (QA : ∀ y ∈ A, Q e m a y) (Qtr : ∀ y ∈ Machine.accesses trace, Q e m a y)
    (seg : Seg base e.cpu.mem e.cpu 0 out 0 (A ++ [Access.fetch (base + ofN J) 4] ++ Machine.accesses trace)
      (n + (1 + trace.length)) ("ssz_decode_value" :: Machine.calls base trace))
    (O : Out base e m a P xn J out trace e') (hnF : nF ≤ k + 13) (D : Done base out t AF nF [])
    (QF : ∀ x ∈ AF, Q e m a x) (E : Ends e t) (hc' : (t.reg 10).toNat = c')
    (hsz : ∀ n, sz = some n → HoldsU64 (fun p => t.mem.read8 p) a.size n)
    (hun : ∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) :
    RunOut base e m a (L1 + 1 + ssz_decode_value.stepsFor 22 + k + 13) c' sz := by
  have D2 := seg.done D
  refine runOut_mk D2 ?_ ?_ ?_ E hc' hsz hun
  · have := O.steps; omega
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | hx
    · exact QA x hx
    · exact Footprint.ok_fetch _ _
    · exact Qtr x hx
    · exact QF x hx
  · intro k hk
    simp only [List.append_nil, List.mem_cons] at hk
    rcases hk with rfl | hk
    · rfl
    · exact O.calls k hk

end

end Ssz.RISCV64.ssz_deserialize_size
