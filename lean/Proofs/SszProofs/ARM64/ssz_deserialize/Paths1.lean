import SszProofs.ARM64.ssz_deserialize.Close2
import SszProofs.ARM64.ssz_deserialize.Res

/-!
`ssz_deserialize`: pieces of a run with `Good` events (`GPc`), the state at label 89
against the reference (`At89C`), and the way there through a call of `ssz_decode_value`:
`after_call` (both roots) from the callee's verdict.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup Verdict top_measure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A piece of a run with `Good` events. -/
def GPc (e : Env) (m : Bytes) (a : Args) (ret : BitVec 64) (n : Nat) (u t : State) : Prop :=
  ∃ L, Seg e.base e.sha ret u t L ∧ L.length ≤ n ∧ GoodH e m a L

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

theorem GPc.trans {n k : Nat} {u t v : State} (h1 : GPc e m a ret n u t) (h2 : GPc e m a ret k t v) :
    GPc e m a ret (n + k) u v := by
  obtain ⟨L1, s1, l1, g1⟩ := h1
  obtain ⟨L2, s2, l2, g2⟩ := h2
  exact ⟨L1 ++ L2, s1.trans s2, by rw [List.length_append]; omega, g1.append g2⟩

theorem GPc.mono {n k : Nat} {u t : State} (h : GPc e m a ret n u t) (hk : n ≤ k) : GPc e m a ret k u t := by
  obtain ⟨L, s, l, g⟩ := h
  exact ⟨L, s, by omega, g⟩

theorem GPc.of_pc {n : Nat} {u t : State} (h : Pc e.base e.sha ret (OK e m a) n u t) : GPc e m a ret n u t :=
  good_of_pc h

/-- The state at label 89 (8056) against the reference: X0 is the status of DE_TOP's walk
and, on acceptance, X26 the size. -/
structure At89C (e : Env) (m : Bytes) (a : Args) (t : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 8056
  x22 : t.readReg64 (.gpr 22#5) = rZ e.state
  x19 : t.readReg64 (.gpr 19#5) = cA e.state
  x20 : t.readReg64 (.gpr 20#5) = nodeA e.state
  x21 : t.readReg64 (.gpr 21#5) = rB e.state
  kept : ∀ p, ¬scratchBytes m a.scratch p → ¬stack e p → t.mem.read8 p = m p
  fromSetup : ∀ p, ¬stack e p → t.mem.read8 p = mF e p
  verdict : match deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) with
    | .ok r => t.readReg64 (.gpr 0#5) = 0#64 ∧ t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 r.2 ∧ r.2 < 2 ^ 64
    | .error c => (t.readReg64 (.gpr 0#5)).toNat = c ∧ t.readReg64 (.gpr 0#5) ≠ 0#64

theorem ofNat_ne_zero {c : Nat} (h0 : c ≠ 0) (hc : c < 2 ^ 64) : BitVec.ofNat 64 c ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat_lt hc] at this
  exact h0 this

theorem x0_ne {v : BitVec 64} (h : v ≠ 0#64) : v.toNat ≠ 0 := by
  intro h'; apply h; exact BitVec.eq_of_toNat_eq (by rw [h']; rfl)

end

end Ssz.ARM64.ssz_deserialize
