import SszProofs.ARM64.ssz_deserialize.WriteDispatch

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Memory at either write-pass BL, from the state immediately after zero fill. -/
def writeCallMem (s : State) (M : Arm64.Memory) (variableRoot : Bool) : Arm64.Memory :=
  if variableRoot then (writeHeadMem s M).write64 (S0 s + 112#64) topW
  else ((writeHeadMem s M).write64 (S0 s + 112#64) 0#64).write64
    (S0 s + 136#64) (rZ s + msW s)

theorem callMem_outside {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) (M : Arm64.Memory) (variableRoot : Bool) (p : BitVec 64)
    (hs : ¬stack e p) (hc : ¬Ssz.Layout.Within (a.scratch + 112) 16 p) :
    (writeCallMem e.state M variableRoot).read8 p = M.read8 p := by
  have fg (k : Nat) (hk : k + 8 ≤ 160) : ¬Within (S0 e.state + BitVec.ofNat 64 k) 8 p :=
    fun hw => hs (frame_within A hk hw)
  have c0 : cA e.state + 16#64 = BitVec.ofNat 64 (a.scratch + 112) := by
    rw [cA_add, rS_add A]
  have c1 : cA e.state + 24#64 = BitVec.ofNat 64 (a.scratch + 120) := by
    rw [cA_add, rS_add A]
  have hf := (scr_fit he).1
  have cap := big_size he big
  have cg (k : Nat) (hkr : k + 8 ≤ 128) (hkl : 112 ≤ k) (hf : a.scratch + k + 8 ≤ 2 ^ 64) :
      ¬Within (BitVec.ofNat 64 (a.scratch + k)) 8 p := by
    intro h
    have hw := (within_nat_iff hf p).mp h
    apply hc
    unfold Ssz.Layout.Within at hw ⊢
    omega
  -- The actual context range is part of the caller's scratch allocation.
  unfold writeCallMem
  cases variableRoot <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    unfold writeHeadMem
  all_goals
    repeat first
      | rw [read8_write64_out _ _ _ _ (fg 136 (by decide))]
      | rw [read8_write64_out _ _ _ _ (fg 112 (by decide))]
      | rw [read8_write64_out _ _ _ _ (fg 120 (by decide))]
      | rw [read8_write64_out _ _ _ _ (fg 104 (by decide))]
      | rw [read8_write64_out _ _ _ _ (fg 96 (by decide))]
      | rw [read8_write64_out _ _ _ _ (fg 128 (by decide))]
  all_goals rw [c1, c0,
    read8_write64_out _ _ _ _ (cg 120 (by decide) (by decide) (by omega)),
    read8_write64_out _ _ _ _ (cg 112 (by decide) (by decide) (by omega))]

structure WriteWords (s : State) (M : Arm64.Memory) (variableRoot : Bool) : Prop where
  p : M.read64 (S0 s + 96#64) = rZ s
  b : M.read64 (S0 s + 104#64) = rZ s
  form : M.read64 (S0 s + 112#64) = if variableRoot then topW else 0#64
  scope : M.read64 (S0 s + 120#64) = cnt s
  pos : M.read64 (S0 s + 128#64) = stA s
  next : variableRoot = false → M.read64 (S0 s + 136#64) = rZ s + msW s

theorem callMem_frame (s : State) (M : Arm64.Memory) (variableRoot : Bool) :
    WriteWords s (writeCallMem s M variableRoot) variableRoot := by
  have out (N : Arm64.Memory) (v : BitVec 64) (k j : Nat)
      (apart : k + 8 ≤ j ∨ j + 8 ≤ k) (hk : k < 2 ^ 63) (hj : j < 2 ^ 63) :=
    rd_off N (S0 s) v k j apart hk hj
  cases variableRoot <;>
    simp only [writeCallMem, writeHeadMem, Bool.false_eq_true, ite_false, ite_true] <;> constructor
  all_goals
    first
    | intro hn; contradiction
    | intro _
    | skip
  all_goals
    repeat first
      | rw [read64_write64_same]
      | rw [out _ _ 136 96 (by decide) (by decide) (by decide)]
      | rw [out _ _ 136 104 (by decide) (by decide) (by decide)]
      | rw [out _ _ 136 112 (by decide) (by decide) (by decide)]
      | rw [out _ _ 136 120 (by decide) (by decide) (by decide)]
      | rw [out _ _ 136 128 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 96 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 104 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 120 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 128 (by decide) (by decide) (by decide)]
      | rw [out _ _ 120 96 (by decide) (by decide) (by decide)]
      | rw [out _ _ 120 104 (by decide) (by decide) (by decide)]
      | rw [out _ _ 120 128 (by decide) (by decide) (by decide)]
      | rw [out _ _ 104 96 (by decide) (by decide) (by decide)]
      | rw [out _ _ 104 128 (by decide) (by decide) (by decide)]
      | rw [out _ _ 96 128 (by decide) (by decide) (by decide)]
  all_goals rfl

theorem callMem_ctx {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (M : Arm64.Memory) (variableRoot : Bool) :
    (writeCallMem e.state M variableRoot).read64 (cA e.state + 16#64) = 1#64 ∧
    (writeCallMem e.state M variableRoot).read64 (cA e.state + 24#64) = stA e.state + cnt e.state := by
  have out (N : Arm64.Memory) (v : BitVec 64) (k j : Nat)
      (hk : 96 ≤ k) (hk' : k + 8 ≤ 144) (hj : 96 + j + 8 ≤ 144) :
      (N.write64 (S0 e.state + BitVec.ofNat 64 k) v).read64 (cA e.state + BitVec.ofNat 64 j) =
        N.read64 (cA e.state + BitVec.ofNat 64 j) := by
    rw [cA_add]
    exact read64_write64_sep _ _ _ _ (sepS he A big k (96 + j) hk hk' hj)
  cases variableRoot <;>
    simp only [writeCallMem, writeHeadMem, Bool.false_eq_true, ite_false, ite_true] <;> constructor
  all_goals
    repeat first
      | rw [read64_write64_same]
      | rw [out _ _ 136 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 136 24 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 112 24 (by decide) (by decide) (by decide)]
      | rw [out _ _ 120 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 120 24 (by decide) (by decide) (by decide)]
      | rw [out _ _ 104 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 104 24 (by decide) (by decide) (by decide)]
      | rw [out _ _ 96 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 96 24 (by decide) (by decide) (by decide)]
      | rw [out _ _ 128 16 (by decide) (by decide) (by decide)]
      | rw [out _ _ 128 24 (by decide) (by decide) (by decide)]
      | rw [rd_off _ _ _ 24 16 (by decide) (by decide) (by decide)]

end Ssz.ARM64.ssz_deserialize
