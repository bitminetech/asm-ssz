import SszProofs.ARM64.ssz_deserialize_size.Paths3

/-!
`ssz_deserialize_size`: helper facts for the paths through a call of `ssz_decode_value`
(the frame and the ctx words after the call) and the fixed-size path `at89_fix`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup top_measure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem frame_read (A : Adm e m a) {f : State} (cf : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) {k : Nat}
    (hk : k + 8 ≤ 160) : f.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 8 = true := by
  refine canRead_range f.mem (S0 e.state) 160 k 8 hk (fun j hj => ?_)
  apply (cf.keep _).1
  have h := frame_byte A hj
  show (s0 e.state).mem.canRead _ 1 = true
  rw [m0_eq]
  rw [S0_eq']
  exact enter_canRead _ _ _ _ _ (A.stackPerm _ h).1

theorem scr_read (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f : State} (cf : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) {k : Nat} (hk : k + 8 ≤ 144) :
    f.mem.canRead (rS e.state + BitVec.ofNat 64 k) 8 = true := by
  have hf := (scr_fit he).1
  refine canRead_range f.mem (rS e.state) 144 k 8 hk (fun j hj => ?_)
  apply (cf.keep _).1
  show (s0 e.state).mem.canRead _ 1 = true
  rw [m0_eq, rS_add A]
  exact enter_canRead _ _ _ _ _ (A.writePerm _ (scr_w he big (by omega) (by omega))).1

theorem cur_stack (A : Adm e m a) {p : BitVec 64} (h : Ssz.Layout.Within (curN e.state) 16 p) : stack e p := by
  rw [stack_iff A]
  have := curN_eq A
  have := room A
  unfold Ssz.Layout.Within at h
  omega

/-- The ctx.end word after the call, as a number. -/
theorem end_word (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {t f : State} {Mc : Bytes} (hmt : ∀ p, t.mem.read8 p = Mc p)
    (hend : ctxEnd Mc (a.scratch + 96) = startN m a + byteListCount m a.serialized)
    (hk : ∀ p, ¬Ssz.Layout.Within (curN e.state) 16 p → (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) →
      f.mem.read8 p = t.mem.read8 p) :
    (f.mem.read64 (cA e.state + 0x18#64)).toNat = startN m a + byteListCount m a.serialized := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have X : cA e.state + 0x18#64 = BitVec.ofNat 64 (a.scratch + 120) := by
    show rS e.state + (0x060#12 : BitVec 12).zeroExtend 64 + BitVec.ofNat 64 24 = _
    rw [cA_add, rS_add A]
  have cg : f.mem.read64 (BitVec.ofNat 64 (a.scratch + 120)) = t.mem.read64 (BitVec.ofNat 64 (a.scratch + 120)) := by
    apply read64_congr
    intro k hkk
    have hp : ∀ q : BitVec 64, q = BitVec.ofNat 64 (a.scratch + 120) + BitVec.ofNat 64 k →
        Ssz.Layout.Within a.scratch (scratchSize m a.scratch) q := by
      intro q hq
      unfold Ssz.Layout.Within
      rw [hq, ofNat_add64, toNat_ofNat_lt (by omega)]
      omega
    apply hk
    · intro hc
      exact notStack A (Or.inr (Or.inr (hp _ rfl))) (cur_stack A hc)
    · left
      exact notStack A (Or.inr (Or.inr (hp _ rfl)))
  rw [X, cg, read64_u64At Mc t.mem hmt, toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)]
  rw [← hend]
  show u64At Mc (a.scratch + 120) = u64At Mc (a.scratch + 96 + 24)
  rw [Nat.add_assoc]

end

end Ssz.ARM64.ssz_deserialize_size
