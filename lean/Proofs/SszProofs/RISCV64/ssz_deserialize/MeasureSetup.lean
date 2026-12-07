import SszProofs.RISCV64.ssz_deserialize.ContractRun

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference.CallSite.DecodeTop

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable (g : Good base e m a P) (C : CallFacts e m a P)
include g C

theorem measureSetup_fixed (h0 : P.nSsz ≠ 0) :
    TopSetup m (mcOf base e a P (fixN P)) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 (u64At (mcOf base e a P (fixN P)) (slN P + 40)) := by
  have sl := slN_eq g C
  have big := spBig C
  have hs0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rw [nrZ g]; exact h0
  apply setup g C (xn_fix P)
  · rw [(deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs0).1]
    change _ = formPlace
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formF C
  · intro _
    rw [show slN P + 40 = (P.sp - ofN 120).toNat by rw [sl]; bv_omega, w_nextF C, nrM g,
      Nat.mod_eq_of_lt (pub_lt g).2.2.2]

theorem measureSetup_variable (h0 : P.nSsz = 0) :
    TopSetup m (mcOf base e a P (varN P)) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 (u64At (mcOf base e a P (varN P)) (slN P + 40)) := by
  have sl := slN_eq g C
  have big := spBig C
  have hs0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rw [nrZ g]; exact h0
  apply setup g C (xn_var P)
  · rw [(deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs0).1]
    change _ = formTop
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formV C
  · intro hf
    exact False.elim (hf hs0)

omit C in
theorem measureEarlyError (h0 : P.nSsz ≠ 0) (hne : ¬FixGo P) :
    measureWalk m a = .error (refCode P) := by
  have c1 : P.nKind ≠ kindContainer := fun h => hne (Or.inl h)
  have c2 : P.nKind ≠ kindVector := fun h => hne (Or.inr (Or.inl h))
  have c3 : P.bCnt ≠ P.nSsz := fun h => hne (Or.inr (Or.inr h))
  unfold measureWalk deTopWalk
  dsimp only
  rw [nrZ g, nrK g, cntE g, ite_eq_left h0, ite_eq_left ⟨c1, c2, c3⟩]
  rfl

end

end Ssz.RISCV64.ssz_deserialize
