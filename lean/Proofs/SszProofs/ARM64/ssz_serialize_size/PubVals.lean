import SszProofs.ARM64.ssz_serialize_size.PubBase

/-!
`ssz_serialize_size` and `ssz_serialize`, two runs: the values that the head, the setup and
the first call share (`Two`), the call memory `memF` of two runs agreeing on the narrow set
(`memF_agr`), and the agreement of the two first call memories on `EncRdN` (`enc_agree1`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The thirteen written words of the call memory, as a ranges disjunction. -/
def FWg (rS S0 : BitVec 64) (p : BitVec 64) : Prop :=
  Ssz.ARM64.Within (rS + BitVec.ofNat 64 96) 8 p ∨ Ssz.ARM64.Within (rS + BitVec.ofNat 64 104) 8 p ∨
  Ssz.ARM64.Within (rS + BitVec.ofNat 64 112) 8 p ∨ Ssz.ARM64.Within (rS + BitVec.ofNat 64 120) 8 p ∨
  Ssz.ARM64.Within (rS + BitVec.ofNat 64 128) 8 p ∨ Ssz.ARM64.Within (rS + BitVec.ofNat 64 8) 8 p ∨
  Ssz.ARM64.Within (rS + BitVec.ofNat 64 16) 8 p ∨ Ssz.ARM64.Within (rS + BitVec.ofNat 64 24) 8 p ∨
  Ssz.ARM64.Within (rS + BitVec.ofNat 64 136) 8 p ∨ Ssz.ARM64.Within (S0 + BitVec.ofNat 64 96) 8 p ∨
  Ssz.ARM64.Within (S0 + BitVec.ofNat 64 104) 8 p ∨ Ssz.ARM64.Within (S0 + BitVec.ofNat 64 112) 8 p ∨
  Ssz.ARM64.Within (S0 + BitVec.ofNat 64 128) 8 p

/-- The call memory with its parameters exposed. -/
def memG (M : Arm64.Memory) (rS rT nO fO hAv zAv S0v rVv fV : BitVec 64) : Arm64.Memory :=
  ((((((((((((M.write64 (rS + BitVec.ofNat 64 96) (rT + nO)).write64 (rS + BitVec.ofNat 64 104) (rT + fO)).write64
    (rS + BitVec.ofNat 64 112) 0#64).write64 (rS + BitVec.ofNat 64 120) 0#64).write64 (rS + BitVec.ofNat 64 128) hAv).write64
    (rS + BitVec.ofNat 64 8) ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (rS + BitVec.ofNat 64 16)
    ((0x0018#16 : BitVec 16).zeroExtend 64)).write64 (rS + BitVec.ofNat 64 24) ((0x0040#16 : BitVec 16).zeroExtend 64)).write64
    (rS + BitVec.ofNat 64 136) zAv).write64 (S0v + BitVec.ofNat 64 96) rVv).write64 (S0v + BitVec.ofNat 64 104) rVv).write64
    (S0v + BitVec.ofNat 64 112) fV).write64 (S0v + BitVec.ofNat 64 128) 0#64

theorem memF_eq_G (base : BitVec 64) (s : State) :
    memF base s = memG (m0 s) (rS s) (rT s) (nOff s) (fOff s) (hA s) (zA base) (S0 s) (rV s) (formV s) := rfl

theorem memG_agr' {M M' : Arm64.Memory} {G : BitVec 64 → Prop} (h : Agr G M M') (rS rT nO fO hAv zAv S0v rVv fV : BitVec 64) :
    Agr (fun p => G p ∨ FWg rS S0v p) (memG M rS rT nO fO hAv zAv S0v rVv fV) (memG M' rS rT nO fO hAv zAv S0v rVv fV) := by
  unfold memG
  refine Agr.mono (((((((((((((h.write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _) ?_
  intro p hp
  unfold FWg at hp
  rcases hp with hp | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  all_goals tauto

end Ssz.ARM64.ssz_serialize_size
