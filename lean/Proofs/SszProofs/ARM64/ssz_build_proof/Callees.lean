import SszProofs.ARM64.MerkleRec
import SszProofs.ARM64.MerkleRecPub
import SszProofs.ARM64.MerkleRecMain

/-!
The callee facts `ssz_build_proof` uses under the tight stack bounds of `MerkleRec`
(`subM`, `progM`: stack `tS`, `tP`), taken from `MerkleRec.joint`.
`subTight` and `progTight` are `MerkleRec.sub_tight` and `MerkleRec.prog_tight` (MerkleRecMain).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.Contract

theorem subTight : ∀ e m a, SubtreeRoot.entry m a → subM.admissible e m a → EqualAt subSpec stSub subM e m a :=
  MerkleRec.sub_tight

theorem progTight : ∀ e m a, ProgressiveRoot.entry m a → progM.admissible e m a →
    EqualAt progSpec stProg progM e m a :=
  MerkleRec.prog_tight

end Ssz.ARM64.ssz_build_proof
