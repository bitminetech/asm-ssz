import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 57 to 64: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step56 : combine e56 e56 = e57 := by decide +kernel

theorem step57 : combine e57 e57 = e58 := by decide +kernel

theorem step58 : combine e58 e58 = e59 := by decide +kernel

theorem step59 : combine e59 e59 = e60 := by decide +kernel

theorem step60 : combine e60 e60 = e61 := by decide +kernel

theorem step61 : combine e61 e61 = e62 := by decide +kernel

theorem step62 : combine e62 e62 = e63 := by decide +kernel

theorem step63 : combine e63 e63 = e64 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
