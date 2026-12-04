import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 49 to 56: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step48 : combine e48 e48 = e49 := by decide +kernel

theorem step49 : combine e49 e49 = e50 := by decide +kernel

theorem step50 : combine e50 e50 = e51 := by decide +kernel

theorem step51 : combine e51 e51 = e52 := by decide +kernel

theorem step52 : combine e52 e52 = e53 := by decide +kernel

theorem step53 : combine e53 e53 = e54 := by decide +kernel

theorem step54 : combine e54 e54 = e55 := by decide +kernel

theorem step55 : combine e55 e55 = e56 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
