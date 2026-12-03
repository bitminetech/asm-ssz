import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 17 to 24: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step16 : combine e16 e16 = e17 := by decide +kernel

theorem step17 : combine e17 e17 = e18 := by decide +kernel

theorem step18 : combine e18 e18 = e19 := by decide +kernel

theorem step19 : combine e19 e19 = e20 := by decide +kernel

theorem step20 : combine e20 e20 = e21 := by decide +kernel

theorem step21 : combine e21 e21 = e22 := by decide +kernel

theorem step22 : combine e22 e22 = e23 := by decide +kernel

theorem step23 : combine e23 e23 = e24 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
