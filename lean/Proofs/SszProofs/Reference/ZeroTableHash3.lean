import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 25 to 32: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step24 : combine e24 e24 = e25 := by decide +kernel

theorem step25 : combine e25 e25 = e26 := by decide +kernel

theorem step26 : combine e26 e26 = e27 := by decide +kernel

theorem step27 : combine e27 e27 = e28 := by decide +kernel

theorem step28 : combine e28 e28 = e29 := by decide +kernel

theorem step29 : combine e29 e29 = e30 := by decide +kernel

theorem step30 : combine e30 e30 = e31 := by decide +kernel

theorem step31 : combine e31 e31 = e32 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
