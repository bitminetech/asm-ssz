import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 33 to 40: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step32 : combine e32 e32 = e33 := by decide +kernel

theorem step33 : combine e33 e33 = e34 := by decide +kernel

theorem step34 : combine e34 e34 = e35 := by decide +kernel

theorem step35 : combine e35 e35 = e36 := by decide +kernel

theorem step36 : combine e36 e36 = e37 := by decide +kernel

theorem step37 : combine e37 e37 = e38 := by decide +kernel

theorem step38 : combine e38 e38 = e39 := by decide +kernel

theorem step39 : combine e39 e39 = e40 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
