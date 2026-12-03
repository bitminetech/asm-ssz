import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 9 to 16: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step8 : combine e8 e8 = e9 := by decide +kernel

theorem step9 : combine e9 e9 = e10 := by decide +kernel

theorem step10 : combine e10 e10 = e11 := by decide +kernel

theorem step11 : combine e11 e11 = e12 := by decide +kernel

theorem step12 : combine e12 e12 = e13 := by decide +kernel

theorem step13 : combine e13 e13 = e14 := by decide +kernel

theorem step14 : combine e14 e14 = e15 := by decide +kernel

theorem step15 : combine e15 e15 = e16 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
