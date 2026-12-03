import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 1 to 8: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step0 : combine e0 e0 = e1 := by decide +kernel

theorem step1 : combine e1 e1 = e2 := by decide +kernel

theorem step2 : combine e2 e2 = e3 := by decide +kernel

theorem step3 : combine e3 e3 = e4 := by decide +kernel

theorem step4 : combine e4 e4 = e5 := by decide +kernel

theorem step5 : combine e5 e5 = e6 := by decide +kernel

theorem step6 : combine e6 e6 = e7 := by decide +kernel

theorem step7 : combine e7 e7 = e8 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
