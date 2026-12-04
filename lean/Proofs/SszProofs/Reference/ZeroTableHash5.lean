import EthLib.Serialization.Ssz.Merkle.Tree
import SszReference.Reference.ZeroTableBytes

/-! Table entries 41 to 48: each is the SHA-256 node of two copies of the
entry before it. One hash per theorem, checked by the kernel. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz Ssz.Reference.ZeroTableBytes

theorem step40 : combine e40 e40 = e41 := by decide +kernel

theorem step41 : combine e41 e41 = e42 := by decide +kernel

theorem step42 : combine e42 e42 = e43 := by decide +kernel

theorem step43 : combine e43 e43 = e44 := by decide +kernel

theorem step44 : combine e44 e44 = e45 := by decide +kernel

theorem step45 : combine e45 e45 = e46 := by decide +kernel

theorem step46 : combine e46 e46 = e47 := by decide +kernel

theorem step47 : combine e47 e47 = e48 := by decide +kernel

end Ssz.Proofs.Reference.ZeroTable
