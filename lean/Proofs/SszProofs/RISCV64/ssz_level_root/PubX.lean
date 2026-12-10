import SszProofs.RISCV64.MerkleRecPubX
import SszProofs.RISCV64.ssz_level_root.MixHash

/-! `ssz_level_root` pieces with the access list written out (`extract_witness`): `pre`, `subPath`,
`progPath`, `mix1Run`, `mix2Run`, `movesRun`. -/

namespace Ssz.RISCV64.ssz_level_root

open Ssz.RISCV64.MerkleRec

extract_witness pre as pre_acc
extract_witness subPath as subPath_acc
extract_witness progPath as progPath_acc
extract_witness mix1Run as mix1_acc
extract_witness mix2Run as mix2_acc
extract_witness movesRun as moves_acc

#check @pre_acc
#check @pre_acc_A
#check @subPath_acc
#check @subPath_acc_A
#check @progPath_acc
#check @progPath_acc_A
#check @mix1_acc
#check @mix1_acc_A
#check @mix2_acc
#check @mix2_acc_A
#check @moves_acc
#check @moves_acc_A
#print pre_acc_A
#print subPath_acc_A
#print progPath_acc_A
#print mix1_acc_A
#print mix2_acc_A
#print moves_acc_A

end Ssz.RISCV64.ssz_level_root
