import SszProofs.RISCV64.MerkleRecPubX
import SszProofs.RISCV64.ssz_subtree_root.PubExtract
import SszProofs.RISCV64.ssz_hash_tree_root.Paths
import SszProofs.RISCV64.ssz_hash_tree_root.CallT

/-! `ssz_hash_tree_root` pieces with exact access lists, for the two-run proof. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)

extract_lists pre as pre_acc
extract_lists ctxA as ctxA_acc
extract_lists ctxB as ctxB_acc
extract_lists ctxC as ctxC_acc
extract_lists mid as mid_acc

#check @pre_acc_A
#check @ctxA_acc_A
#check @ctxB_acc_A
#check @ctxC_acc_A
#check @mid_acc_A
#check @pre_acc
#check @mid_acc

end Ssz.RISCV64.ssz_hash_tree_root
