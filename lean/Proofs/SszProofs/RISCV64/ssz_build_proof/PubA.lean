import SszProofs.RISCV64.ssz_subtree_root.PubExtract
import SszProofs.RISCV64.ssz_build_proof.Main

/-! `ssz_build_proof` block lemmas with exact access lists (for the two-run public trace proof). -/

namespace Ssz.RISCV64.ssz_build_proof

open Ssz.RISCV64.PubExtract

extract_lists pre as pre_acc
extract_lists ldC as ldC_acc
extract_lists ctxA as ctxA_acc
extract_lists ctxB as ctxB_acc
extract_lists toCheck as toCheck_acc
extract_lists slotRun as slotRun_acc
extract_lists workRun as workRun_acc
extract_lists toL30 as toL30_acc
extract_lists pathZero as pathZero_acc
extract_lists pathOne as pathOne_acc
extract_lists pathSmall as pathSmall_acc
extract_lists r36exit as r36exit_acc
extract_lists r38packed as r38packed_acc
extract_lists r38q as r38q_acc
extract_lists r38gap as r38gap_acc
extract_lists r38child as r38child_acc
extract_lists r31mix as r31mix_acc
extract_lists r31tree as r31tree_acc
extract_lists r31m as r31m_acc
extract_lists mixL0 as mixL0_acc
extract_lists mixL1 as mixL1_acc
extract_lists rNext as rNext_acc
extract_lists mixMix as mixMix_acc
extract_lists mixR0 as mixR0_acc
extract_lists mixR1 as mixR1_acc
extract_lists r70next as r70next_acc
extract_lists r70 as r70_acc
extract_lists r35 as r35_acc
extract_lists rTurn1n as rTurn1n_acc
extract_lists rTurn1c as rTurn1c_acc
extract_lists r35a as r35a_acc
extract_lists r37 as r37_acc
extract_lists mixR1p as mixR1p_acc
extract_lists spLoad as spLoad_acc
extract_lists spPast as spPast_acc
extract_lists spGo as spGo_acc
extract_lists rTurn as rTurn_acc
extract_lists seg70_ok as seg70_ok_acc
extract_lists seg70_small as seg70_small_acc
extract_lists seg70_next as seg70_next_acc

end Ssz.RISCV64.ssz_build_proof
