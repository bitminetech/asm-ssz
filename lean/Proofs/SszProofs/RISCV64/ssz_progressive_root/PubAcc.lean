import SszProofs.RISCV64.ssz_progressive_root.StepP
import SszProofs.RISCV64.MerkleRecPub3
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! `ssz_progressive_root` blocks with their exact access lists (`extract_lists`), for the two-run
proof: each list is a definition `<name>_A` of the base, `sp` and the arguments. The first loop's
stop run is split by the test `d < 64`. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (SearchInv SearchGo spineLast spineLo)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxHeartbeats 1600000 in
/-- The stop of the first loop, test `d < 64` true. -/
theorem stopLt (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU}
    (hi : SearchInv (cnt m a) lo d k) (hng : ¬ SearchGo (cnt m a) lo d) (h64 : d < 64) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6e0 [] (vS e m a lo d) A 6 := by
  have cl := cnt_lt ent adm
  have hlo : lo < cnt m a := hi.2.2
  have B0 : RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6c4 [] (vS e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (liR at_44 (by imgP) (by decide) (by decide) (by decide)))
  have hc2 : cnt m a - lo ≤ 2 ^ d := by
    unfold SearchGo at hng; omega
  have hsub : (ofN (cnt m a) - ofN lo : Addr) = ofN (cnt m a - lo) := sub_ofN (by omega) cl
  have hp64 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h64
  have B2 := B1.trans (q1 hf' (brF at_48 (by imgP) (by decide) rfl rfl (c := .geu) (vx := ofN d) (vy := ofN 64)
    (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega))))
  have B3 := B2.trans (q1 hf' (subR at_4c (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have B4 := B3.trans (q1 hf' (liR at_50 (by imgP) (by decide) (by decide) (by decide)))
  have B5 := B4.trans (q1 hf' (aluR at_52 (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have s1 : Alu.eval .sll (1 : Addr) (ofN d) = ofN (2 ^ d) := sll_one h64
  have B6 := B5.trans (q1 hf' (brT at_56 (by imgP) (by decide) rfl rfl (c := .geu)
    (vx := Alu.eval .sll (1 : Addr) (ofN d)) (vy := ofN (cnt m a) - ofN lo) (T := 0x6e0)
    (by rw [s1, hsub, tk_geu hp64 (by omega)]; exact decide_eq_true hc2) (by decide)))
  exact ⟨_, RQ.weaken B6 (by unfold vS cv; wkr)⟩

set_option maxHeartbeats 1600000 in
/-- The stop of the first loop, test `d < 64` false. -/
theorem stopGe (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU}
    (hi : SearchInv (cnt m a) lo d k) (h64 : ¬ d < 64) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6e0 [] (vS e m a lo d) A 2 := by
  have hd64 := d_le ent adm hi
  have B0 : RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6c4 [] (vS e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (liR at_44 (by imgP) (by decide) (by decide) (by decide)))
  have B2 := B1.trans (q1 hf' (brT at_48 (by imgP) (by decide) rfl rfl (c := .geu) (vx := ofN d) (vy := ofN 64)
    (T := 0x6e0) (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true (by omega)) (by decide)))
  exact ⟨_, RQ.weaken B2 (by unfold vS cv; wkr)⟩

end

extract_lists pre as pre_x
extract_lists searchIter as searchIter_x
extract_lists stopLt as stopLt_x
extract_lists stopGe as stopGe_x
extract_lists enterS as enterS_x
extract_lists zeroPath as zeroPath_x
extract_lists entryF as entryF_x
extract_lists foldSetup as foldSetup_x
extract_lists hashMoves as hashMoves_x
extract_lists exitRun as exitRun_x
extract_lists nextRun as nextRun_x

end Ssz.RISCV64.ssz_progressive_root
