import SszProofs.RISCV64.ssz_hash_tree_root.Ctx2

/-! `ssz_hash_tree_root`: TOP_SLOT and the arguments of `ssz_value_level` (0x1668 to the `jal` at
0x1684), and the whole run from the entry to that `jal` (`toCall1`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxRecDepth 100000 in
theorem ctxC (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x1668 (enterWrites e.cpu ++ scrW e.base m a) (viewC2 m a e) 0x1684
      (W1 e m a) (viewJ m a e) A 11 := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have eS := enter_stack (e := e) (by omega) big
  obtain ⟨t0a, t0c, t0q⟩ := st_loc adm hb (k := 0) (by omega) (by omega) (ad := sp1 e + 0x0) rfl
  obtain ⟨t1a, t1c, t1q⟩ := st_loc adm hb (k := 8) (by omega) (by omega) (ad := sp1 e + 0x8) rfl
  obtain ⟨t2a, t2c, t2q⟩ := st_loc adm hb (k := 16) (by omega) (by omega) (ad := sp1 e + 0x10) rfl
  have hW : ∀ w ∈ enterWrites e.cpu ++ scrW e.base m a ++ [(sp1 e + 0x0, ofN a.value)] ++ [(sp1 e + 0x8, ofN a.value)],
      ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((hw | hw) | rfl) | rfl
    · exact Or.inl (eS w hw i hi)
    · exact Or.inr (scrW_in (by omega) e.base w hw i hi)
    · exact Or.inl (slot_stack adm hb (k := 0) (by omega) rfl hi)
    · exact Or.inl (slot_stack adm hb (k := 8) (by omega) rfl hi)
  obtain ⟨l1, c1, v1, q1'⟩ := ldOk adm (rd_node hv (k := 24) (by omega) rfl)
    (desc_away ent adm (by omega) (rd_node hv (k := 24) (by omega) rfl) (node_in hv (k := 24) (by omega) rfl) hW)
    (ad := ofN (nd m a) + 0x18) (by addrEqH)
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x1668 (enterWrites e.cpu ++ scrW e.base m a) (viewC2 m a e) 0x1668
      (enterWrites e.cpu ++ scrW e.base m a) (viewC2 m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((((((((((C0.trans
    (q2 hf (store at_88 (by imgH) (by decide) rfl rfl t0a t0c) t0q)).trans
    (q2 hf (store at_8a (by imgH) (by decide) rfl rfl t1a t1c) t1q)).trans
    (q2 hf (load at_8c (by imgH) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (sltiuR at_90 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (slliR at_94 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_96 (by imgH) (by decide) rfl rfl t2a t2c) t2q)).trans
    (q1 hf (addiRv at_98 (by imgH) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 160)) (by addrEqH)))).trans
    (q1 hf (mvR at_9c (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_9e (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a0 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a2 (by imgH) (by decide) rfl (by decide) rfl)))
  refine ⟨_, RQ.congrW (RQ.weaken C (by unfold viewJ; wkr)) ?_⟩
  (simp only [W1, slotW, fv, nSsz, List.append_assoc, List.cons_append, List.nil_append]) <;> rfl

/-- ENTER to the first call, when the check passes. -/
theorem toCall1 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∃ s A, Seg e.base e.cpu.mem e.cpu 0 s 0 A 55 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      St Tr e.base e.cpu 0x1684 (W1 e m a) (viewJ m a e) s := by
  obtain ⟨A0, R0⟩ := pre ent adm hb
  obtain ⟨A1, R1⟩ := ctxA ent adm hb hbig
  obtain ⟨A2, R2⟩ := ctxB ent adm hb hbig
  obtain ⟨A3, R3⟩ := ctxC ent adm hb hbig
  have R := ((((R0.trans (brBig hbig)).trans R1).trans R2).trans R3)
  obtain ⟨s, g, st⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  exact ⟨s, _, g, R.2, st⟩

end

end Ssz.RISCV64.ssz_hash_tree_root
