import SszProofs.RISCV64.ssz_build_proof.CallC

/-! `ssz_build_proof`: the call of `ssz_child_level` and the block after it (0xd5c to the jump to
label 31): `s2` := `work + 8`, the child work's size `work.size − 104` at `work + 104`, `s10` :=
`work + 104` (`child_step`), into the state `Cr` of the child level (`nextState`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState nextState)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Reference (valueLevel childLevel)

local notation "ofN" => BitVec.ofNat 64

theorem sub104 (x : Nat) (h : 104 ≤ x) : ofN x + 0xffffffffffffff98 = ofN (x - 104) := by
  rw [show (0xffffffffffffff98 : Addr) = -(ofN 104) from rfl, ← BitVec.sub_eq_add_neg]
  conv_lhs => rw [show x = (x - 104) + 104 by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {q : Nat} {v : CPU}

/-- The nodes are kept where the branch agrees. -/
theorem written_br (ent : entry m a) {M M' : Memory} (hb : 24 + 32 * dD m a ≤ branchSize m a.branch)
    (h : Written m a M acc) (hl : acc.length ≤ dD m a)
    (hs : ∀ p, Within a.branch (branchSize m a.branch) p → M'.read8 p = M.read8 p) : Written m a M' acc := by
  intro k hk
  rw [← h k hk]
  apply Ssz.Proofs.Reference.Frame.rootAt_same
  have hk' : k < dD m a := by omega
  have bF := ent.2.2.2.1.2.2
  unfold Fits at bF
  intro j hj
  exact hs _ (by unfold Within addr nodeAt; rw [toNat_of (by omega)]; omega)

/-- The view after the call of `ssz_child_level`. -/
theorem stN {out : CPU} {c : Nat} (h : AtC b e m a P lv w i s used acc q v) (opc : out.pc = v.pc + 4#64)
    (osaved : ∀ x ∈ calleeSaved, out.reg x = v.reg x) (osp : out.reg 2 = v.reg 2) (h10 : out.reg 10 = ofN c) :
    St Tr e.base out 0xd58 [] (Function.update (viewK m a e lv w used) 10 (some (ofN c))) out := by
  have C := h.cr
  refine ⟨by rw [opc, h.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add], rfl,
    Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v' hx
  by_cases hx10 : x = 10
  · subst hx10
    simp only [Function.update_self, Option.some.injEq] at hx
    rw [← hx]; exact h10
  rw [Function.update_of_ne hx10] at hx
  have := regsOf_weaken (R := fun x => some (out.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)),
      (18, ofN lv), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
      (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN used), (26, ofN w)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some (osp.trans C.r2)⟩,
      ⟨by decide, congrArg some ((osaved 9 (by decide)).trans C.r9)⟩,
      ⟨by decide, congrArg some ((osaved 18 (by decide)).trans C.r18)⟩,
      ⟨by decide, congrArg some ((osaved 19 (by decide)).trans C.r19)⟩,
      ⟨by decide, congrArg some ((osaved 20 (by decide)).trans C.r20)⟩,
      ⟨by decide, congrArg some ((osaved 21 (by decide)).trans C.r21)⟩,
      ⟨by decide, congrArg some ((osaved 22 (by decide)).trans C.r22)⟩,
      ⟨by decide, congrArg some ((osaved 23 (by decide)).trans C.r23)⟩,
      ⟨by decide, congrArg some ((osaved 24 (by decide)).trans C.r24)⟩,
      ⟨by decide, congrArg some ((osaved 25 (by decide)).trans C.r25)⟩,
      ⟨by decide, congrArg some ((osaved 26 (by decide)).trans C.r26)⟩⟩) x v' hx
  simpa using this

/-- The store of the block after the call. -/
def nextW (w ws : Nat) : List (Addr × Addr) := [] ++ [(ofN (w + 104) + 0x0, ofN (ws - 104))]

set_option maxRecDepth 100000 in
theorem rNext (ent : entry m a) (adm : Adm b e m a) (hs : 144 ≤ scr m a) {out : CPU} (au : Auth e.cpu.mem out.mem)
    (hw : a.scratch + 160 ≤ w + 104 ∧ w + 112 ≤ a.scratch + scratchSize m a.scratch) (w8 : w % 8 = 0)
    (ws : 104 ≤ u64At (fun p => out.mem.read8 p) w) :
    ∃ A R, RQ Tr e.base out (Q b e m a) 0xd5c [] (viewK m a e lv w used) 0xbec
      (nextW w (u64At (fun p => out.mem.read8 p) w)) R A 7 ∧
      ∀ x v, viewK m a e (w + 8) (w + 104) used x = some v → R x = some v := by
  obtain ⟨l1, c1, v1, q1'⟩ := ldS ent adm au (x := w) (Or.inl ⟨by omega, by omega⟩) w8 (ad := ofN w + 0x0) (add0 _)
  obtain ⟨s1a, s1c, s1q, -⟩ := stW ent adm hs au (x := w + 104) (Or.inl hw) (by omega) (ad := ofN (w + 104) + 0x0) (add0 _)
  have R : RQ Tr e.base out (Q b e m a) 0xd5c [] (viewK m a e lv w used) _ _ _ _ _ :=
    ((((((q1 hfq (addiRv (base := e.base) (c0 := out) (R := viewK m a e lv w used) at_24c (by imgB) (by decide) rfl (by decide) rfl
      (BitVec.ofNat_add w 8).symm)).trans
    (q1 hfq (addiRv at_250 (by imgB) (by decide) rfl (by decide) rfl
      (show ofN (w + 8) + 0x60 = ofN (w + 104) by rw [show (0x60 : Addr) = ofN 96 from rfl, ← BitVec.ofNat_add])))).trans
    (q2 hfq (load at_254 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (addiRv at_258 (by imgB) (by decide) rfl (by decide) rfl (sub104 _ ws)))).trans
    (q2 hfq (store at_25c (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (mvR at_260 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (jumpR at_262 (by imgB) (by decide) (T := 0xbec) (by decide)))
  exact ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr⟩

end

end Ssz.RISCV64.ssz_build_proof
