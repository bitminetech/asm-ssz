import SszProofs.RISCV64.ssz_build_proof.Loop

/-! `ssz_build_proof`: from label 30 to label 31 of a pass (`pass30`): TOP_SLOT, the call of
`ssz_value_level`, and the work block (0x194a to 0x195c): `s10` := `scratch + 256`, the work's
size word `scratch.size − 256`, `s9` := 0. The level state is `initState`. -/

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
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState vlArgs initState)

local notation "ofN" => BitVec.ofNat 64

/-- The registers after the call of `ssz_value_level`. -/
def viewA (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN (a.scratch + 160)), (19, ofN a.value),
    (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a))]

/-- The store of the work block. -/
def workW (m : Bytes) (a : Args) : List (Addr × Addr) := [(ofN (a.scratch + 256) + 0x0, ofN (scr m a - 256))]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Once the check passes the scratch has at least 256 + 72 bytes. -/
theorem big_scr2 (hv : DescriptorValid m a.type) (h : ¬scr m a < nScr m a) : 328 ≤ scr m a := by
  have e1 := need_eq hv
  have e2 := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type hv
  have e3 := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.type (descriptorAt m a.type).root hv
    hv.2.2.2.2.2.2.2.1
  unfold Ssz.Reference.subtreeOwnBytes at e3
  unfold scrWork at e2
  omega

/-- The scratch facts in all three spellings. -/
theorem scr_facts (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) :
    328 ≤ scr m a ∧ 328 ≤ u64At m a.scratch ∧ 328 ≤ scratchSize m a.scratch ∧
      a.scratch + scr m a < 2 ^ 64 ∧ a.scratch + u64At m a.scratch < 2 ^ 64 ∧
      a.scratch + scratchSize m a.scratch < 2 ^ 64 := by
  have h1 := big_scr2 ent.1.1 hbig
  have h2 := (facts ent adm).sEnd
  exact ⟨h1, h1, h1, h2, h2, h2⟩

set_option maxRecDepth 100000 in
/-- The work block. -/
theorem workRun (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) {out : CPU}
    (inv : Inv b e m a out.mem) (au : Auth e.cpu.mem out.mem) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x194a [] (viewA m a e) 0x195c (workW m a)
      (viewK m a e (a.scratch + 160) (a.scratch + 256) 0) A 5 := by
  have F := facts ent adm
  have sF := F.sF
  have sA := F.sA
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := scr_facts ent adm hbig
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨l1, c1, v1, q1'⟩ := ldInv adm inv au (rd_scr ent) (W := []) (fun w hw => absurd hw List.not_mem_nil)
    (ad := ofN a.scratch + 0x0) (add0 _)
  have wr : ∀ i < 8, writable m a (ofN (a.scratch + 256) + 0x0 + ofN i) := by
    intro i hi
    right; unfold scratchBytes Within scratchSize
    rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have cw : out.mem.canWrite (ofN (a.scratch + 256) + 0x0) 8 = true := by
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (Ssz.RISCV64.Bytes.canWrite_of_auth au _ _).trans (adm.writePerm _ (wr i hi)).2
  have wq : Q b e m a (.write (ofN (a.scratch + 256) + 0x0) .double) := by
    apply Footprint.ok_write
    intro i hi _ _
    exact wr i hi
  have C0 : RQ Tr e.base out (Q b e m a) 0x194a [] (viewA m a e) 0x194a [] (viewA m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((((C0.trans
    (q1 hf (addiRv at_ca (by imgB) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 256)) (by addrEqH)))).trans
    (q2 hf (load at_ce (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (addiRv at_d2 (by imgB) (by decide) rfl (by decide) rfl (val := ofN (scr m a - 256))
      (ssz_hash_tree_root.sub256 _ (by omega))))).trans
    (q2 hf (store at_d6 (by imgB) (by decide) rfl rfl
      (by rw [add0, toNat_of (by omega)]; omega) cw) wq)).trans
    (q1 hf (liR at_da (by imgB) (by decide) rfl (by decide))))
  exact ⟨_, RQ.congrW (RQ.weaken C (by unfold viewK; wkr)) rfl⟩

/-- A frame word keeps its value across a call. -/
theorem frame_word {Args' : Type} {spec : Ssz.Contract.Spec Args'} {W : Address → Prop} {bc : Nat} {mc : Bytes}
    {ac : Args'} {s out : CPU} (big : 192 ≤ (e.cpu.reg 2).toNat)
    (P : Post spec b e W m 192 bc mc ac s out) (hmc : ∀ p, s.mem.read8 p = mc p) {k : Nat} (hk : k + 8 ≤ 192) :
    out.mem.read64 (sp1 e + ofN k) = s.mem.read64 (sp1 e + ofN k) := by
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  rw [P.fkeep _ (frame_in big (j := k) (n := 8) hk ?_), hmc]
  unfold Within
  rw [sp1_toNat big]
  unfold sp1
  generalize e.cpu.reg 2 = S at big ⊢
  constructor <;> bv_omega

end

end Ssz.RISCV64.ssz_build_proof
