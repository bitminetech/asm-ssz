import SszProofs.RISCV64.ssz_hash_tree_root.PubG

/-! **`Ssz.RISCV64.ssz_hash_tree_root.publicTrace`**: two runs of `ssz_hash_tree_root` on `machine`
with the same public entry state and memories that agree on the readable bytes have the same
reads, writes, calls and step count.

Both runs take the same branch at the size check (`scr_same`, `nScr_same`). The local pieces have
equal access lists (`okAcc_same`, `smallAcc_same`: functions of the base, `sp` and the root node
address `nd`). The `ssz_value_level` calls have the same trace by `callV_same` (agreement
`callV_pub`). The `ssz_level_root` calls have the same trace by the two-run induction at the
tight bound over the narrow sets (`PubT.rootPubT`, agreement `callR_pub`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (vlArgs lrArgs)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem okAcc_same (hbase : e₂.base = e₁.base) (hsp : e₂.cpu.reg 2 = e₁.cpu.reg 2) (hnd : nd m₂ a = nd m₁ a)
    {tr₁ tr₂ tr₁' tr₂' : List Event} (h1 : Machine.accesses tr₁' = Machine.accesses tr₁)
    (h2 : Machine.accesses tr₂' = Machine.accesses tr₂) :
    okAcc e₂ m₂ a tr₁' tr₂' = okAcc e₁ m₁ a tr₁ tr₂ := by
  simp only [okAcc, pre_acc_A, ctxA_acc_A, ctxB_acc_A, ctxC_acc_A, mid_acc_A, finAcc, sp1, hbase, hsp, hnd, h1, h2]

theorem smallAcc_same (hbase : e₂.base = e₁.base) (hsp : e₂.cpu.reg 2 = e₁.cpu.reg 2) (hnd : nd m₂ a = nd m₁ a) :
    smallAcc e₂ m₂ a = smallAcc e₁ m₁ a := by
  simp only [smallAcc, pre_acc_A, finAcc, hbase, hsp, hnd]

end

/-- Two finished runs of `ssz_hash_tree_root` at the contract's stack bound, from admissible entries
with the same load base and `sp`, at memories that agree on the readable bytes, have the same
accesses, calls and length. -/
theorem pairT (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (q : ∀ n, QP n) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (adm₁ : Adm bound e₁ m₁ a) (adm₂ : Adm bound e₂ m₂ a) (hbase : e₁.base = e₂.base)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {n₁ n₂ : Nat} {o₁ o₂ : CPU} {t₁ t₂ : List Event}
    (r₁ : runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁)) (r₂ : runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    SameT e₁.base t₁ t₂ := by
  have hb : 128 ≤ bound := by unfold bound; omega
  have hv := ent₁.1.1
  have hnd := nd_same hv ag
  have hsp' : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [hsp]
  by_cases hsm : scr m₁ a < nScr m₁ a
  · have hsm₂ : scr m₂ a < nScr m₂ a := by rw [scr_same ent₁ ag, nScr_same hv ag]; exact hsm
    obtain ⟨tf₁, evs₁, dr₁, da₁, dl₁, dc₁⟩ := runSmallT ent₁ adm₁ hb hsm
    obtain ⟨tf₂, evs₂, dr₂, da₂, dl₂, dc₂⟩ := runSmallT ent₂ adm₂ hb hsm₂
    have u₁ := Ssz.RISCV64.runWith_unique r₁ dr₁
    have u₂ := Ssz.RISCV64.runWith_unique r₂ dr₂
    simp only [Prod.mk.injEq] at u₁ u₂
    obtain ⟨-, rfl⟩ := u₁
    obtain ⟨-, rfl⟩ := u₂
    refine ⟨?_, ?_, ?_⟩
    · show t₁.flatMap (·.1) = t₂.flatMap (·.1)
      rw [da₁, da₂, smallAcc_same hbase.symm hsp.symm hnd]
    · show Machine.calls e₁.base t₁ = Machine.calls e₁.base t₂
      rw [dc₁, hbase, dc₂]
    · rw [dl₁, dl₂]
  · have hsm₂ : ¬scr m₂ a < nScr m₂ a := by rw [scr_same ent₁ ag, nScr_same hv ag]; exact hsm
    obtain ⟨s₁, out₁, t₁', out2₁, tf₁, ec1₁, ec2₁, tra₁, trb₁, h₁, heb1₁, hsp1₁, admc1₁, hE1₁, hrun1₁, heb2₁, hsp2₁,
      admc2₁, hE2₁, hrun2₁, evs₁, dr₁, da₁, dl₁, dc₁⟩ :=
      runOkT rootS progS subS leafS ent₁ adm₁ hb (by unfold bound; omega) (by unfold bound; omega) hsm
    obtain ⟨s₂, out₂, t₂', out2₂, tf₂, ec1₂, ec2₂, tra₂, trb₂, h₂, heb1₂, hsp1₂, admc1₂, hE1₂, hrun1₂, heb2₂, hsp2₂,
      admc2₂, hE2₂, hrun2₂, evs₂, dr₂, da₂, dl₂, dc₂⟩ :=
      runOkT rootS progS subS leafS ent₂ adm₂ hb (by unfold bound; omega) (by unfold bound; omega) hsm₂
    have u₁ := Ssz.RISCV64.runWith_unique r₁ dr₁
    have u₂ := Ssz.RISCV64.runWith_unique r₂ dr₂
    simp only [Prod.mk.injEq] at u₁ u₂
    obtain ⟨-, rfl⟩ := u₁
    obtain ⟨-, rfl⟩ := u₂
    -- the `ssz_value_level` calls
    have hP := callV_pub ent₁ ent₂ adm₁ adm₂ hb hsm hsp ag hE1₁
    rw [vlArgs_same hv ag, hsp'] at hE1₂ admc1₂
    have S1 : SameT ec1₁.base tra₁ tra₂ :=
      callV_same hE1₁ hE1₂ admc1₁ admc1₂ (by rw [heb1₁, heb1₂, hbase]) hP (by rw [heb1₁]; exact hrun1₁)
        (by rw [heb1₂]; exact hrun1₂)
    rw [heb1₁] at S1
    -- the `ssz_level_root` calls
    have M₁ := mem2 ent₁ adm₁ hb hsm h₁
    have dAg2 : AgreeOn (descriptorBytes m₁ a.type) m₁ (mc2 m₁ a out₁) := fun p hp => M₁.readable p (Or.inl hp)
    have hlv : lvR (mc2 m₁ a out₁) (lrArgs m₁ a) ≤ 12 := by
      show levelsOf (descriptorAt (mc2 m₁ a out₁) a.type) (descriptorAt m₁ a.type).root ≤ 12
      rw [levelsOf_agree hv dAg2]; exact levels_le hv
    have PR := (q (muR (mc2 m₁ a out₁) (lrArgs m₁ a) + 1)).1 _ _ (bound - 128)
      hE2₁ (Nat.lt_succ_self _) (by have h12 : lvR (mc2 m₁ a out₁) (lrArgs m₁ a) ≤ 12 := hlv
                                    unfold tR; unfold bound; omega) (by
      show bound - 128 ≤ Ssz.Contract.L0.recursiveStack .riscv64
      have : Ssz.Contract.L0.recursiveStack .riscv64 = 6720 := rfl
      unfold bound; omega)
    rw [lrArgs_same hv ag] at hE2₂ admc2₂
    have S2 : SameT ec2₁.base trb₁ trb₂ :=
      PR (mc2 m₂ a out₂) ec2₁ ec2₂ hE2₂ admc2₁ admc2₂ (by rw [heb2₁, heb2₂, hbase]) (by rw [hsp2₁, hsp2₂, hsp'])
        (callR_pub ent₁ ent₂ adm₁ adm₂ hb hsm hbase ag h₁ h₂) _ _ _ _ trb₁ trb₂ (by rw [heb2₁]; exact hrun2₁)
        (by rw [heb2₂]; exact hrun2₂)
    rw [heb2₁] at S2
    obtain ⟨A1, C1, L1⟩ := S1
    obtain ⟨A2, C2, L2⟩ := S2
    refine ⟨?_, ?_, ?_⟩
    · show t₁.flatMap (·.1) = t₂.flatMap (·.1)
      rw [da₁, da₂, okAcc_same hbase.symm hsp.symm hnd A1.symm A2.symm]
    · show Machine.calls e₁.base t₁ = Machine.calls e₁.base t₂
      rw [dc₁, hbase, dc₂]
      unfold okCalls
      rw [← hbase, C1, C2]
    · rw [dl₁, dl₂]; omega

/-- **`ssz_hash_tree_root` on RISC-V: public trace.** Two runs on `machine` from entries with the same
public state and memories that agree on the readable bytes have the same reads, writes, calls and step
count. -/
theorem publicTrace_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (q : ∀ n, QP n) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have adm₁' : Adm bound e₁ m₁ a := adm₁
  have adm₂' : Adm bound e₂ m₂ a := adm₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  obtain ⟨n₁, t₁, run₁, -, -, rfl⟩ := ex₁
  obtain ⟨n₂, t₂, run₂, -, -, rfl⟩ := ex₂
  obtain ⟨hacc, hcalls, hlen⟩ := pairT rootS progS subS leafS q ent₁ ent₂ adm₁' adm₂' hb hsp (fun p hp => agree p hp (fun h => h)) run₁ run₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base t₁ = Machine.calls e₂.base t₂
    rw [hcalls, hb]
  · exact hlen

/-- The same from the four public steps. -/
theorem publicTraceWith (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (pR : RootPubStep) (pP : ProgPubStep) (pS : SubPubStep) (pL : LeafPubStep) :
    spec.PublicTrace machine :=
  publicTrace_of rootS progS subS leafS (qp_all rootS progS subS leafS pR pP pS pL)

end Ssz.RISCV64.ssz_hash_tree_root
