import SszProofs.ARM64.ssz_hash_tree_root.PubAgreeR
import SszProofs.ARM64.MerkleRecPub
import SszProofs.Reference.DescriptorEnd

/-!
**`Ssz.ARM64.ssz_hash_tree_root.publicTrace`**: two runs of `ssz_hash_tree_root` on `machineA`
from entries with the same public state and memories that agree on the readable bytes have
the same reads, writes, calls and step count.

Both runs take the same branch at the size check. The local parts (ENTER, the head, SETUP_CTX,
the work store, the end) have equal events (`Vals`); the call of `ssz_value_level` by its
narrow public trace (`trOf_sameN`, agreement `callV_agree`); the call of `ssz_level_root` by
the two-run induction at the tight bound with the narrow sets (`MerkleRec.jointPub`, agreement
`callR_agree`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.MeasureP Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem callee_args_same {off : BitVec 64} {t₁ t₂ : State} {b₁ b₂ : Nat}
    (h : ∀ k, k < 4 → t₁.readReg64 (x k) = t₂.readReg64 (x k)) (k : Nat) (hk : k < 4) :
    (calleeEnv e₁.base e₁.sha (.bl off) t₁ b₁).state.readReg64 (x k) =
      (calleeEnv e₂.base e₂.sha (.bl off) t₂ b₂).state.readReg64 (x k) := by
  interval_cases k
  · exact (callee_reg _ _ _ t₁ _ 0#5 (by decide)).trans ((h 0 (by decide)).trans (callee_reg _ _ _ t₂ _ 0#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 1#5 (by decide)).trans ((h 1 (by decide)).trans (callee_reg _ _ _ t₂ _ 1#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 2#5 (by decide)).trans ((h 2 (by decide)).trans (callee_reg _ _ _ t₂ _ 2#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 3#5 (by decide)).trans ((h 3 (by decide)).trans (callee_reg _ _ _ t₂ _ 3#5 (by decide)).symm)

variable (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
  (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
  (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (V : Vals e₁ e₂)
  (hfo₁ : a.type + (DD m₁ a).fieldsOffset < 2 ^ 64) (hfo₂ : a.type + (DD m₂ a).fieldsOffset < 2 ^ 64)
  (hs : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
  (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)

include he₁ he₂ A₁ A₂ big₁ big₂ V hfo₁ ag in
/-- The two `ssz_value_level` call memories agree on `PN`. -/
theorem callV_agree :
    ∀ p, ssz_value_level.T.PN (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state)) p → mB e₁ p = mB e₂ p := by
  intro p hp
  rcases hp with (hd | hc) | hsl | hsp'
  · have hd' : descriptorBytes (mB e₁) a.type p := hd
    rw [Ssz.Proofs.Reference.Frame.descriptorBytes_frame he₁.1.1 ((agree_b he₁ A₁ big₁).mono fun p hp => Or.inl hp)] at hd'
    exact mB_readable_same he₁ he₂ A₁ A₂ big₁ big₂ V ag (Or.inl hd')
  · exact mB_region_same he₁ he₂ A₁ A₂ big₁ big₂ V (Or.inl hc)
  · exact mB_slot_same he₁ he₂ A₁ A₂ big₁ big₂ V hsl
  · have F := HashTreeRootCall.facts he₁ (setup_b he₁ A₁ big₁ hfo₁)
    have hni : Ssz.Contract.ValueLevel.nodeIndex (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state)) =
        (descriptorAt m₁ a.type).root := by
      show (descriptorAt (mB e₁) a.type).nodeIndex ((descriptorAt m₁ a.type).nodeAddr (descriptorAt m₁ a.type).root) = _
      rw [Ssz.Proofs.Reference.Frame.nodeIndex_same F.same, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
    have hsr : Ssz.Contract.ValueLevel.slotRef (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state)) =
        Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value := slot_b he₁ A₁ big₁
    have e3 : Ssz.Contract.L0.slotSpan (Ssz.Contract.ValueLevel.D (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state))) (mB e₁)
        (Ssz.Contract.ValueLevel.nodeIndex (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state)))
        (Ssz.Contract.ValueLevel.slotRef (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state))) =
        valueBytes m₁ a.type a.value := by
      rw [hni, hsr]; exact F.span
    rw [e3] at hsp'
    exact mB_readable_same he₁ he₂ A₁ A₂ big₁ big₂ V ag (Or.inr (Or.inl hsp'))


end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two whole runs have the same own events. -/
theorem pair (tight : RootTight) (q : ∀ n, QP n) (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (b8₁ : e₁.base.toNat % 8 = 0) (b8₂ : e₂.base.toNat % 8 = 0)
    (hb : e₁.base = e₂.base) (hs : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    SameEv e₁.sha evs₁ evs₂ := by
  have hfo₁ := Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap he₁
  have hfo₂ := Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap he₂
  have V := vals_two he₁ he₂ A₁ A₂ hsp hb ag
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head_all (ret := ret e₁) he₁ A₁
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head_all (ret := ret e₂) he₂ A₂
  have hEq : enterTrace e₁.base 2256 e₁.state.sp 128 ++ headTr e₁.base e₁.state =
      enterTrace e₂.base 2256 e₂.state.sp 128 ++ headTr e₂.base e₂.state := by
    rw [V.headTr_eq, V.base, ← hsp]
  by_cases sm : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · have sm₂ : scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by
      rw [big_same he₁ ag]; exact sm
    obtain ⟨fn₁, W₁⟩ := small_path_x he₁ A₁ sm c0₁ ho₁
    obtain ⟨fn₂, W₂⟩ := small_path_x he₂ A₂ sm₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    refine SameEv.append (SameEv.of_eq hEq) (SameEv.of_eq ?_)
    rw [V.base, V.S0]
  · have big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch := sm
    have big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by
      rw [big_same he₁ ag]; exact sm
    obtain ⟨t₁, f₁', u2₁, g₁, fn₁, evsV₁, evsR₁, W₁, so₁, vo₁, mo₁, ro₁, entV₁, admV₁, wV₁, entR₁, admR₁, wR₁⟩ :=
      ok_path_x tight he₁ A₁ b8₁ hfo₁ big₁ c0₁ ho₁
    obtain ⟨t₂, f₂', u2₂, g₂, fn₂, evsV₂, evsR₂, W₂, so₂, vo₂, mo₂, ro₂, entV₂, admV₂, wV₂, entR₂, admR₂, wR₂⟩ :=
      ok_path_x tight he₂ A₂ b8₂ hfo₂ big₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    refine SameEv.append (SameEv.of_eq hEq) (SameEv.append (SameEv.of_eq (by rw [V.base, V.S0]))
      (SameEv.append (SameEv.of_eq V.setTr_eq.symm) (SameEv.append ?_ (SameEv.append (SameEv.of_eq V.midTr_eq.symm)
        (SameEv.append ?_ (SameEv.of_eq (by rw [V.base, V.S0])))))))
    · -- the call of `ssz_value_level`
      have ne : t₁.pc + 0xfffffffffffff6e8#64 ≠ e₁.sha := by
        have h : t₁.pc + 0xfffffffffffff6e8#64 = e₁.base + BitVec.ofNat 64 128 := by rw [so₁.pc]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffff6e8#64) t₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffff6e8#64) t₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [so₁.pc, so₂.pc, hb]) (by rw [so₁.sp, so₂.sp, V.S0]) ne) ?_
      have hD := descSame_two he₁ ag
      have hvl : HashTreeRootCall.vlArgs m₂ a (slotN e₂.state) = HashTreeRootCall.vlArgs m₁ a (slotN e₁.state) := by
        unfold HashTreeRootCall.vlArgs
        rw [slotN_same he₁ he₂ A₁ A₂ big₁ big₂ V, hD.root, Ssz.Proofs.Reference.Frame.nodeAddr_same hD]
      rw [hvl] at entV₂ admV₂
      obtain ⟨gf₁, Wr₁, -⟩ := ssz_value_level.run_of entV₁ (ssz_value_level.adm_of admV₁)
      obtain ⟨gf₂, Wr₂, -⟩ := ssz_value_level.run_of entV₂ (ssz_value_level.adm_of admV₂)
      obtain ⟨-, rfl⟩ := wV₁.unique Wr₁.1
      obtain ⟨-, rfl⟩ := wV₂.unique Wr₂.1
      have hmc₁ : (fun p => t₁.mem.read8 p) = mB e₁ := by funext p; rw [so₁.mem, memB_eq]
      have hmc₂ : (fun p => t₂.mem.read8 p) = mB e₂ := by funext p; rw [so₂.mem, memB_eq]
      have hr4 : ∀ k, k < 4 → t₁.readReg64 (x k) = t₂.readReg64 (x k) := by
        intro k hk
        interval_cases k
        · show t₁.readReg64 (.gpr 0#5) = t₂.readReg64 (.gpr 0#5)
          rw [so₁.x0, so₂.x0]; unfold cA; rw [V.rS]
        · show t₁.readReg64 (.gpr 1#5) = t₂.readReg64 (.gpr 1#5)
          rw [so₁.x1, so₂.x1, V.nodeA]
        · show t₁.readReg64 (.gpr 2#5) = t₂.readReg64 (.gpr 2#5)
          rw [so₁.x2, so₂.x2, V.S0]
        · show t₁.readReg64 (.gpr 3#5) = t₂.readReg64 (.gpr 3#5)
          rw [so₁.x3, so₂.x3, V.rS]
      refine SameEv.of_eq (ssz_value_level.T.trOf_sameN entV₁ (ssz_value_level.adm_of admV₁)
        (ssz_value_level.adm_of admV₂) hb (by rw [callee_sp, callee_sp, so₁.sp, so₂.sp, V.S0])
        (fun k hk => callee_args_same hr4 k hk) ?_)
      intro p hp
      have hp' : ssz_value_level.T.PN (mB e₁) (HashTreeRootCall.vlArgs m₁ a (slotN e₁.state)) p := by
        rw [← hmc₁]; exact hp
      exact (congrFun hmc₁ p).trans ((callV_agree he₁ he₂ A₁ A₂ big₁ big₂ V hfo₁ ag p hp').trans (congrFun hmc₂ p).symm)
    · -- the call of `ssz_level_root`
      have ne : u2₁.pc + 0xfffffffffffffb04#64 ≠ e₁.sha := by
        have h : u2₁.pc + 0xfffffffffffffb04#64 = e₁.base + BitVec.ofNat 64 1216 := by rw [mo₁.pc]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffb04#64) u2₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffffb04#64) u2₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [mo₁.pc, mo₂.pc, hb])
          (by rw [mo₁.sp, vo₁.sp, mo₂.sp, vo₂.sp, V.S0]) ne) ?_
      have R₁ : AtR e₁ m₁ a t₁ f₁' u2₁ evsV₁ := ⟨so₁, vo₁, mo₁⟩
      have R₂ : AtR e₂ m₂ a t₂ f₂' u2₂ evsV₂ := ⟨so₂, vo₂, mo₂⟩
      have hD := descSame_two he₁ ag
      have hlv₁ : rootLv (fun p => u2₁.mem.read8 p) (HashTreeRootCall.lrArgs m₁ a) = lvTop m₁ a :=
        levelsOf_agree he₁.1.1 ((setup_r he₁ A₁ big₁ R₁ hfo₁).agree.mono fun p hp => Or.inl hp) _
      have hlv₂ : rootLv (fun p => u2₂.mem.read8 p) (HashTreeRootCall.lrArgs m₂ a) = lvTop m₂ a :=
        levelsOf_agree he₂.1.1 ((setup_r he₂ A₂ big₂ R₂ hfo₂).agree.mono fun p hp => Or.inl hp) _
      have hlvT : lvTop m₂ a = lvTop m₁ a := by
        unfold lvTop; rw [hD.root]
        exact levelsOf_agree he₁.1.1 (fun p hp => (ag p (Or.inl hp)).symm) _
      have hB : tR (rootLv (fun p => u2₂.mem.read8 p) (HashTreeRootCall.lrArgs m₂ a)) =
          tR (rootLv (fun p => u2₁.mem.read8 p) (HashTreeRootCall.lrArgs m₁ a)) := by
        rw [hlv₁, hlv₂, hlvT]
      rw [hB] at admR₂ wR₂
      rw [la_two he₁ ag] at entR₂ admR₂
      have pubR := (q (measure4 (LevelRoot.D (fun p => u2₁.mem.read8 p) (HashTreeRootCall.lrArgs m₁ a))
        (HashTreeRootCall.lrArgs m₁ a).node .root + 1)).1 _ _ entR₁ (Nat.lt_succ_self _)
      exact pubR (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffffb04#64) u2₁ (tR (rootLv (fun p => u2₁.mem.read8 p) (HashTreeRootCall.lrArgs m₁ a))))
        (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffffb04#64) u2₂ (tR (rootLv (fun p => u2₁.mem.read8 p) (HashTreeRootCall.lrArgs m₁ a))))
        (fun p => u2₂.mem.read8 p) g₁ g₂ evsR₁ evsR₂ entR₂ admR₁ admR₂ hb hs
        (by rw [callee_sp, callee_sp, mo₁.sp, vo₁.sp, mo₂.sp, vo₂.sp, V.S0])
        (callR_agree he₁ he₂ A₁ A₂ big₁ big₂ V hfo₁ hfo₂ hb hs hsp ag R₁ R₂) wR₁ wR₂

end

/-- **`ssz_hash_tree_root` on ARM64: public trace.** Two runs on `machineA` from entries with
the same public state and memories that agree on the readable bytes have the same reads,
writes, calls and step count. -/
theorem publicTrace_of (tight : RootTight) (q : ∀ n, QP n) : spec.PublicTrace machineA := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨A₁, b8₁⟩ := adm_of adm₁
  obtain ⟨A₂, b8₂⟩ := adm_of adm₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := pair tight q he₁ he₂ A₁ A₂ b8₁ b8₂ pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p hp (fun h => h)) w₁ w₂
  exact project_same pub h

end Ssz.ARM64.ssz_hash_tree_root
