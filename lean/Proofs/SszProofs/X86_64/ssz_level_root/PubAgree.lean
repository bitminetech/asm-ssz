import SszProofs.X86_64.ssz_level_root.PubMix
import SszProofs.X86_64.ssz_level_root.PubCallS
import SszProofs.X86_64.ssz_level_root.PubCallP
import SszProofs.X86_64.ssz_level_root.PubCallH
import SszProofs.X86_64.ssz_level_root.PubCallA
import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.ssz_active_fields_word.Public
import SszProofs.X86_64.MerkleRec

/-! Agreement of the two runs of `ssz_level_root` at its call memories, and the callee facts of the
`ssz_subtree_root` and `ssz_progressive_root` calls at measure `n`.

- `rdS_agree`, `rdP_agree`: the two call memories agree on the callee's `RdS` or `RdP`: the shared
  bytes, the level and the slot span are not stack bytes and keep their entry values (which agree);
  the `Range` on the stack holds the same words in both runs (`read_of_load`).
- `ctx_agree`: the two `ssz_hash_pair` call memories agree on `ctx.sha`.
- `af_agree`, `af_same`: the two `ssz_active_fields_word` calls agree on the descriptor bytes and
  have equal events (the function reads no `Ctx` byte).
- `sub_ok`, `prog_ok`: the `EqualAt`, bounds and measure of the callees. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference MerkleRec

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A u64 of the descriptor is the same in two memories that agree on the descriptor bytes. -/
theorem u64_agree' {m' : Bytes} (agree : ∀ p, descriptorBytes m a.desc p → m p = m' p) (y : Nat) (lo : a.desc ≤ y)
    (hi : y + 8 ≤ a.desc + (descriptorAt m a.desc).size) : u64At m y = u64At m' y := by
  have l := h.layout.1
  exact ssz_hash_pair.readLE_congr m m' y 8 (fun i hi' => agree _ (by
    unfold descriptorBytes Within
    show a.desc ≤ (nv (y + i)).toNat ∧ (nv (y + i)).toNat < a.desc + (descriptorAt m a.desc).size
    rw [toNat_ofNat_lt (by omega)]; omega))

theorem accTop_agree' {m' : Bytes} (agree : ∀ p, descriptorBytes m a.desc p → m p = m' p) (sp : Val) :
    accTop m a sp = accTop m' a sp := by
  obtain ⟨hl0, hle, hP, hpos⟩ := h.facts
  have l := h.layout
  have nin := h.node_in
  have eL : u64At m (a.node + 8) = u64At m' (a.node + 8) := h.u64_agree' agree _ (by omega) (by omega)
  have eE : u64At m (a.node + 16) = u64At m' (a.node + 16) := h.u64_agree' agree _ (by omega) (by omega)
  have eF : u64At m (a.desc + 24) = u64At m' (a.desc + 24) := h.u64_agree' agree _ (by omega) (by omega)
  have hfa : (descriptorAt m a.desc).fieldAddr (El m a) =
      a.desc + (descriptorAt m a.desc).fieldsOffset + 32 * El m a := by
    unfold Descriptor.fieldAddr fieldStride; rfl
  have hX : (descriptorAt m' a.desc).fieldAddr (El m' a) = (descriptorAt m a.desc).fieldAddr (El m a) := by
    have e1 : (descriptorAt m' a.desc).fieldAddr (El m' a) =
        a.desc + u64At m' (a.desc + 24) + 32 * u64At m' (a.node + 16) := rfl
    have e2 : (descriptorAt m a.desc).fieldAddr (El m a) =
        a.desc + u64At m (a.desc + 24) + 32 * u64At m (a.node + 16) := rfl
    rw [e1, e2, ← eF, ← eE]
  have eLn : Ln m' a = Ln m a := eL.symm
  unfold accTop
  rw [hX, eLn]
  rw [accP_congr m m' a.out (Ln m a) ((descriptorAt m a.desc).fieldAddr (El m a))]
  intro k hk
  exact h.u64_agree' agree _ (by omega) (by omega)

end Setup

/-- Two `ssz_active_fields_word` runs with the same placement, RSP and bound and the same descriptor
bytes have the same reads, writes, callees and step count (as `publicTrace`, which also asks for
agreement on the `Ctx` bytes that the function does not read). -/
theorem same_run {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {f₁ f₂ : Cpu} {r₁ r₂ : Ssz.Contract.Run}
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a) (adm₁ : machine.admissible e₁ m₁ a)
    (adm₂ : machine.admissible e₂ m₂ a) (same : SameEnv e₁ e₂)
    (agree : ∀ p, descriptorBytes m₁ a.desc p → m₁ p = m₂ p) (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) :
    SameRun r₁ r₂ := by
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hr, hb⟩ := same
  obtain ⟨t₁, g₁, run₁, cl₁, -, -, -, acc₁, len₁, -, nc₁, -⟩ := h₁.final
  obtain ⟨t₂, g₂, run₂, cl₂, -, -, -, acc₂, len₂, -, nc₂, -⟩ := h₂.final
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
  have tr := h₁.accTop_agree' agree (e₁.cpu.regs.get .rsp)
  have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
    rw [acc₁, acc₂, tr, hr]
  have hL : u64At m₁ (a.node + 8) = u64At m₂ (a.node + 8) :=
    h₁.u64_agree' agree _ (by have := h₁.node_in; omega) (by have := h₁.node_in; omega)
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [nc₁, nc₂]
  · show t₁'.length = t₂'.length; rw [len₁, len₂]; unfold stepBound; rw [hL]

end Ssz.X86_64.ssz_active_fields_word

namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
  Ssz.Proofs.Reference.CallSite.MeasureP

variable {a : Args}

/-- The two `ssz_subtree_root` call memories agree on `RdS`. -/
theorem rdS_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a)
    {u₁ u₂ : Cpu} (A₁ : AtS e₁ m₁ a u₁ 0x43 (L m₁ a).depth) (A₂ : AtS e₂ m₂ a u₂ 0x43 (L m₂ a).depth) :
    ∀ p, RdS (mcS u₁) (stArgs a (rS e₁)) p → mcS u₁ p = mcS u₂ p := by
  have r1 := h₁.room; have b1 := h₁.big
  have hs := h₁.range_setup u₁ A₁
  have off : ∀ p, RdR m₁ a p → mcS u₁ p = mcS u₂ p := by
    intro p hp
    have ns₁ : ¬stack e₁ p := fun st => (h₁.adm.stackApart p st).2.1 (rdR_readable hp)
    have ns₂ : ¬stack e₂ p := fun st => ns₁ ((E.stack p).mpr st)
    rw [h₁.mc_off u₁ A₁ p ns₁, h₂.mc_off u₂ A₂ p ns₂, ag p hp]
  have hps : pubShared (mcS u₁) a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame h₁.entry.1.1 h₁.ctxFits (hs.agree.mono fun p hp => Or.inl (pubShared_shared hp))
  have hsp := (slotAgree h₁.entry hs.agree).slotSame.span
  intro p hp
  rcases hp with ps | lv | rg | sp
  · rw [show a.ctx = (stArgs a (rS e₁)).ctx from rfl, show a.desc = (stArgs a (rS e₁)).desc from rfl] at hps
    rw [hps] at ps; exact off p (Or.inl ps)
  · exact off p (Or.inr (Or.inl lv))
  · -- the `Range` on the stack
    have rr : rS e₂ = rS e₁ := by unfold rS; rw [E.rsp]
    have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
    simp only [stArgs, Within] at rg
    unfold rS at rg
    rw [h₁.mc_eq u₁ A₁ p (Or.inr (by omega)), h₂.mc_eq u₂ A₂ p (Or.inr (by omega))]
    have sp12 : SP e₂ = SP e₁ := by unfold SP; rw [hR]
    by_cases lo : p.toNat < (e₁.cpu.regs.get .rsp).toNat - 96
    · have pe : p = SP e₁ + BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 104)) := by
        unfold SP; rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.lo, ← sp12, A₂.lo]) _ (by omega)
    · have pe : p = nv ((e₁.cpu.regs.get .rsp).toNat - 96) +
          BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 96)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.depth, ← hR, A₂.depth, hL]) _ (by omega)
  · have e1 : slotSpan (Ssz.Contract.SubtreeRoot.D (mcS u₁) (stArgs a (rS e₁))) (mcS u₁) (stArgs a (rS e₁)).node
        (stArgs a (rS e₁)).slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot := hsp
    rw [e1] at sp
    exact off p (Or.inr (Or.inr sp))

/-- The two `ssz_subtree_root` call memories agree on `RdP`. -/
theorem rdP_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p)     {u₁ u₂ : Cpu} (A₁ : AtS e₁ m₁ a u₁ 0x53 0) (A₂ : AtS e₂ m₂ a u₂ 0x53 0) :
    ∀ p, RdP (mcP u₁) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁)) p → mcP u₁ p = mcP u₂ p := by
  have r1 := h₁.room; have b1 := h₁.big
  have hs := h₁.prog_setup u₁ A₁
  have off : ∀ p, RdR m₁ a p → mcP u₁ p = mcP u₂ p := by
    intro p hp
    have ns₁ : ¬stack e₁ p := fun st => (h₁.adm.stackApart p st).2.1 (rdR_readable hp)
    have ns₂ : ¬stack e₂ p := fun st => ns₁ ((E.stack p).mpr st)
    rw [h₁.mcP_off u₁ A₁ p ns₁, h₂.mcP_off u₂ A₂ p ns₂, ag p hp]
  have hps : pubShared (mcP u₁) a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame h₁.entry.1.1 h₁.ctxFits (hs.agree.mono fun p hp => Or.inl (pubShared_shared hp))
  have hsp := (slotAgree h₁.entry hs.agree).slotSame.span
  intro p hp
  rcases hp with ps | lv | rg | sp
  · rw [show a.ctx = (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁)).ctx from rfl, show a.desc = (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁)).desc from rfl] at hps
    rw [hps] at ps; exact off p (Or.inl ps)
  · exact off p (Or.inr (Or.inl lv))
  · -- the `Range` on the stack
    have rr : rP e₂ = rP e₁ := by unfold rP; rw [E.rsp]
    have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
    simp only [Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs, Within] at rg
    unfold rP at rg
    rw [h₁.mcP_eq u₁ A₁ p (Or.inr (by omega)), h₂.mcP_eq u₂ A₂ p (Or.inr (by omega))]
    have sp12 : SP e₂ = SP e₁ := by unfold SP; rw [hR]
    by_cases lo : p.toNat < (e₁.cpu.regs.get .rsp).toNat - 96
    · have pe : p = SP e₁ + BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 104)) := by
        unfold SP; rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.lo, ← sp12, A₂.lo]) _ (by omega)
    · have pe : p = nv ((e₁.cpu.regs.get .rsp).toNat - 96) +
          BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 96)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.depth, ← hR, A₂.depth]) _ (by omega)
  · have e1 : slotSpan (Ssz.Contract.ProgressiveRoot.D (mcP u₁) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁))) (mcP u₁) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁)).node
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e₁)).slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot := hsp
    rw [e1] at sp
    exact off p (Or.inr (Or.inr sp))

/-- The two `ssz_hash_pair` call memories agree on `ctx.sha`. -/
theorem ctx_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {f₁ v₁ f₂ v₂ : Cpu} {j₁ j₂ : Nat} (c₁ : AtH e₁ m₁ a f₁ j₁ v₁) (c₂ : AtH e₂ m₂ a f₂ j₂ v₂) :
    ∀ p, Within (a.ctx + 32) 8 p → mcH v₁ p = mcH v₂ p := by
  intro p hp
  have cf := h₁.ctxFits
  have s₁ := (h₁.mix_setup c₁ h₁.ctxApart).ctxSame
  have s₂ := (h₂.mix_setup c₂ h₂.ctxApart).ctxSame
  unfold Within at hp
  have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
    apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pe, s₁ _ (by omega), s₂ _ (by omega), ← pe]
  exact ag p (Or.inl (Or.inr (Or.inl ⟨by unfold Within; omega, by unfold Within; omega⟩)))


/-- The two `ssz_active_fields_word` call memories agree on the descriptor bytes. -/
theorem af_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {f₁ v₁ f₂ v₂ : Cpu} (c₁ : AtA e₁ m₁ a f₁ v₁) (c₂ : AtA e₂ m₂ a f₂ v₂) :
    ∀ p, descriptorBytes (mcA v₁) a.desc p → mcA v₁ p = mcA v₂ p := by
  have hv : DescriptorValid m₁ a.desc := h₁.entry.1.1
  have kp₁ : ∀ p, descriptorBytes m₁ a.desc p → mcA v₁ p = m₁ p := by
    intro p hp
    have ns : ¬stack e₁ p := fun st => (h₁.adm.stackApart p st).2.1 (rdR_readable (Or.inl (Or.inl hp)))
    rw [h₁.mcA_off c₁ p ns, c₁.after.keep p ns (h₁.desc_not_writable p hp)]
  have hm : descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc :=
    Frame.descriptorBytes_frame hv (fun p hp => (ag p (Or.inl (Or.inl hp))).symm)
  have kp₂ : ∀ p, descriptorBytes m₂ a.desc p → mcA v₂ p = m₂ p := by
    intro p hp
    have hp₁ : descriptorBytes m₂ a.desc p := hp
    rw [hm] at hp
    have ns : ¬stack e₂ p := fun st => (h₂.adm.stackApart p st).2.1 (rdR_readable (Or.inl (Or.inl hp₁)))
    rw [h₂.mcA_off c₂ p ns, c₂.after.keep p ns (h₂.desc_not_writable p hp₁)]
  have f1 : descriptorBytes (mcA v₁) a.desc = descriptorBytes m₁ a.desc :=
    Frame.descriptorBytes_frame hv (fun p hp => kp₁ p hp)
  intro p hp
  rw [f1] at hp
  rw [kp₁ p hp, ag p (Or.inl (Or.inl hp)), kp₂ p (by rw [hm]; exact hp)]

/-- The callee facts of the `ssz_subtree_root` call at measure `n`. -/
theorem sub_ok (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (D m a) a.node .root < n + 1) (mc : Bytes) (r : Nat)
    (hs : RangeSetup m mc a r) (hnsp : (L m a).depth ≠ depthSpine) :
    LocalCall.EqualAt (withBC Ssz.Contract.SubtreeRoot.spec bSub) .x86_64 stSub (Sub.machineAt bSub) mc (stArgs a r) ∧
    bSub mc (stArgs a r) + 112 ≤ bRoot m a ∧ stSub mc (stArgs a r) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP cst K (rootLv m a) ∧
    Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) ∧
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (Ssz.Contract.SubtreeRoot.D mc (stArgs a r)) (stArgs a r).node .subtree < n ∧
    bSub mc (stArgs a r) = tS (rootLv m a) := by
  obtain ⟨hl1, _⟩ := root_stackT ent
  have hl : 1 ≤ rootLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨entS, _⟩ := subtreeRoot_call ent hs hnsp
  have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
  have lvc : subLv mc (stArgs a r) = rootLv m a := levelsOf_same hD _
  have mu : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (Ssz.Contract.SubtreeRoot.D mc (stArgs a r))
      (stArgs a r).node .subtree < n := by
    have e1 := measure4_same hD a.node .subtree
    have : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc) a.node .root < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_root_sub _ _) (by omega))
  refine ⟨(J n).2.1 mc _ entS mu, ?_, ?_, entS, mu, ?_⟩
  · show tS (subLv mc (stArgs a r)) + 112 ≤ tR (rootLv m a)
    rw [lvc]
    have := stackT_root_sub hl
    omega
  · show Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP cst K (subLv mc (stArgs a r)) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP cst K (rootLv m a)
    rw [lvc]
  · show tS (subLv mc (stArgs a r)) = _
    rw [lvc]

/-- The callee facts of the `ssz_progressive_root` call at measure `n`. -/
theorem prog_ok (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (D m a) a.node .root < n + 1) (mc : Bytes) (r : Nat)
    (hs : ProgSetup m mc a r) (hsp : (L m a).depth = depthSpine) :
    LocalCall.EqualAt (withBC Ssz.Contract.ProgressiveRoot.spec bProg) .x86_64 stProg (Prog.machineAt bProg) mc
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) ∧
    bProg mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) + 112 ≤ bRoot m a ∧
    stProg mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (rootLv m a) ∧
    Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) ∧
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (Ssz.Contract.ProgressiveRoot.D mc
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r))
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r).node .progressive < n ∧
    bProg mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) = tP (rootLv m a) := by
  obtain ⟨hl1, _⟩ := root_stackT ent
  have hl : 1 ≤ rootLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨entP, _⟩ := progressiveRoot_call ent hs hsp
  have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
  have lvc : progLv mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) = rootLv m a := levelsOf_same hD _
  have mu : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (Ssz.Contract.ProgressiveRoot.D mc
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r))
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r).node .progressive < n := by
    have e1 := measure4_same hD a.node .progressive
    have : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc) a.node .root < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_root_prog _ _) (by omega))
  refine ⟨(J n).2.2.1 mc _ entP mu, ?_, ?_, entP, mu, ?_⟩
  · show tP (progLv mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r)) + 112 ≤ tR (rootLv m a)
    rw [lvc]
    have := stackT_root_prog hl
    omega
  · show Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (progLv mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r)) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.progStepsP cst K (rootLv m a)
    rw [lvc]
  · show tP (progLv mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r)) = _
    rw [lvc]

end Ssz.X86_64.ssz_level_root
