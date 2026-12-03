import SszProofs.X86_64.ssz_level_root.PubMix
import SszProofs.X86_64.ssz_level_root.PubCallS
import SszProofs.X86_64.ssz_level_root.PubCallH
import SszProofs.X86_64.ssz_level_root.Step

/-! Agreement of the two runs of `ssz_level_root` at its two call memories, and the callee
facts of the `ssz_subtree_root` call at measure `n`.

- `rdS_agree`: the two `ssz_subtree_root` call memories agree on `RdS`: the shared bytes,
  the level and the slot span are not stack bytes and keep their entry values (which agree);
  the `Range` (0, depth) on the stack holds the same words in both runs (`read_of_load`).
- `ctx_agree`: the two `ssz_hash_pair` call memories agree on `ctx.sha`.
- `sub_ok`: the `EqualAt`, bounds and measure of the `ssz_subtree_root` call (as `root_case`). -/

namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference

variable {a : Args}

/-- The two `ssz_subtree_root` call memories agree on `RdS`. -/
theorem rdS_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a)
    {u₁ u₂ : Cpu} (A₁ : AtS e₁ m₁ a u₁) (A₂ : AtS e₂ m₂ a u₂) :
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

/-- The two `ssz_hash_pair` call memories agree on `ctx.sha`. -/
theorem ctx_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {f₁ v₁ f₂ v₂ : Cpu} (c₁ : AtH e₁ m₁ a f₁ v₁) (c₂ : AtH e₂ m₂ a f₂ v₂) :
    ∀ p, Within (a.ctx + 32) 8 p → mcH v₁ p = mcH v₂ p := by
  intro p hp
  have cf := h₁.ctxFits
  have s₁ := (h₁.mix_setup c₁ h₁.ctxApart).ctxSame
  have s₂ := (h₂.mix_setup c₂ h₂.ctxApart).ctxSame
  unfold Within at hp
  have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
    apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pe, s₁ _ (by omega), s₂ _ (by omega), ← pe]
  exact ag p (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))

/-- The callee facts of the `ssz_subtree_root` call at measure `n` (as in `root_case`). -/
theorem sub_ok (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : CallSite.Measure.measure (D m a) a.node .root < n + 1) (mc : Bytes) (r : Nat) (hs : RangeSetup m mc a r) :
    LocalCall.EqualAt (withBC Ssz.Contract.SubtreeRoot.spec bS) .x86_64 sbS (Sub.machineAt bS) mc (stArgs a r) ∧
    bS mc (stArgs a r) + 112 ≤ bR m a ∧ sbS mc (stArgs a r) ≤ subS (lvR m a) ∧
    Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) ∧
    CallSite.Measure.measure (Ssz.Contract.SubtreeRoot.D mc (stArgs a r)) (stArgs a r).node .subtree < n ∧
    bS mc (stArgs a r) = Ssz.Proofs.Reference.CallSite.Bounds.subStack .x86_64 (lvR m a) := by
  obtain ⟨hl1, _⟩ := Ssz.Proofs.Reference.CallSite.Bounds.root_stack .x86_64 ent
  have hl : 1 ≤ lvR m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  have entS := (subtreeRoot_call ent hs).1
  have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
  have lvc : lvS mc (stArgs a r) = lvR m a := levelsOf_same hD _
  have mu : CallSite.Measure.measure (Ssz.Contract.SubtreeRoot.D mc (stArgs a r)) (stArgs a r).node .subtree < n := by
    have e1 := measure_same hD a.node .subtree
    have : CallSite.Measure.measure (descriptorAt m a.desc) a.node .root < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (CallSite.Measure.measure_root_sub _ _) (by omega))
  have stk : bS mc (stArgs a r) + 112 ≤ bR m a := by
    unfold bS bR
    rw [lvc]
    have := CallSite.Bounds.stack_root_sub .x86_64 hl
    simp only [CallSite.Bounds.frameRoot] at this
    omega
  have stp : sbS mc (stArgs a r) ≤ subS (lvR m a) := by
    unfold sbS; rw [lvc]
  refine ⟨(joint n).2.1 mc _ entS mu, stk, stp, entS, mu, by unfold bS; rw [lvc]⟩

end Ssz.X86_64.ssz_level_root
