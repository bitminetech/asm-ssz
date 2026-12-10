import SszProofs.X86_64.ssz_subtree_root.PubLeafFrame

/-! Agreement of the two `ssz_level_leaf` call memories of `ssz_subtree_root` on `RdL`
(`rdL_agree`): the shared bytes and the slot span keep their entry values (`kept_agree`),
which agree; the first 80 bytes of `level` are equal in the two runs (the loop invariant);
the index word (frame slot 0x20) holds `lo + k` in both runs. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

/-- `L0Agree` covers the shared bytes. -/
theorem l0_pub {m mc : Bytes} {c d : Nat} (la : L0Agree m mc c d) (hc : c + 64 ≤ 2 ^ 64) :
    AgreeOn (pubShared m c d) m mc := by
  intro p hp
  rcases hp with hp | hp | hp
  · exact la.desc p hp
  · obtain ⟨hp, -⟩ := hp
    unfold Within at hp
    have pe : p = addr (c + (p.toNat - c)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    rw [pe]; exact la.ctx _ (by omega)
  · exact la.zero p hp

/-- The slot agreement of a call memory that keeps the entry bytes. -/
theorem slot_kept {m mc : Bytes} (ent : entry m a) (hk : Kept m mc a) : SlotAgree m mc a.desc a.node a.slot :=
  ⟨ent.1.1, ent.2.1.1, (kept_agree ent hk).1.desc, (kept_agree ent hk).2⟩

/-- The two leaf call memories agree on `RdL`. -/
theorem rdL_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p) {u₁ u₂ : Cpu} {kk : Nat}
    (sx₁ : u₁.mem.readSize .q (fs e₁ 0x20) = nv (lo0 m₁ a + kk))
    (sx₂ : u₂.mem.readSize .q (fs e₂ 0x20) = nv (lo0 m₂ a + kk))
    (lv : ∀ i < 80, u₁.mem.read (addr (a.level + i)) = u₂.mem.read (addr (a.level + i)))
    {mc₁ mc₂ : Bytes} (hs₁ : LeafSetup m₁ mc₁ a (xW e₁) kk) (hs₂ : LeafSetup m₂ mc₂ a (xW e₂) kk)
    (fr₁ : ∀ p : Val, (p.toNat < (e₁.cpu.regs.get .rsp).toNat - 128 ∨ (e₁.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc₁ p = u₁.mem.read p)
    (fr₂ : ∀ p : Val, (p.toNat < (e₂.cpu.regs.get .rsp).toNat - 128 ∨ (e₂.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc₂ p = u₂.mem.read p) :
    ∀ p, RdL mc₁ (leafArgs m₁ a (xW e₁)) p → mc₁ p = mc₂ p := by
  have r1 := h₁.room; have b1 := h₁.big
  have r2 := h₂.room; have b2 := h₂.big
  have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
  have PN := pubNums h₁.entry ag
  have cf := h₁.ctxFits
  have ns₁ : ∀ p, ¬stack e₁ p → mc₁ p = u₁.mem.read p := fun p ns =>
    fr₁ p (by have := (h₁.stack_iff p).not.mp ns; omega)
  have ns₂ : ∀ p, ¬stack e₂ p → mc₂ p = u₂.mem.read p := fun p ns =>
    fr₂ p (by have := (h₂.stack_iff p).not.mp ns; omega)
  have ka₁ := kept_agree h₁.entry hs₁.keep
  have ka₂ := kept_agree h₂.entry hs₂.keep
  -- the entry memories agree on the shared bytes and the span
  have agS : AgreeOn (RdS m₁ a) m₁ m₂ := fun p hp => (ag p hp).symm
  have hps₁ : pubShared mc₁ a.ctx a.desc = pubShared m₁ a.ctx a.desc := pubShared_frame h₁.entry.1.1 cf (l0_pub ka₁.1 cf)
  have hps₂ : pubShared m₂ a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame h₁.entry.1.1 cf (agS.mono fun p hp => Or.inl hp)
  have A12 : SlotAgree m₁ m₂ a.desc a.node a.slot :=
    ⟨h₁.entry.1.1, h₁.entry.2.1.1, agS.mono fun p hp => Or.inl (Or.inl hp), agS.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩
  have sp₁ := (slot_kept h₁.entry hs₁.keep).slotSame.span
  have sp₂ := (slot_kept h₂.entry hs₂.keep).slotSame.span
  have sp12 := A12.slotSame.span
  intro p hp
  rcases hp with ps | lvp | ix | spn
  · -- the shared bytes
    have ps' : pubShared m₁ a.ctx a.desc p := by rw [← hps₁]; exact ps
    have ps₂ : pubShared m₂ a.ctx a.desc p := by rw [hps₂]; exact ps'
    rw [l0_pub ka₁.1 cf p ps', l0_pub ka₂.1 h₂.ctxFits p ps₂]
    exact ag p (Or.inl ps')
  · -- the level's first 80 bytes
    have lv' : Within a.level 80 p := lvp
    have lf := h₁.levelFits
    unfold Within at lv'
    have pe : p = addr (a.level + (p.toNat - a.level)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    have n₁ : ¬stack e₁ p := by
      rw [pe]; exact h₁.readable_not_stack (h₁.within_level _ (by omega))
    have n₂ : ¬stack e₂ p := fun s => n₁ ((E.stack p).mpr s)
    rw [ns₁ p n₁, ns₂ p n₂, pe]
    exact lv _ (by omega)
  · -- the index word, frame slot 0x20
    have ix' : Within (xW e₁) 8 p := ix
    unfold Within xW at ix'
    rw [fr₁ p (Or.inr (by omega)), fr₂ p (Or.inr (by omega))]
    have pe : p = fs e₁ 0x20 + BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 120 + 0x20)) := by
      unfold fs; rw [nv_add]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; omega
    have fs12 : fs e₂ 0x20 = fs e₁ 0x20 := by unfold fs; rw [hR]
    rw [pe]
    exact read_of_load (by rw [sx₁, ← fs12, sx₂, PN.lo]) _ (by omega)
  · -- the slot span
    simp only [leafArgs, Ssz.Contract.LevelLeaf.D] at spn
    rw [sp₁] at spn
    have spn₂ : slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rw [show D m₂ a = descriptorAt m₂ a.desc from rfl, sp12]; exact spn
    rw [ka₁.2 p spn, ka₂.2 p spn₂]
    exact ag p (Or.inr (Or.inr (Or.inr spn)))

end Ssz.X86_64.ssz_subtree_root
