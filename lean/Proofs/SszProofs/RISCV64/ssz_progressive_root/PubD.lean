import SszProofs.RISCV64.ssz_progressive_root.PubC

/-! `ssz_progressive_root`, one turn of the second loop in both runs (`turn2`): the two sub calls
have the same trace (the callee's public step), the two hash calls have the same trace
(`hash_same`), and the first 80 bytes of `level` stay equal. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Contract.L0 (slotSpan)
open Ssz.Reference (spineLo subtreeWith hashPair)
open Ssz.RISCV64 (localAt routineBase Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree u64At_same)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs hpArgs)

local notation "ofN" => BitVec.ofNat 64

theorem within_ex {X n : Nat} {p : Address} (h : Within X n p) (hf : X + n ≤ 2 ^ 64) :
    ∃ i, i < n ∧ p = addr (X + i) := by
  refine ⟨p.toNat - X, by unfold Within at h; omega, ?_⟩
  unfold addr
  rw [show X + (p.toNat - X) = p.toNat by unfold Within at h; omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem Two.sha (T : Two b e₁ e₂ m₁ m₂ a) : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx := by
  have cF := T.ent₁.1.2.2.1
  unfold Fits at cF
  have hz : SameBytes m₁ m₂ (a.ctx + 32) 8 :=
    sameBytes_of_agree (fun p hp => (T.ag p (Or.inl (Or.inr (Or.inl (by
      have hp' : Within (a.ctx + 32) 8 p := hp
      unfold Within at hp'
      obtain ⟨h, h'⟩ := hp'
      refine ⟨⟨by omega, by omega⟩, fun hh => ?_⟩
      unfold Within at hh
      obtain ⟨h1, h2⟩ := hh
      omega))))).symm) (by omega)
  unfold ctxSha
  exact u64At_same hz

theorem Two.shared (T : Two b e₁ e₂ m₁ m₂ a) :
    descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc ∧ ctxZero m₂ a.ctx = ctxZero m₁ a.ctx ∧
      slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot := by
  have cF := T.ent₁.1.2.2.1
  unfold Fits at cF
  exact shared_same (ctx := a.ctx) T.ent₁.1.1 T.ent₁.2.1.1 cF (fun p hp => T.ag p (Or.inl (Or.inl hp)))
    (fun p hp => T.ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => T.ag p (Or.inr (Or.inr (Or.inr hp))))

/-- The range words of the call memory. -/
theorem range_u64 {lo d : Nat} {s : CPU} (h : AtJ b e₁ m₁ a lo d s) (lo64 : lo < 2 ^ 64) (d64 : d < 2 ^ 64) :
    u64At (fun p => s.mem.read8 p) (sp1 e₁).toNat = lo ∧ u64At (fun p => s.mem.read8 p) ((sp1 e₁).toNat + 8) = d := by
  have e8 : ofN ((sp1 e₁).toNat + 8) = sp1 e₁ + 0x8 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  constructor
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), sp1_v]
    have : s.mem.read64 (sp1 e₁) = ofN lo := by simpa [addZ] using h.w0
    rw [this, toNat_of lo64]
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), e8, h.w8, toNat_of d64]

set_option maxHeartbeats 6400000 in
/-- **One turn in both runs.** -/
theorem turn2 (T : Two b e₁ e₂ m₁ m₂ a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS₁ : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    (eqS₂ : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    (pubS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      PubS bS mc (stArgs a r t))
    {lo d k : Nat} {acc₁ acc₂ : ByteArray} {u₁ u₂ : CPU}
    (h₁ : AtF b e₁ m₁ a lo d k acc₁ u₁) (h₂ : AtF b e₂ m₂ a lo d k acc₂ u₂)
    (hLv : ∀ p, Within a.level 80 p → u₁.mem.read8 p = u₂.mem.read8 p) :
    ∃ v₁ v₂ n cs, Pr e₁ e₂ u₁ u₂ v₁ v₂ n cs ∧
      AtB b e₁ m₁ a lo d (hashPair (subtreeWith (leafF m₁ a) (cnt m₁ a) lo d) acc₁) v₁ ∧
      AtB b e₂ m₂ a lo d (hashPair (subtreeWith (leafF m₂ a) (cnt m₂ a) lo d) acc₂) v₂ ∧
      (∀ p, Within a.level 80 p → v₁.mem.read8 p = v₂.mem.read8 p) := by
  have F₁ := facts T.ent₁ T.adm₁
  have lo64 : lo < 2 ^ 64 := by have := h₁.inv.2.2.1; have := F₁.cntLt; omega
  have d64 : d < 2 ^ 64 := by
    have := Ssz.Reference.level_le_32 F₁.cntLt (show spineLo k < cnt m₁ a by rw [← h₁.inv.2.1]; exact h₁.inv.2.2.1)
    have := h₁.inv.1; omega
  obtain ⟨s₁, o₁, ec₁, tr₁, g₁, hJ₁, hk₁, heb₁, hsp₁, admc₁, entL₁, hag₁, hrun₁, seg₁, hR₁⟩ :=
    afterSubT T.ent₁ T.adm₁ hb hbS eqS₁ h₁
  obtain ⟨s₂, o₂, ec₂, tr₂, g₂, hJ₂, hk₂, heb₂, hsp₂, admc₂, entL₂, hag₂, hrun₂, seg₂, hR₂⟩ :=
    afterSubT T.ent₂ T.adm₂ hb hbS eqS₂ h₂
  have hsp1 : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [T.hSP]
  have hsub : subArgs e₂ a = subArgs e₁ a := by unfold subArgs; rw [hsp1]
  have hB := T.hB
  have A1 : foldSetup_x_A (e := e₂) = foldSetup_x_A (e := e₁) := by simp only [foldSetup_x_A, hsp1, hB]
  rw [A1] at g₂
  -- the call memories agree on what the callee reads
  have agM : ∀ {mm : Bytes} {e : Env} {M : Memory} (ent : entry mm a) (adm : Adm b e mm a) (chg : Chg b e (writable mm a) mm M) {p : Address},
      (descriptorBytes mm a.desc p ∨ ctxRd a.ctx p ∨ Within (ctxZero mm a.ctx) (65 * 32) p ∨
        slotSpan (descriptorAt mm a.desc) mm a.node a.slot p) → mm p = M.read8 p := by
    intro mm e M ent adm chg p hp
    refine (keepR adm chg ?_ ?_).symm
    · rcases hp with hp | hp | hp | hp
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr (Or.inl (by have := hp.1; unfold Within at *; omega)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hp)))
      · exact Or.inr (Or.inr (Or.inr hp))
    · rcases hp with hp | hp | hp | hp
      · exact notW ent (Or.inl hp)
      · exact notW ent (Or.inr (Or.inl (by have := hp.1; unfold Within at *; omega)))
      · exact notW ent (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact notW_span ent hp
  obtain ⟨hdesc, hzero, hspan⟩ := T.shared
  have off : ∀ p, (descriptorBytes m₁ a.desc p ∨ ctxRd a.ctx p ∨ Within (ctxZero m₁ a.ctx) (65 * 32) p ∨
        slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p) → s₁.mem.read8 p = s₂.mem.read8 p := by
    intro p hp
    have hp2 : (descriptorBytes m₂ a.desc p ∨ ctxRd a.ctx p ∨ Within (ctxZero m₂ a.ctx) (65 * 32) p ∨
        slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p) := by rw [hdesc, hzero, hspan]; exact hp
    have e1 := agM T.ent₁ T.adm₁ hJ₁.mem.chg hp
    have e2 := agM T.ent₂ T.adm₂ hJ₂.mem.chg hp2
    have e3 : m₁ p = m₂ p := T.ag p (by
      rcases hp with hp | hp | hp | hp
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr (Or.inl hp))
      · exact Or.inl (Or.inr (Or.inr hp))
      · exact Or.inr (Or.inr (Or.inr hp)))
    rw [← e1, ← e2, e3]
  have cF := T.ent₁.1.2.2.1
  unfold Fits at cF
  have hL₁ : ∀ p, Within a.level 80 p → s₁.mem.read8 p = u₁.mem.read8 p := fun p hp =>
    hk₁ p (rd_notStack T.adm₁ (Or.inr (Or.inl (by have := hp.1; unfold Within levelSize at *; omega))))
  have hL₂ : ∀ p, Within a.level 80 p → s₂.mem.read8 p = u₂.mem.read8 p := fun p hp =>
    hk₂ p (rd_notStack T.adm₂ (Or.inr (Or.inl (by have := hp.1; unfold Within levelSize at *; omega))))
  have r₁ := range_u64 hJ₁ lo64 d64
  have r₂ := range_u64 hJ₂ lo64 d64
  rw [hsp1] at r₂
  have rg : ∀ p, Within (sp1 e₁).toNat 16 p → s₁.mem.read8 p = s₂.mem.read8 p := by
    intro p hp
    have hfit : (sp1 e₁).toNat + 16 ≤ 2 ^ 64 := by have := (sp1 e₁).isLt; have := (sp_facts T.ent₁ T.adm₁ hb).2.2; omega
    obtain ⟨i, hi, rfl⟩ := within_ex hp hfit
    by_cases h8 : i < 8
    · have := sameBytes_of_u64At_eq (m := fun p => s₁.mem.read8 p) (m' := fun p => s₂.mem.read8 p) (a := (sp1 e₁).toNat)
        (r₂.1.trans r₁.1.symm) i h8
      exact this.symm
    · have := sameBytes_of_u64At_eq (m := fun p => s₁.mem.read8 p) (m' := fun p => s₂.mem.read8 p) (a := (sp1 e₁).toNat + 8)
        (r₂.2.trans r₁.2.symm) (i - 8) (by omega)
      rw [show (sp1 e₁).toNat + 8 + (i - 8) = (sp1 e₁).toNat + i by omega] at this
      exact this.symm
  have agS : ∀ p, Ssz.RISCV64.MerkleRec.RdS (fun q => s₁.mem.read8 q) (subArgs e₁ a) p →
      (fun q => s₁.mem.read8 q) p = (fun q => s₂.mem.read8 q) p := by
    intro p hp
    have L0 := l0agree T.ent₁ T.adm₁ hJ₁.mem.chg
    rcases hp with hp | hp | hp | hp
    · -- shared reads of the call memory are those of the entry memory
      have eq := shared_same (ctx := a.ctx) (m₁ := m₁) (m₂ := fun q => s₁.mem.read8 q) T.ent₁.1.1 T.ent₁.2.1.1 cF
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inl hp))
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inr (Or.inl hp)))
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inr (Or.inr (Or.inr hp))))
      obtain ⟨q1, q2, q3⟩ := eq
      show s₁.mem.read8 p = s₂.mem.read8 p
      apply off
      have hp' : pubShared (fun q => s₁.mem.read8 q) a.ctx a.desc p := hp
      unfold pubShared at hp'
      rw [q1, q2] at hp'
      rcases hp' with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
    · exact (hL₁ p hp).trans ((hLv p hp).trans (hL₂ p hp).symm)
    · exact rg p hp
    · have eq := shared_same (ctx := a.ctx) (m₁ := m₁) (m₂ := fun q => s₁.mem.read8 q) T.ent₁.1.1 T.ent₁.2.1.1 cF
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inl hp))
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inr (Or.inl hp)))
        (fun p hp => agM T.ent₁ T.adm₁ hJ₁.mem.chg (Or.inr (Or.inr (Or.inr hp))))
      show s₁.mem.read8 p = s₂.mem.read8 p
      apply off
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [← eq.2.2]; exact hp
  rw [hsub] at admc₂ entL₂
  have T1 := pubS (fun q => s₁.mem.read8 q) _ _ entL₁ hag₁ (fun q => s₂.mem.read8 q) ec₁ ec₂ entL₂ admc₁ admc₂
    (by rw [heb₁, heb₂, hB]) (by rw [hsp₁, hsp₂, hsp1]) agS _ _ _ _ tr₁ tr₂ (by rw [heb₁]; exact hrun₁)
    (by rw [heb₂]; exact hrun₂)
  obtain ⟨⟨Ta, Tc, Tl⟩, Tlv⟩ := T1
  rw [heb₁] at Tc
  -- the hash call
  obtain ⟨t₁, w₁, ech₁, trh₁, hebH₁, hspH₁, admH₁, entH₁, shaH₁, hrunH₁, segH₁, lvH₁, hB₁⟩ :=
    hashStepT T.ent₁ T.adm₁ hb hbh hR₁
  obtain ⟨t₂, w₂, ech₂, trh₂, hebH₂, hspH₂, admH₂, entH₂, shaH₂, hrunH₂, segH₂, lvH₂, hB₂⟩ :=
    hashStepT T.ent₂ T.adm₂ hb hbh hR₂
  rw [hsp1] at hspH₂ entH₂ admH₂
  have HT := ssz_hash_pair.hash_same entH₁ entH₂ admH₁ admH₂ (by rw [hebH₁, hebH₂, hB])
    (by rw [hspH₁, hspH₂]) (by
      change ctxSha (fun p => t₁.mem.read8 p) a.ctx = ctxSha (fun p => t₂.mem.read8 p) a.ctx
      rw [shaH₁, shaH₂, T.sha]) (by rw [hebH₁]; exact hrunH₁) (by rw [hebH₂]; exact hrunH₂)
  obtain ⟨Ha, Hc, Hl⟩ := HT
  rw [hebH₁] at Hc
  have A2 : hashMoves_x_A (e := e₂) = hashMoves_x_A (e := e₁) := by simp only [hashMoves_x_A, hB]
  rw [A2] at segH₂
  have P1 : Pr e₁ e₂ u₁ u₂ s₁ s₂ 7 [] := ⟨_, g₁, g₂⟩
  have P2 := Pr.mk' seg₁ seg₂ (by rw [hJ₁.pc, hJ₂.pc, hB, Ta]) (by rw [Tl])
    (by rw [← hB]; simp only [List.cons.injEq, true_and]; exact Tc)
  have P3 := Pr.mk' segH₁ segH₂ (by rw [hB, Ha]) (by rw [Hl])
    (by rw [← hB]; simp only [List.nil_append, List.cons.injEq, true_and]; exact Hc)
  have PP := (P1.trans P2).trans P3
  refine ⟨w₁, w₂, _, _, PP, hB₁, hB₂, ?_⟩
  · intro p hp
    have := lvH₁ p (by unfold Within at hp ⊢; omega)
    rw [this, lvH₂ p (by unfold Within at hp ⊢; omega)]
    exact Tlv p hp
end

end Ssz.RISCV64.ssz_progressive_root
