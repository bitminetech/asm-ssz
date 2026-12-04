import SszProofs.X86_64.ssz_hash_tree_root.PubTDef
import SszProofs.X86_64.ssz_subtree_root.PubLeaf

/-! Copy of the agreement lemmas of ssz_subtree_root (PubHash, PubLeafFrame, PubLeaf) with the narrow sets. Generated copy: same proofs, renamed names. -/

namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

variable {a : Args}

/-- Agreement on `RdSn` gives the public numbers. -/
theorem pubNumsT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdSn m₁ a p → m₁ p = m₂ p) : PubNums m₁ m₂ a := by
  have lf : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have rf : a.range + 16 ≤ 2 ^ 64 := ent.2.2.2.2.2.1
  have rg : SameBytes m₁ m₂ a.range 16 :=
    Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) rf
  refine ⟨Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega)),
    ?_, ?_⟩
  · show rangeLo m₂ a.range = rangeLo m₁ a.range
    unfold rangeLo
    exact Frame.u64At_same (fun i hi => rg i (by omega))
  · show rangeDepth m₂ a.range = rangeDepth m₁ a.range
    unfold rangeDepth
    exact Frame.u64At_same (fun i hi => by rw [Nat.add_assoc]; exact rg (8 + i) (by omega))

/-- One hash call of the loops in the two runs. -/
theorem hash_twoT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdSn m₁ a p → m₁ p = m₂ p)
    (j : Nat) (d : Val) (ok : listed st j [call d] = true)
    (tgt0 : BitVec.ofNat 64 (st.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 hash_pair.offset)
    (ir : Instr) (okr : listed st (j + 5) [ir] = true) (irr : Crypto.X86_64.isReturn ir = false) (hj : j + 5 < 0x244)
    (left right : Nat)
    {u₁ u₂ : Cpu} (c₁ : Core e₁ m₁ a u₁) (c₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcAt e₁.link j) (pc₂ : u₂.rip = pcAt e₂.link j)
    (hl₁ : Node m₁ a left) (hr₁ : Node m₁ a right) (hl₂ : Node m₂ a left) (hr₂ : Node m₂ a right)
    (rdi₁ : u₁.regs.get .rdi = nv a.ctx) (rsi₁ : u₁.regs.get .rsi = nv left)
    (rdx₁ : u₁.regs.get .rdx = nv right) (rcx₁ : u₁.regs.get .rcx = nv (hN m₁ a))
    (rdi₂ : u₂.regs.get .rdi = nv a.ctx) (rsi₂ : u₂.regs.get .rsi = nv left)
    (rdx₂ : u₂.regs.get .rdx = nv right) (rcx₂ : u₂.regs.get .rcx = nv (hN m₂ a)) :
    ∃ f₁ f₂, Two e₁ e₂ m₁ m₂ a N₁ N₂ u₁ f₁ u₂ f₂ ∧ HashPost e₁ m₁ a j left right u₁ f₁ ∧
      HashPost e₂ m₂ a j left right u₂ f₂ := by
  have PNT := pubNumsT h₁.entry ag
  obtain ⟨t₁, f₁, -, P₁, X₁, en₁, ad₁, la₁, hst₁, c1, r1, g1, o1, k1, s1⟩ :=
    h₁.hash_call_x j d ok tgt0 ir okr irr hj u₁ c₁ pc₁ left right hl₁ hr₁ rdi₁ rsi₁ rdx₁ rcx₁
  obtain ⟨t₂, f₂, -, P₂, X₂, en₂, ad₂, la₂, hst₂, c2, r2, g2, o2, k2, s2⟩ :=
    h₂.hash_call_x j d ok tgt0 ir okr irr hj u₂ c₂ pc₂ left right hl₂ hr₂ rdi₂ rsi₂ rdx₂ rcx₂
  rw [PNT.hashArgs_eq] at en₂ ad₂
  have spC : SameEnv (cenvC e₁ (call d) u₁ 576) (cenvC e₂ (call d) u₂ 576) :=
    ⟨E.link, by show (X86.step (call d) u₁).regs.get .rsp = (X86.step (call d) u₂).regs.get .rsp
                rw [hst₁, hst₂, E.rsp], rfl⟩
  have cf := h₁.ctxFits
  have agc : ∀ p, Within ((hashArgs m₁ a left right).ctx + 32) 8 p →
      (X86.step (call d) u₁).mem.read p = (X86.step (call d) u₂).mem.read p := by
    intro p hp
    have hp' : Within (a.ctx + 32) 8 p := hp
    unfold Within at hp'
    have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    have hc₂ : a.ctx + 64 ≤ 2 ^ 64 := h₂.ctxFits
    have e1 : (X86.step (call d) u₁).mem.read (addr (a.ctx + (p.toNat - a.ctx))) = m₁ (addr (a.ctx + (p.toNat - a.ctx))) :=
      la₁.ctx _ (by omega)
    have e2 : (X86.step (call d) u₂).mem.read (addr (a.ctx + (p.toNat - a.ctx))) = m₂ (addr (a.ctx + (p.toNat - a.ctx))) :=
      la₂.ctx _ (by omega)
    rw [pe, e1, e2, ← pe]
    exact ag p (Or.inl (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, fun q => by unfold Within at q; omega⟩)))
  have SH := ssz_hash_pair.publicTrace_ctx en₁ en₂ ad₁ ad₂ spC agc X₁ X₂
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have S := call_same_run (s₁ := u₁) (s₂ := u₂) (i₁ := call d) (i₂ := call d) SH spC E rfl rfl
    (h₁.cstackC_sub _ u₁ 576 (by have := h₁.big; omega) hst₁) (h₂.cstackC_sub _ u₂ 576 (by have := h₂.big; omega) hst₂)
    (by simp only [call, accessOf_call]; rw [c₁.rsp, c₂.rsp, sp])
    (by simp only [callName, call]; rw [pc₁, pc₂, E.link])
  have P₂' : SPiece e₂ m₂ a N₂ u₂ f₂ ((u₂.rip, call d) :: t₂) (1 + t₁.length) := by rw [S.2]; exact P₂
  exact ⟨f₁, f₂, ⟨_, _, _, P₁, P₂', S.1⟩, ⟨c1, r1, g1, o1, k1, s1⟩, ⟨c2, r2, g2, o2, k2, s2⟩⟩

end Ssz.X86_64.ssz_subtree_root


namespace Ssz.X86_64.MerkleRec
open Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
open Ssz.Contract.LevelLeaf

theorem leaf_slotAgreeNT {m m' : Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdLn m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem leaf_args_frameNT {m m' : Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdLn m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (leaf_slotAgreeNT he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := he
  refine ⟨hS, levelAt_same ?_, u64At_same ?_⟩
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) (by have := hlf; unfold Fits levelSize at this; omega)
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hif

/-- A leaf result stated at `m'` gives the references computed at `m`. -/
theorem leaf_result_frameNT {m m' m'' : Machine.Bytes} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (RdLn m a) m m')
    (hr : result m' a st m'') :
    let L₀ := L m a
    let walk := if L₀.mode = modePacked then (L₀.walkI, L₀.walkV) else (childLevel (D m a) m L₀ (idx m a)).2
    st = Status.OK ∧ rootAt m'' a.out = leafRoot (D m a) m (valueFuel (D m a)) L₀ (idx m a) ∧
      HoldsU64 m'' (a.level + 64) walk.1 ∧ HoldsU64 m'' (a.level + 72) walk.2 ∧
      (L₀.mode ≠ modePacked → workSize m'' a.work = workSize m' a.work) := by
  have hA := leaf_slotAgreeNT he ha
  obtain ⟨hS, hl, hi⟩ := leaf_args_frameNT he ha
  have hL := he.2.1
  have hk := he.2.2.2.2.2.2.1
  have e1 : leafRoot (D m' a) m' (valueFuel (D m a)) (L m a) (idx m a) =
      leafRoot (D m a) m (valueFuel (D m a)) (L m a) (idx m a) :=
    leafRoot_frame hA hL _ (Nat.le_of_succ_le (valueFuel_ge _)) _ hk
  have e2 : (L m a).mode ≠ modePacked →
      (childLevel (D m' a) m' (L m a) (idx m a)).2 = (childLevel (D m a) m (L m a) (idx m a)).2 := fun hm =>
    congrArg Prod.snd (childLevel_frame hA hL hm hk)
  unfold result at hr
  simp only at hr ⊢
  rw [hl, hi, valueFuel_same hS, e1] at hr
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr
  refine ⟨r1, r2, ?_⟩
  by_cases hm : (L m a).mode = modePacked
  · simp only [hm, if_true] at r3 r4 ⊢; exact ⟨r3, r4, fun h => absurd rfl h⟩
  · simp only [hm, if_false] at r3 r4 ⊢; rw [e2 hm] at r3 r4; exact ⟨r3, r4, fun _ => r5 hm⟩

end Ssz.X86_64.MerkleRec


namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

/-- `L0Agree` covers the shared bytes. -/
theorem l0_pubT {m mc : Bytes} {c d : Nat} (la : L0Agree m mc c d) (hc : c + 64 ≤ 2 ^ 64) :
    AgreeOn (pubSh m c d) m mc := by
  intro p hp
  rcases hp with hp | hp | hp
  · exact la.desc p hp
  · obtain ⟨hp, -⟩ := hp; unfold Within at hp
    have pe : p = addr (c + (p.toNat - c)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    rw [pe]; exact la.ctx _ (by omega)
  · exact la.zero p hp

/-- The two leaf call memories agree on `RdLn`. -/
theorem rdL_agreeT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdSn m₁ a p → m₁ p = m₂ p) {u₁ u₂ : Cpu} {kk : Nat}
    (sx₁ : u₁.mem.readSize .q (fs e₁ 0x20) = nv (lo0 m₁ a + kk))
    (sx₂ : u₂.mem.readSize .q (fs e₂ 0x20) = nv (lo0 m₂ a + kk))
    (lv : ∀ i < 80, u₁.mem.read (addr (a.level + i)) = u₂.mem.read (addr (a.level + i)))
    {mc₁ mc₂ : Bytes} (hs₁ : LeafSetup m₁ mc₁ a (xW e₁) kk) (hs₂ : LeafSetup m₂ mc₂ a (xW e₂) kk)
    (fr₁ : ∀ p : Val, (p.toNat < (e₁.cpu.regs.get .rsp).toNat - 128 ∨ (e₁.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc₁ p = u₁.mem.read p)
    (fr₂ : ∀ p : Val, (p.toNat < (e₂.cpu.regs.get .rsp).toNat - 128 ∨ (e₂.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) →
      mc₂ p = u₂.mem.read p) :
    ∀ p, RdLn mc₁ (leafArgs m₁ a (xW e₁)) p → mc₁ p = mc₂ p := by
  have r1 := h₁.room; have b1 := h₁.big
  have r2 := h₂.room; have b2 := h₂.big
  have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
  have PNT := pubNumsT h₁.entry ag
  have cf := h₁.ctxFits
  have ns₁ : ∀ p, ¬stack e₁ p → mc₁ p = u₁.mem.read p := fun p ns =>
    fr₁ p (by have := (h₁.stack_iff p).not.mp ns; omega)
  have ns₂ : ∀ p, ¬stack e₂ p → mc₂ p = u₂.mem.read p := fun p ns =>
    fr₂ p (by have := (h₂.stack_iff p).not.mp ns; omega)
  have ka₁ := kept_agree h₁.entry hs₁.keep
  have ka₂ := kept_agree h₂.entry hs₂.keep
  -- the entry memories agree on the shared bytes and the span
  have agS : AgreeOn (RdSn m₁ a) m₁ m₂ := fun p hp => (ag p hp).symm
  have hps₁ : pubSh mc₁ a.ctx a.desc = pubSh m₁ a.ctx a.desc := pubSh_frame h₁.entry.1.1 cf (l0_pubT ka₁.1 cf)
  have hps₂ : pubSh m₂ a.ctx a.desc = pubSh m₁ a.ctx a.desc :=
    pubSh_frame h₁.entry.1.1 cf (agS.mono fun p hp => Or.inl hp)
  have A12 : SlotAgree m₁ m₂ a.desc a.node a.slot :=
    ⟨h₁.entry.1.1, h₁.entry.2.1.1, agS.mono fun p hp => Or.inl (Or.inl hp), agS.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩
  have sp₁ := (slot_kept h₁.entry hs₁.keep).slotSame.span
  have sp₂ := (slot_kept h₂.entry hs₂.keep).slotSame.span
  have sp12 := A12.slotSame.span
  intro p hp
  rcases hp with ps | lvp | ix | spn
  · -- the shared bytes
    have ps' : pubSh m₁ a.ctx a.desc p := by rw [← hps₁]; exact ps
    have ps₂ : pubSh m₂ a.ctx a.desc p := by rw [hps₂]; exact ps'
    rw [l0_pubT ka₁.1 cf p ps', l0_pubT ka₂.1 h₂.ctxFits p ps₂]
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
    exact read_of_load (by rw [sx₁, ← fs12, sx₂, PNT.lo]) _ (by omega)
  · -- the slot span
    simp only [leafArgs, Ssz.Contract.LevelLeaf.D] at spn
    rw [sp₁] at spn
    have spn₂ : slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rw [show D m₂ a = descriptorAt m₂ a.desc from rfl, sp12]; exact spn
    rw [ka₁.2 p spn, ka₂.2 p spn₂]
    exact ag p (Or.inr (Or.inr (Or.inr spn)))

end Ssz.X86_64.ssz_subtree_root

