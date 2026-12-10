import SszProofs.X86_64.ssz_child_level.Public
import SszProofs.X86_64.MerkleRecPub3

/-! A narrower `publicTrace` of `ssz_child_level` (`publicTraceN`), for its call in
`ssz_level_leaf`: the trace is the same for two memories that agree only on `RdC` (the
descriptor, the `Ctx`, the zero roots, the first 80 bytes of `level`, `index` and the slot
span), not on the `sha` ByteList nor on bytes 80 to 96 of `level`; only the placement, the
entry RSP and the stack bound must agree (`SameEnv`). Same proof as `publicTrace`; the
reference frame lemmas only read these bytes. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem shared_nodeN (j : Nat) (hj : j < (D m a).nodesCount) (k : Nat) (hk : k < 72) :
    MerkleRec.pubShared m a.ctx a.desc (BitVec.ofNat 64 ((D m a).nodeAddr j + k)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact Or.inl (within_of (by rw [← e]; exact l) (by omega) (by omega))

theorem shared_ctxN (k : Nat) (hk : k < 24) : MerkleRec.pubShared m a.ctx a.desc (BitVec.ofNat 64 (a.ctx + k)) := by
  have f : a.ctx + 64 ≤ 2 ^ 64 := h.ctxFits
  have tn : (BitVec.ofNat 64 (a.ctx + k)).toNat = a.ctx + k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact Or.inr (Or.inl ⟨within_of (by omega) (by omega) (by omega), fun w => by obtain ⟨w1, w2⟩ := w; omega⟩)

/-- `trTop_agreeS` with agreement only on the descriptor, the `Ctx` and the zero roots. -/
theorem trTop_agreeN {m' : Bytes} (agree : ∀ p, MerkleRec.pubShared m a.ctx a.desc p → m p = m' p)
    (eP : u64At m a.slot = u64At m' a.slot) (eF : u64At m (a.slot + 16) = u64At m' (a.slot + 16)) (sp : Val) :
    trTop (u64At m) a.ctx a.node a.slot a.level sp = trTop (u64At m') a.ctx a.node a.slot a.level sp := by
  have hn := h.node_index
  have nd : ∀ k, k + 8 ≤ 72 → u64At m (a.node + k) = u64At m' (a.node + k) := fun k hk =>
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
      rw [hn.2, Nat.add_assoc]; exact h.shared_nodeN _ hn.1 _ (by omega)))
  have eK : u64At m a.node = u64At m' a.node := by simpa using nd 0 (by decide)
  have eC := nd 56 (by decide)
  have eS := nd 24 (by decide)
  have eE := nd 16 (by decide)
  have eX : u64At m a.ctx = u64At m' a.ctx :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (h.shared_ctxN j (by omega)))
  have eX8 : u64At m (a.ctx + 8) = u64At m' (a.ctx + 8) :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
      rw [Nat.add_assoc]; exact h.shared_ctxN (8 + j) (by omega)))
  have e8 := nd 8 (by decide)
  have tl : trL40 (u64At m) a.level a.node a.ctx sp = trL40 (u64At m') a.level a.node a.ctx sp := by
    simp only [trL40, flagsN, eC, e8, eE, eX8]
  by_cases k78 : K m a = 7 ∨ K m a = 8
  · have ef := h.elem_facts k78
    have en : ∀ k, k + 8 ≤ 72 → u64At m ((D m a).nodeAddr (u64At m (a.node + 16)) + k) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16)) + k) := fun k hk =>
      ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
        rw [Nat.add_assoc]; exact h.shared_nodeN _ ef.1 _ (by omega)))
    have e24 := en 24 (by decide)
    have e0 : u64At m ((D m a).nodeAddr (u64At m (a.node + 16))) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16))) := by simpa using en 0 (by decide)
    rw [← ef.2] at e24 e0
    have t30 : tr30 (u64At m) a.level (u64At m (a.node + 16) * 72 + u64At m a.ctx) sp =
        tr30 (u64At m') a.level (u64At m' (a.node + 16) * 72 + u64At m' a.ctx) sp := by
      rw [tr30_congr _ _ _ _ _ e24 e0, eE, eX]
    apply trTop_congr _ _ _ _ _ _ _ eF eP eK eC eS _ tl (fun _ => t30)
    unfold trPart; rw [tl, t30, eK]
  · have kk : ∀ x : Nat, x = u64At m a.node → x ≠ 7 ∧ x ≠ 8 := fun x hx => by
      subst hx; exact ⟨fun c => k78 (Or.inl c), fun c => k78 (Or.inr c)⟩
    have k7 := (kk _ rfl).1
    by_cases kp : K m a = 4 ∨ K m a = 6 ∨ K m a = 9
    · have k' : u64At m' a.node = 4 ∨ u64At m' a.node = 6 ∨ u64At m' a.node = 9 := by rw [← eK]; exact kp
      apply trTop_congr _ _ _ _ _ _ _ eF eP eK eC eS _ tl (fun c => absurd c k7)
      unfold trPart; rw [eK]
      rcases k' with k | k | k <;> simp [k, tl]
    · have hF : F m a = 0 := by
        by_contra hF
        by_cases k9 : K m a = 9
        · exact kp (Or.inr (Or.inr k9))
        · have := ((h.slot_nested hF).2.2.2 k9).2; omega
      have hS : u64At m (a.node + 24) ≠ 0 := by
        intro hS
        have := (h.slot_place_part hF hS).2.2; omega
      have k9 : u64At m a.node ≠ 9 := fun c => kp (Or.inr (Or.inr c))
      have hF' : u64At m' (a.slot + 16) = 0 := by rw [← eF]; exact hF
      have hS' : u64At m' (a.node + 24) ≠ 0 := by rw [← eS]; exact hS
      have k9' : u64At m' a.node ≠ 9 := by rw [← eK]; exact k9
      have k7' : u64At m' a.node ≠ 7 := by rw [← eK]; exact k7
      have hF0 : u64At m (a.slot + 16) = 0 := hF
      unfold trTop trTail
      simp only [hF0, hF', hS, hS', k9, k9', k7, k7', ne_eq, not_true_eq_false, if_false, eC, eP]

end Setup

end Ssz.X86_64.ssz_value_level

namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The bytes the trace of `ssz_child_level` depends on. -/
def RdC (m : Bytes) (a : Args) (p : Address) : Prop :=
  MerkleRec.pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.index 8 p ∨
    slotSpan (D m a) m a.node a.slot p

theorem slotAgreeN {m m' : Bytes} {a : Args} (he : entry m a) (ha : Frame.AgreeOn (RdC m a) m m') :
    Frame.SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem args_frameN {m m' : Bytes} {a : Args} (he : entry m a) (ha : Frame.AgreeOn (RdC m a) m m') :
    Frame.DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (slotAgreeN he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := he
  refine ⟨hS, Frame.levelAt_same ?_, Frame.u64At_same ?_⟩
  · exact Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) (by unfold Fits levelSize at hlf; omega)
  · exact Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hif

/-- The mode path's accesses and length are the same in a memory that agrees on the readable bytes. -/
theorem mode_frameN {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (ha : Frame.AgreeOn (RdC m₁ a) m₁ m₂) (S : Val) :
    accMode S m₂ a = accMode S m₁ a ∧ nMode m₂ a = nMode m₁ a := by
  obtain ⟨hD, hL, hi⟩ := args_frameN he ha
  have hA := slotAgreeN he ha
  have hk : idx m₁ a < (L m₁ a).count := he.2.2.2.2.2.2.2.1
  unfold accMode nMode
  rw [hL, hi]
  by_cases f : (L m₁ a).mode = modeFixed
  · simp only [f, if_true, and_self]
  · by_cases v : (L m₁ a).mode = modeVariable
    · simp only [f, v, if_true, if_false, and_true]
      unfold accVar
      rw [accLoop_congr _ (fun j => walkFrom m₁ j (L m₁ a).b) _ _ (fun j _ h2 => ?_)]
      have : j < (L m₁ a).count := by unfold varI0 at h2; split at h2 <;> omega
      exact Frame.walk_frame_level hA he.2.1 v j (by omega)
    · simp only [f, v, if_false, and_true]
      have fk : fieldK m₂ a = fieldK m₁ a := by unfold fieldK; rw [hD.node, hi]
      rw [fk, Frame.nodeAddr_same hD, Frame.fieldAddr_same hD]


theorem slotP_frameN {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (ha : Frame.AgreeOn (RdC m₁ a) m₁ m₂) : cs m₂ a = cs m₁ a := by
  obtain ⟨-, hL, hi⟩ := args_frameN h₁.entry ha
  show ChildSlot.childSlot (descriptorAt m₂ a.desc) m₂ (L m₂ a) (idx m₂ a) =
    ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a)
  rw [hL, hi]
  exact Frame.childSlot_frame (slotAgreeN h₁.entry ha) h₁.entry.2.1 h₁.hk

/-- The callee's access list and length are the same in the two runs. -/
theorem callee_sameN {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (ha : Frame.AgreeOn (RdC m₁ a) m₁ m₂) (hr : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    {s₁ s₂ : Cpu} (c₁ : AtCall e₁ m₁ a s₁) (c₂ : AtCall e₂ m₂ a s₂) :
    calleeTr (fun p => (X86.step callI s₁).mem.read p) (cargs e₁ m₁ a) (nv ((e₁.cpu.regs.get .rsp).toNat - 96)) =
      calleeTr (fun p => (X86.step callI s₂).mem.read p) (cargs e₂ m₂ a) (nv ((e₂.cpu.regs.get .rsp).toNat - 96)) := by
  have hcs := slotP_frameN h₁ h₂ ha
  obtain ⟨hD, -, -⟩ := args_frameN h₁.entry ha
  have hb : cargs e₂ m₂ a = cargs e₁ m₁ a := by
    show Frame.calleeArgs a ((D m₂ a).nodeAddr (cs m₂ a).1) ((e₂.cpu.regs.get .rsp).toNat - 88) =
      Frame.calleeArgs a ((D m₁ a).nodeAddr (cs m₁ a).1) ((e₁.cpu.regs.get .rsp).toNat - 88)
    rw [hcs, Frame.nodeAddr_same hD, hr]
  rw [hb, ← hr]
  obtain ⟨ent, -, -, -⟩ := h₁.call_frame s₁ c₁
  have vh := ssz_value_level.setup_of ent (h₁.call_admissible s₁ c₁)
  -- the shared bytes (descriptor, `Ctx`, zero roots)
  have hsh : Frame.AgreeOn (MerkleRec.pubShared m₁ a.ctx a.desc) m₁ m₂ := ha.mono fun p hp => Or.inl hp
  have sh2 := MerkleRec.pubShared_frame h₁.entry.1.1 h₁.entry.1.2.2.1 hsh
  have hmc : Frame.AgreeOn (MerkleRec.pubShared m₁ a.ctx a.desc) m₁ (fun p => (X86.step callI s₁).mem.read p) :=
    fun p hp => h₁.mc_shared s₁ c₁ p (MerkleRec.pubShared_shared hp)
  have sh1 := MerkleRec.pubShared_frame h₁.entry.1.1 h₁.entry.1.2.2.1 hmc
  apply vh.trTop_agreeN
  · intro p hp
    have hp1 : MerkleRec.pubShared m₁ a.ctx a.desc p := by
      have : MerkleRec.pubShared (fun p => (X86.step callI s₁).mem.read p) a.ctx a.desc p := hp
      rw [sh1] at this; exact this
    have hp2 : MerkleRec.pubShared m₂ a.ctx a.desc p := by rw [sh2]; exact hp1
    show (X86.step callI s₁).mem.read p = (X86.step callI s₂).mem.read p
    rw [h₁.mc_shared s₁ c₁ p (MerkleRec.pubShared_shared hp1), h₂.mc_shared s₂ c₂ p (MerkleRec.pubShared_shared hp2)]
    exact (ha p (Or.inl hp1)).symm
  · have p1 := h₁.mc_slot s₁ c₁ 0 (by decide)
    have p2 := h₂.mc_slot s₂ c₂ 0 (by decide)
    rw [Nat.add_zero] at p1 p2
    show u64At _ ((e₁.cpu.regs.get .rsp).toNat - 88) = u64At _ ((e₁.cpu.regs.get .rsp).toNat - 88)
    rw [p1, c₁.slotP, hr, p2, c₂.slotP, hcs]
  · have p1 := h₁.mc_slot s₁ c₁ 16 (by decide)
    have p2 := h₂.mc_slot s₂ c₂ 16 (by decide)
    show u64At _ ((e₁.cpu.regs.get .rsp).toNat - 88 + 16) = u64At _ ((e₁.cpu.regs.get .rsp).toNat - 88 + 16)
    rw [p1, c₁.slotF, hr, p2, c₂.slotF, hcs]

/-- The mode path's accesses and length agree between two memories that agree on the readable bytes. -/
theorem modeAcc_frameN {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (ha : Frame.AgreeOn (RdC m₁ a) m₁ m₂) (S : Val)
    {A₁ A₂ : List DataAccess} {k₁ k₂ : Nat} (h₁ : ModeAcc S m₁ a A₁ k₁) (h₂ : ModeAcc S m₂ a A₂ k₂) :
    A₂ = A₁ ∧ k₂ = k₁ := by
  obtain ⟨hD, hL, hi⟩ := args_frameN he ha
  rcases h₁ with ⟨n₁, e₁, f₁⟩ | ⟨p₁, n₁, r₁, hn₁, hr₁, hp₁, hb₁, e₁, f₁⟩ <;>
    rcases h₂ with ⟨n₂, e₂, f₂⟩ | ⟨p₂, n₂', r₂, hn₂, hr₂, hp₂, hb₂, e₂, f₂⟩
  · have mf := mode_frameN he ha S
    rw [e₁, e₂, f₁, f₂]; exact mf
  · exact absurd (by rw [← hL]; exact p₂) n₁
  · exact absurd (by rw [hL]; exact p₁) n₂
  · have hn₂' : (D m₁ a).node? a.node = some n₂' := by rw [← hD.node]; exact hn₂
    rw [hn₁] at hn₂'
    cases hn₂'
    have hp₂' : posOf m₁ a n₁ r₂ = idx m₁ a := by rw [← posOf_frame hD, hp₂, hi]
    have hb₂' : ∀ j, j < r₂ → posOf m₁ a n₁ j ≠ idx m₁ a := fun j hj => by
      rw [← posOf_frame hD, ← hi]; exact hb₂ j hj
    have : r₂ = r₁ := by
      rcases Nat.lt_trichotomy r₂ r₁ with c | c | c
      · exact absurd hp₂' (hb₁ _ c)
      · exact c
      · exact absurd hp₁ (hb₂' _ c)
    subst this
    refine ⟨?_, by rw [f₁, f₂]⟩
    rw [e₁, e₂, accScan_frame hD, Frame.nodeAddr_same hD, Frame.fieldAddr_same hD]

/-- `ssz_child_level` on x86-64: reads, writes, callees and the instruction count are the same
for two entries with the same public state and the same readable bytes. -/
theorem publicTraceN {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {f₁ f₂ : Cpu} {r₁ r₂ : Ssz.Contract.Run}
    (entry₁ : entry m₁ a) (entry₂ : entry m₂ a) (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (same : MerkleRec.SameEnv e₁ e₂) (agree : ∀ p, RdC m₁ a p → m₁ p = m₂ p) (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) :
    MerkleRec.SameRun r₁ r₂ := by
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  have ha : Frame.AgreeOn (RdC m₁ a) m₁ m₂ := fun p hp => (agree p hp).symm
  obtain ⟨hl, hr, hb⟩ := same
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  have hS : SP e₁ = SP e₂ := by unfold SP; rw [hr]
  obtain ⟨hD, hL, hi⟩ := args_frameN h₁.entry ha
  have hg : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = childGap (D m₁ a) (L m₁ a) (idx m₁ a) := by
    rw [hL, hi]; exact Frame.childGap_same hD _ _
  by_cases g : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = true
  · have g2 : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = true := by rw [hg]; exact g
    have hm : (L m₁ a).mode = modePositions := (by by_contra c; have := h₁.gap_of_ne c; rw [this] at g; exact absurd g (by decide))
    have hm2 : (L m₂ a).mode = modePositions := (by by_contra c; have := h₂.gap_of_ne c; rw [this] at g2; exact absurd g2 (by decide))
    obtain ⟨T₁, fin₁, n₁, run₁, cl₁, hn₁, hb₁, acc₁, len₁, calls₁⟩ := h₁.chainG hm g
    obtain ⟨T₂, fin₂, n₂, run₂, cl₂, hn₂, hb₂, acc₂, len₂, calls₂⟩ := h₂.chainG hm2 g2
    obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
    obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
    have hn₂' : (D m₁ a).node? a.node = some n₂ := by rw [← hD.node]; exact hn₂
    rw [hn₁] at hn₂'
    cases hn₂'
    have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
      rw [acc₁, acc₂, ← hS, accScan_frame hD, Frame.nodeAddr_same hD, hr]
    refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
    · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [calls₁, calls₂]
    · show t₁'.length = t₂'.length; rw [len₁, len₂]
  · have g' : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false := by simpa using g
    have g2 : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by rw [hg]; exact g'
    obtain ⟨T₁, fin₁, s₁, A₁, k₁, run₁, cl₁, c₁, ma₁, acc₁, len₁, calls₁⟩ := h₁.chainT g'
    obtain ⟨T₂, fin₂, s₂, A₂, k₂, run₂, cl₂, c₂, ma₂, acc₂, len₂, calls₂⟩ := h₂.chainT g2
    obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
    obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
    obtain ⟨mA, mN⟩ := modeAcc_frameN h₁.entry ha (SP e₁) ma₁ (hS ▸ ma₂)
    have cal := callee_sameN h₁ h₂ ha hr c₁ c₂
    have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
      rw [acc₁, acc₂, cal, ← hS, mA, hr]
    refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
    · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [calls₁, calls₂]
    · show t₁'.length = t₂'.length; rw [len₁, len₂, cal, mN]

end Ssz.X86_64.ssz_child_level
