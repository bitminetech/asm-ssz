import SszProofs.X86_64.ssz_child_level.TraceAll
import SszProofs.X86_64.ssz_value_level.Public

/-! `Ssz.X86_64.ssz_child_level.publicTrace`: the reads, writes, callees and the instruction
count depend only on the public entry state and the readable bytes.

The callee `ssz_value_level` reads only the first three words of its 32-byte slot; the fourth
word is stack the caller never writes, so `ssz_value_level.publicTrace` (which asks for the
whole slot) does not apply. `trTop_agreeS` asks only for the shared bytes and the slot words
the callee reads. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem shared_node (j : Nat) (hj : j < (D m a).nodesCount) (k : Nat) (hk : k < 72) :
    sharedReads m a.ctx a.desc (BitVec.ofNat 64 ((D m a).nodeAddr j + k)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact Or.inl (within_of (by rw [← e]; exact l) (by omega) (by omega))

theorem shared_ctx (k : Nat) (hk : k < 64) : sharedReads m a.ctx a.desc (BitVec.ofNat 64 (a.ctx + k)) :=
  Or.inr (Or.inl (within_of h.ctxFits (by omega) (by omega)))

/-- The access list of the run is the same for a memory that agrees on the shared bytes and on
the slot words at offsets 0 and 16. -/
theorem trTop_agreeS {m' : Bytes} (agree : ∀ p, sharedReads m a.ctx a.desc p → m p = m' p)
    (eP : u64At m a.slot = u64At m' a.slot) (eF : u64At m (a.slot + 16) = u64At m' (a.slot + 16)) (sp : Val) :
    trTop (u64At m) a.ctx a.node a.slot a.level sp = trTop (u64At m') a.ctx a.node a.slot a.level sp := by
  have hn := h.node_index
  have nd : ∀ k, k + 8 ≤ 72 → u64At m (a.node + k) = u64At m' (a.node + k) := fun k hk =>
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
      rw [hn.2, Nat.add_assoc]; exact h.shared_node _ hn.1 _ (by omega)))
  have eK : u64At m a.node = u64At m' a.node := by simpa using nd 0 (by decide)
  have eC := nd 56 (by decide)
  have eS := nd 24 (by decide)
  have eE := nd 16 (by decide)
  have eX : u64At m a.ctx = u64At m' a.ctx :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (h.shared_ctx j (by omega)))
  have eX8 : u64At m (a.ctx + 8) = u64At m' (a.ctx + 8) :=
    ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by rw [Nat.add_assoc]; exact h.shared_ctx (8 + j) (by omega)))
  have e8 := nd 8 (by decide)
  have tl : trL40 (u64At m) a.level a.node a.ctx sp = trL40 (u64At m') a.level a.node a.ctx sp := by
    simp only [trL40, flagsN, eC, e8, eE, eX8]
  by_cases k78 : K m a = 7 ∨ K m a = 8
  · have ef := h.elem_facts k78
    have en : ∀ k, k + 8 ≤ 72 → u64At m ((D m a).nodeAddr (u64At m (a.node + 16)) + k) =
        u64At m' ((D m a).nodeAddr (u64At m (a.node + 16)) + k) := fun k hk =>
      ssz_hash_pair.readLE_congr m m' _ 8 (fun j hj => agree _ (by
        rw [Nat.add_assoc]; exact h.shared_node _ ef.1 _ (by omega)))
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

theorem accLoop_congr (wk₁ wk₂ : Nat → Nat) : ∀ n i, (∀ j, i ≤ j → j < i + n → wk₁ j = wk₂ j) →
    accLoop wk₁ i n = accLoop wk₂ i n
  | 0, _, _ => rfl
  | n + 1, i, hw => by
    unfold accLoop
    rw [hw i (Nat.le_refl _) (by omega), accLoop_congr wk₁ wk₂ n (i + 1) (fun j h1 h2 => hw j (by omega) (by omega))]

/-- The mode path's accesses and length are the same in a memory that agrees on the readable bytes. -/
theorem mode_frame {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (ha : Frame.AgreeOn (readable m₁ a) m₁ m₂) (S : Val) :
    accMode S m₂ a = accMode S m₁ a ∧ nMode m₂ a = nMode m₁ a := by
  obtain ⟨hD, hL, hi⟩ := Frame.ChildLevelFrame.args_frame he ha
  have hA := Frame.ChildLevelFrame.slotAgree he ha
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

theorem accScan_frame {m₁ m₂ : Bytes} {a : Args} (hD : Frame.DescSame (D m₁ a) (D m₂ a)) (n : TypeNode) :
    ∀ k t, accScan m₂ a n t k = accScan m₁ a n t k
  | 0, _ => rfl
  | k + 1, t => by
    simp only [accScan]
    rw [Frame.fieldAddr_same hD, accScan_frame hD n k (t + 1)]

theorem posOf_frame {m₁ m₂ : Bytes} {a : Args} (hD : Frame.DescSame (D m₁ a) (D m₂ a)) (n : TypeNode) (j : Nat) :
    posOf m₂ a n j = posOf m₁ a n j := by
  unfold posOf; rw [hD.field]

/-- The mode path's accesses and length agree between two memories that agree on the readable bytes. -/
theorem modeAcc_frame {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (ha : Frame.AgreeOn (readable m₁ a) m₁ m₂) (S : Val)
    {A₁ A₂ : List DataAccess} {k₁ k₂ : Nat} (h₁ : ModeAcc S m₁ a A₁ k₁) (h₂ : ModeAcc S m₂ a A₂ k₂) :
    A₂ = A₁ ∧ k₂ = k₁ := by
  obtain ⟨hD, hL, hi⟩ := Frame.ChildLevelFrame.args_frame he ha
  rcases h₁ with ⟨n₁, e₁, f₁⟩ | ⟨p₁, n₁, r₁, hn₁, hr₁, hp₁, hb₁, e₁, f₁⟩ <;>
    rcases h₂ with ⟨n₂, e₂, f₂⟩ | ⟨p₂, n₂', r₂, hn₂, hr₂, hp₂, hb₂, e₂, f₂⟩
  · have mf := mode_frame he ha S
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

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The shared bytes keep their entry values at the call. -/
theorem mc_shared (s : Cpu) (c : AtCall e m a s) (p : Address) (hp : sharedReads m a.ctx a.desc p) :
    (X86.step callI s).mem.read p = m p := by
  obtain ⟨-, -, -, unch⟩ := h.call_frame s c
  exact unch p (h.readable_not_stack (Or.inl hp)) (fun w => (h.changed_ok p (Or.inr w)).1 hp)

/-- The slot words at the call. -/
theorem mc_slot (s : Cpu) (c : AtCall e m a s) (k : Nat) (hk : k ≤ 16) :
    u64At (fun p => (X86.step callI s).mem.read p) ((e.cpu.regs.get .rsp).toNat - 88 + k) =
      u64At s.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + k) := by
  have r := h.room
  have st := h.call_step_eq s c
  have : (fun p => (X86.step callI s).mem.read p) =
      (s.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0x121)).read := by
    funext p; rw [st]
  rw [this, u64_store_other _ _ _ (by omega) (by omega) (by omega)]

end Setup

theorem slotP_frame {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (ha : Frame.AgreeOn (readable m₁ a) m₁ m₂) : cs m₂ a = cs m₁ a := by
  obtain ⟨-, hL, hi⟩ := Frame.ChildLevelFrame.args_frame h₁.entry ha
  show ChildSlot.childSlot (descriptorAt m₂ a.desc) m₂ (L m₂ a) (idx m₂ a) =
    ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a)
  rw [hL, hi]
  exact Frame.childSlot_frame (Frame.ChildLevelFrame.slotAgree h₁.entry ha) h₁.entry.2.1 h₁.hk

/-- The callee's access list and length are the same in the two runs. -/
theorem callee_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (ha : Frame.AgreeOn (readable m₁ a) m₁ m₂) (hr : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    {s₁ s₂ : Cpu} (c₁ : AtCall e₁ m₁ a s₁) (c₂ : AtCall e₂ m₂ a s₂) :
    calleeTr (fun p => (X86.step callI s₁).mem.read p) (cargs e₁ m₁ a) (nv ((e₁.cpu.regs.get .rsp).toNat - 96)) =
      calleeTr (fun p => (X86.step callI s₂).mem.read p) (cargs e₂ m₂ a) (nv ((e₂.cpu.regs.get .rsp).toNat - 96)) := by
  have hcs := slotP_frame h₁ h₂ ha
  obtain ⟨hD, -, -⟩ := Frame.ChildLevelFrame.args_frame h₁.entry ha
  have hb : cargs e₂ m₂ a = cargs e₁ m₁ a := by
    show Frame.calleeArgs a ((D m₂ a).nodeAddr (cs m₂ a).1) ((e₂.cpu.regs.get .rsp).toNat - 88) =
      Frame.calleeArgs a ((D m₁ a).nodeAddr (cs m₁ a).1) ((e₁.cpu.regs.get .rsp).toNat - 88)
    rw [hcs, Frame.nodeAddr_same hD, hr]
  rw [hb, ← hr]
  obtain ⟨ent, -, -, -⟩ := h₁.call_frame s₁ c₁
  have vh := ssz_value_level.setup_of ent (h₁.call_admissible s₁ c₁)
  -- the shared bytes
  have hsh : Frame.AgreeOn (sharedReads m₁ a.ctx a.desc) m₁ m₂ := ha.mono fun p hp => Or.inl hp
  have sh2 := Frame.sharedReads_frame h₁.entry.1.1 h₁.entry.1.2 hsh
  have hmc : Frame.AgreeOn (sharedReads m₁ a.ctx a.desc) m₁ (fun p => (X86.step callI s₁).mem.read p) :=
    fun p hp => h₁.mc_shared s₁ c₁ p hp
  have sh1 := Frame.sharedReads_frame h₁.entry.1.1 h₁.entry.1.2 hmc
  apply vh.trTop_agreeS
  · intro p hp
    have hp1 : sharedReads m₁ a.ctx a.desc p := by
      have : sharedReads (fun p => (X86.step callI s₁).mem.read p) a.ctx a.desc p := hp
      rw [sh1] at this; exact this
    have hp2 : sharedReads m₂ a.ctx a.desc p := by rw [sh2]; exact hp1
    show (X86.step callI s₁).mem.read p = (X86.step callI s₂).mem.read p
    rw [h₁.mc_shared s₁ c₁ p hp1, h₂.mc_shared s₂ c₂ p hp2]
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

/-- `ssz_child_level` on x86-64: reads, writes, callees and the instruction count are the same
for two entries with the same public state and the same readable bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  have ha : Frame.AgreeOn (readable m₁ a) m₁ m₂ := fun p hp => (agree p hp id).symm
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  have hS : SP e₁ = SP e₂ := by unfold SP; rw [hr]
  obtain ⟨hD, hL, hi⟩ := Frame.ChildLevelFrame.args_frame h₁.entry ha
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
    obtain ⟨mA, mN⟩ := modeAcc_frame h₁.entry ha (SP e₁) ma₁ (hS ▸ ma₂)
    have cal := callee_same h₁ h₂ ha hr c₁ c₂
    have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
      rw [acc₁, acc₂, cal, ← hS, mA, hr]
    refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
    · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [calls₁, calls₂]
    · show t₁'.length = t₂'.length; rw [len₁, len₂, cal, mN]

end Ssz.X86_64.ssz_child_level
