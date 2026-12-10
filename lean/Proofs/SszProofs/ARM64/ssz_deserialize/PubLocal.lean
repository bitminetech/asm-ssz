import SszProofs.ARM64.ssz_deserialize.Final
import SszProofs.Reference.FrameDescriptor

/-! The public inputs and prefix events of the ARM64 `ssz_deserialize` caller. -/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Crypto.ARM64.Imported
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000

/-- Events on the scratch-too-small branch after the header loads. -/
def smallEvents (base : BitVec 64) (s : State) : List Event :=
  pev base 9000 (S0 s) :: pev base 9612 (S0 s) :: leaveTrace base 9616 (S0 s) 160

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The size check and the post-prefix branch use these public words. -/
theorem publicWords_same (h : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    rootNode m₂ a.type = rootNode m₁ a.type ∧
      scratchSize m₂ a.scratch = scratchSize m₁ a.scratch ∧
      byteListOffset m₂ a.serialized = byteListOffset m₁ a.serialized ∧
      byteListCount m₂ a.serialized = byteListCount m₁ a.serialized := by
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have hb : SameBytes m₁ m₂ a.serialized 24 :=
    sameBytes_of_agree (agree.mono (fun _ hp => Or.inr (Or.inl hp))) (bl_facts h).1
  have hs : SameBytes m₁ m₂ a.scratch 8 :=
    sameBytes_of_agree (agree.mono (fun _ hp => Or.inr (Or.inr (Or.inr (Or.inl hp))))) (by
      obtain ⟨hf, h8, _⟩ := scr_fit h
      omega)
  exact ⟨rootNode_frame h.1 hd, u64At_same hs, u64_in hb 8 (by decide), u64_in hb 16 (by decide)⟩

/-- The variable-size capacity word is among the public readable bytes. -/
theorem publicValue_same (h : entry m₁ a) (v : (rootNode m₁ a.type).sszSize = 0)
    (agree : AgreeOn (readable m₁ a) m₁ m₂) : u64At m₂ a.value = u64At m₁ a.value := by
  have hsize := h.2.2.2.2.1 v
  have fits := h.2.2.2.2.2.1
  have extent : valueExtent m₁ a = u64At m₁ a.value := if_pos v
  rw [extent] at fits
  exact u64At_same (sameBytes_of_agree
    (agree.mono (fun _ hp => Or.inr (Or.inr (Or.inr (Or.inr hp))))) (by omega))

/-- ENTER, the header loads, and the two setup blocks have equal events. -/
theorem prefixEvents_same (h : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    enterTrace e₁.base 8928 e₁.state.sp 160 = enterTrace e₂.base 8928 e₂.state.sp 160 ∧
      headTr e₁.base e₁.state = headTr e₂.base e₂.state ∧
      setTrA e₁.base e₁.state = setTrA e₂.base e₂.state ∧
      setTrB e₁.base e₁.state = setTrB e₂.base e₂.state := by
  have hs := pub.2.2.2.2.1
  have hS : S0 e₁.state = S0 e₂.state := by
    change (enterState e₁.state 160).sp = (enterState e₂.state 160).sp
    rw [(enter_regs _ _).1, (enter_regs _ _).1, hs]
  have ht : rT e₁.state = rT e₂.state := (reg0 A₁).trans (reg0 A₂).symm
  have hb : rB e₁.state = rB e₂.state := (reg1 A₁).trans (reg1 A₂).symm
  have hr : rS e₁.state = rS e₂.state := (reg2 A₁).trans (reg2 A₂).symm
  have hc : cA e₁.state = cA e₂.state := congrArg (fun p => p + 96#64) hr
  have hh : hA e₁.state = hA e₂.state := congrArg (fun p => p + 8#64) hr
  have hd := descSame_of_agree h.1 (agree.mono (fun _ hp => Or.inl hp))
  have hn : nodeA e₁.state = nodeA e₂.state := by
    rw [nodeA_val h A₁, nodeA_val h₂ A₂]
    unfold nodeN
    rw [hd.root, nodeAddr_same hd]
  exact ⟨by rw [pub.1, hs], by simp only [headTr, pub.1, hS, ht, hr, hn],
    by simp only [setTrA, pub.1, hS, ht, hc, hh],
    by simp only [setTrB, pub.1, hS, hb, hc, hn]⟩

/-- Both callers execute the same setup prefix when the scratch check accepts. -/
theorem setupTrace_same (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    setupTrace e₁.base e₁.state = setupTrace e₂.base e₂.state := by
  obtain ⟨ent, head, setA, setB⟩ := prefixEvents_same h₁ h₂ A₁ A₂ pub agree
  have hS : S0 e₁.state = S0 e₂.state := by
    change (enterState e₁.state 160).sp = (enterState e₂.state 160).sp
    rw [(enter_regs _ _).1, (enter_regs _ _).1, pub.2.2.2.2.1]
  unfold setupTrace
  rw [ent, head, setA, setB, pub.1, hS]

/-- The scratch-too-small branch executes the same public refusal sequence in both runs. -/
theorem smallEvents_same (pub : SamePublic e₁ e₂) :
    smallEvents e₁.base e₁.state = smallEvents e₂.base e₂.state := by
  have hs := pub.2.2.2.2.1
  have hS : S0 e₁.state = S0 e₂.state := by
    change (enterState e₁.state 160).sp = (enterState e₂.state 160).sp
    rw [(enter_regs _ _).1, (enter_regs _ _).1, hs]
  simp only [smallEvents, pub.1, hS]

theorem small_walk (h : entry m₁ a) (A : Adm e₁ m₁ a)
    (small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch) :
    ∃ f, Walk e₁.base e₁.sha (ret e₁) e₁.state f
      ((enterTrace e₁.base 8928 e₁.state.sp 160 ++ headTr e₁.base e₁.state) ++
        smallEvents e₁.base e₁.state) := by
  obtain ⟨u, start, c, head⟩ := head_all (ret := ret e₁) h A
  obtain ⟨v, branch, cv, hv⟩ := qstep_bcond_taken (ret := ret e₁) (d := 9612)
    c head.pc (by decide) i9000 (by decide)
    (by rw [head.flags, cc_iff h A]; exact decide_eq_true small)
  obtain ⟨f, tail, _⟩ := tail_small cv hv.pc
    (leave_ok A (Wc := fun _ => False) (B := 0) (fun _ hn => hn.elim))
  exact ⟨f, start.walk (branch.walk tail)⟩

/-- Any two admissible executions on the scratch-too-small branch have the same events. -/
theorem smallRuns_same {f₁ f₂ : State} {L₁ L₂ : List Event} (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ L₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ L₂) :
    L₁ = L₂ := by
  obtain ⟨root, scratch, _, _⟩ := publicWords_same h₁ agree
  have small₂ : scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by
    rw [root, scratch]
    exact small
  obtain ⟨g₁, t₁⟩ := small_walk h₁ A₁ small
  obtain ⟨g₂, t₂⟩ := small_walk h₂ A₂ small₂
  obtain ⟨enter, head, _, _⟩ := prefixEvents_same h₁ h₂ A₁ A₂ pub agree
  rw [(w₁.unique t₁.1).2, (w₂.unique t₂.1).2, enter, head, smallEvents_same pub]

end
end Ssz.ARM64.ssz_deserialize
