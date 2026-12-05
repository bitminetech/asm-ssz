import SszProofs.X86_64.ssz_decode_value.DecodePubLeafFinish

/-! The ordinary fixed-size leaf neither takes the Boolean nor bit-vector check. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

private theorem scalar_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : LeafBoundsState e m a u) (enough : ¬endAddr m a - pos m a < (nd m a).sszSize)
    (nb : (nd m a).kind ≠ kindBoolean) (nv' : (nd m a).kind ≠ kindBitVector) :
    ∃ t v, DPiece e m a u v t 5 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 223 ∧
      CurAt e m a v (st0 m a) ∧ LRegs m a v ∧
      t.map Prod.snd = [i172, i176, i180, i193, i197] := by
  obtain ⟨t₁, s₁, p₁, c₁, m₁, pc₁, r₁, i₁⟩ := leaf_end_address h L enough
  have rcx₁ : s₁.regs.get .rcx = nv (nd m a).kind := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), L.kind]
  obtain ⟨t₂, s₂, p₂, c₂, m₂, r₂, pc₂, i₂⟩ := compare_dispatch h c₁ i176_l pc₁ rfl rfl
    (accessOf_binRegImm s₁ 4 .cmp .q .rcx 2) (cmpRegImm_step s₁ c₁.fr.live .rcx 2 4)
    i180_l (T := 193) (by decide) (by rw [offset_eq]; rfl)
  have flag₂ : Cc.ne.eval (Flags.sub .q (nv (nd m a).kind) 2 s₁.flags) =
      !decide ((nd m a).kind = kindBoolean) := pa_ne_cmp (kind_lt m a) (by decide : 2 < 2 ^ 64) _
  rw [rcx₁, flag₂] at pc₂
  have pc₂' : s₂.rip = pcOf dv e.link 193 := by simpa [nb] using pc₂
  have rcx₂ : s₂.regs.get .rcx = nv (nd m a).kind := by rw [r₂, rcx₁]
  obtain ⟨t₃, s₃, p₃, c₃, m₃, r₃, pc₃, i₃⟩ := compare_dispatch h c₂ i193_l pc₂' rfl rfl
    (accessOf_binRegImm s₂ 4 .cmp .q .rcx 5) (cmpRegImm_step s₂ c₂.fr.live .rcx 5 4)
    i197_l (T := 223) (by decide) (by rw [offset_eq]; rfl)
  have flag₃ : Cc.ne.eval (Flags.sub .q (nv (nd m a).kind) 5 s₂.flags) =
      !decide ((nd m a).kind = kindBitVector) := pa_ne_cmp (kind_lt m a) (by decide : 5 < 2 ^ 64) _
  rw [rcx₂, flag₃] at pc₃
  refine ⟨_, s₃, (p₁.append p₂).append p₃, c₃, ?_, CurAt.same L.cursor (m₃.trans (m₂.trans m₁)), ?_, ?_⟩
  · simpa [nv'] using pc₃
  · exact ⟨by rw [r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.dst],
      by rw [r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.pos],
      by rw [r₃, r₂, r₁, Regs.get_set_same],
      by rw [r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.size]⟩
  · simp [i₁, i₂, i₃]

/-- The accepted scalar path has the same steps and cursor store in both runs. -/
theorem leaf_scalar_of_finish {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (nb : (nd m₁ a).kind ≠ kindBoolean) (nv' : (nd m₁ a).kind ≠ kindBitVector)
    (close : LeafFinishPair e₁ e₂ m₁ m₂ a) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have enough₂ : ¬endAddr m₂ a - pos m₂ a < (nd m₂ a).sszSize := by rwa [node, A.endAddr, A.cursorPos]
  have nb₂ : (nd m₂ a).kind ≠ kindBoolean := by rwa [node]
  have nv₂ : (nd m₂ a).kind ≠ kindBitVector := by rwa [node]
  obtain ⟨t₁, v₁, p₁, c₁, pc₁, cu₁, d₁, i₁⟩ := scalar_run h₁ L₁ enough nb nv'
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, cu₂, d₂, i₂⟩ := scalar_run h₂ L₂ enough₂ nb₂ nv₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_lea, accessOf_binRegImm, accessOf_jcc]
  obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, U⟩ := close c₁ c₂ pc₁ pc₂ cu₁ cu₂ d₁ d₂
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S U⟩

theorem leaf_scalar_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (nb : (nd m₁ a).kind ≠ kindBoolean) (nv' : (nd m₁ a).kind ≠ kindBitVector)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have posEnd : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
  have hi : endAddr m₁ a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have fit : pos m₁ a + (nd m₁ a).sszSize < 2 ^ 64 := by omega
  exact leaf_scalar_of_finish h₁ h₂ E A L₁ L₂ enough nb nv'
    (fun c₁ c₂ pc₁ pc₂ cu₁ cu₂ r₁ r₂ => leaf_finish_same h₁ h₂ E A c₁ c₂ pc₁ pc₂ cu₁ cu₂ fit r₁.rdi r₂.rdi w₁ w₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
