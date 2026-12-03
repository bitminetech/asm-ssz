import SszProofs.X86_64.ssz_subtree_root.PubLeaf2

/-! `leaf_two`: one `ssz_level_leaf` call of the leaf loop in the two runs. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

/-- What one leaf call gives in one run (the tail of `Setup.leaf_call`). -/
def LeafPost (e : Env) (m : Bytes) (a : Args) (kk : Nat) (u f : Cpu) : Prop :=
  Core e m a f ∧ f.rip = pcAt e.link 0xf6 ∧ (∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) ∧
    rootAt f.mem.read (hN m a) = leafF m a (lo0 m a + kk) ∧ (∀ F, FrOK m a u.mem F → FrOK m a f.mem F) ∧
    (∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k)) ∧
    (∀ i < 8, f.mem.read (addr (a.work + i)) = u.mem.read (addr (a.work + i)))

/-- One leaf call in the two runs: the same observations, and the first 80 bytes of `level`
stay equal in the two runs. -/
theorem leaf_two (n : Nat) (ih : QP n) {e₁ e₂ : Env} {m₁ m₂ : Bytes}
    (h₁ : Setup e₁ m₁ a (bS m₁ a)) (h₂ : Setup e₂ m₂ a (bS m₂ a))
    (hμ₁ : CallSite.Measure.measure (D m₁ a) a.node .subtree < n + 1)
    (hμ₂ : CallSite.Measure.measure (D m₂ a) a.node .subtree < n + 1)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p)
    {u₁ u₂ : Cpu} (c₁ : Core e₁ m₁ a u₁) (c₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcAt e₁.link 0xf1) (pc₂ : u₂.rip = pcAt e₂.link 0xf1) (kk : Nat)
    (hk₁ : kk < mm m₁ a) (hk₂ : kk < mm m₂ a)
    (rdi₁ : u₁.regs.get .rdi = nv a.ctx) (rsi₁ : u₁.regs.get .rsi = nv a.level)
    (rdx₁ : u₁.regs.get .rdx = nv (xW e₁)) (rcx₁ : u₁.regs.get .rcx = nv (lw m₁ a))
    (r8₁ : u₁.regs.get .r8 = nv (hN m₁ a))
    (rdi₂ : u₂.regs.get .rdi = nv a.ctx) (rsi₂ : u₂.regs.get .rsi = nv a.level)
    (rdx₂ : u₂.regs.get .rdx = nv (xW e₂)) (rcx₂ : u₂.regs.get .rcx = nv (lw m₂ a))
    (r8₂ : u₂.regs.get .r8 = nv (hN m₂ a))
    (sx₁ : u₁.mem.readSize .q (fs e₁ 0x20) = nv (lo0 m₁ a + kk))
    (sx₂ : u₂.mem.readSize .q (fs e₂ 0x20) = nv (lo0 m₂ a + kk))
    (lv : ∀ i < 80, u₁.mem.read (addr (a.level + i)) = u₂.mem.read (addr (a.level + i))) :
    ∃ f₁ f₂, Two e₁ e₂ m₁ m₂ a (bS m₁ a) (bS m₂ a) u₁ f₁ u₂ f₂ ∧ LeafPost e₁ m₁ a kk u₁ f₁ ∧
      LeafPost e₂ m₂ a kk u₂ f₂ ∧
      (∀ i < 80, f₁.mem.read (addr (a.level + i)) = f₂.mem.read (addr (a.level + i))) := by
  have PN := pubNums h₁.entry ag
  have lf := h₁.levelFits
  obtain ⟨K₁, M₁⟩ := leafOk_of n m₁ a h₁.entry hμ₁
  obtain ⟨K₂, M₂⟩ := leafOk_of n m₂ a h₂.entry hμ₂
  obtain ⟨t₁, f₁, b₁, -, P₁, hb₁, X₁, Ad₁, en₁, hs₁, hst₁, fr₁, af₁, res₁, c1, r1, g1, o1, k1, s1, w1⟩ :=
    h₁.leaf_call_x _ bL sbL K₁ u₁ c₁ pc₁ kk hk₁ rdi₁ rsi₁ rdx₁ rcx₁ r8₁ sx₁
  obtain ⟨t₂, f₂, b₂, -, P₂, hb₂, X₂, Ad₂, en₂, hs₂, hst₂, fr₂, af₂, res₂, c2, r2, g2, o2, k2, s2, w2⟩ :=
    h₂.leaf_call_x _ bL sbL K₂ u₂ c₂ pc₂ kk hk₂ rdi₂ rsi₂ rdx₂ rcx₂ r8₂ sx₂
  have xw : xW e₂ = xW e₁ := by
    show (e₂.cpu.regs.get .rsp).toNat - 120 + 0x20 = (e₁.cpu.regs.get .rsp).toNat - 120 + 0x20; rw [E.rsp]
  have hA : leafArgs m₂ a (xW e₂) = leafArgs m₁ a (xW e₁) := by
    rw [xw]; unfold leafArgs
    rw [show Ssz.Contract.SubtreeRoot.depth m₂ a = Ssz.Contract.SubtreeRoot.depth m₁ a from PN.dp]
  have ag' := rdL_agree h₁ h₂ E ag sx₁ sx₂ lv hs₁ hs₂ fr₁ fr₂
  have μ := (M₁ _ _ _ hs₁).1
  -- the callee stack bounds
  have hD := desc_agree h₁.entry.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hlv : lvS m₂ a = lvS m₁ a := by unfold lvS D; exact levelsOf_same hD _
  have eb₁ : b₁ = Ssz.Proofs.Reference.CallSite.Bounds.leafStack .x86_64 (lvS m₁ a) := hb₁.symm.trans (M₁ _ _ _ hs₁).2
  have eb₂ : b₂ = Ssz.Proofs.Reference.CallSite.Bounds.leafStack .x86_64 (lvS m₂ a) := hb₂.symm.trans (M₂ _ _ _ hs₂).2
  have bb₁ : b₁ + 128 ≤ bS m₁ a := by rw [← hb₁]; exact (K₁ _ _ _ hs₁).2.1
  have bb₂ : b₂ + 128 ≤ bS m₂ a := by rw [← hb₂]; exact (K₂ _ _ _ hs₂).2.1
  have spC : SameEnv (cenvC e₁ (call 0xfffffffffffffdba) u₁ b₁) (cenvC e₂ (call 0xfffffffffffffdba) u₂ b₂) :=
    ⟨E.link, by
      show (X86.step (call 0xfffffffffffffdba) u₁).regs.get .rsp = (X86.step (call 0xfffffffffffffdba) u₂).regs.get .rsp
      rw [hst₁, hst₂, E.rsp], by show b₁ = b₂; rw [eb₁, eb₂, hlv]⟩
  rw [hA] at en₂ Ad₂ res₂
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have S := call_same (s₁ := u₁) (s₂ := u₂) (i₁ := call 0xfffffffffffffdba) (i₂ := call 0xfffffffffffffdba)
    (ih.1 _ _ en₁ μ) en₂ Ad₁ Ad₂ spC ag' X₁ X₂ E rfl rfl (h₁.cstackC_sub _ u₁ b₁ bb₁ hst₁)
    (h₂.cstackC_sub _ u₂ b₂ bb₂ hst₂)
    (by simp only [call, accessOf_call]; rw [c₁.rsp, c₂.rsp, sp])
    (by simp only [callName, call]; rw [pc₁, pc₂, E.link])
  have P₂' : SPiece e₂ m₂ a (bS m₂ a) u₂ f₂ ((u₂.rip, call 0xfffffffffffffdba) :: t₂) (1 + t₁.length) := by
    rw [S.2]; exact P₂
  refine ⟨f₁, f₂, ⟨_, _, _, P₁, P₂', S.1⟩, ⟨c1, r1, g1, o1, k1, s1, w1⟩, ⟨c2, r2, g2, o2, k2, s2, w2⟩, ?_⟩
  -- the level after the call
  intro i hi
  have wi : Within a.level 80 (addr (a.level + i)) := by
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  by_cases hl : i < 64
  · have n₁ : ¬stack e₁ (addr (a.level + i)) := h₁.readable_not_stack (h₁.within_level i (by omega))
    have n₂ : ¬stack e₂ (addr (a.level + i)) := fun s => n₁ ((E.stack _).mpr s)
    rw [af₁ _ (h₁.level_not_leafW hs₁ i hl) n₁, af₂ _ (h₂.level_not_leafW hs₂ i hl) n₂]
    exact ag' _ (Or.inr (Or.inl wi))
  · have R1 := leaf_result_frameN en₁ (fun _ _ => rfl) res₁
    have R2 := leaf_result_frameN en₁ (fun p hp => (ag' p hp).symm) res₂
    by_cases hl2 : i < 72
    · have u := R1.2.2.1.2.trans R2.2.2.1.2.symm
      have := byte_of_u64eq u (i - 64) (by omega)
      simp only [leafArgs] at this
      rw [show a.level + 64 + (i - 64) = a.level + i by omega] at this
      exact this
    · have u := R1.2.2.2.1.2.trans R2.2.2.2.1.2.symm
      have := byte_of_u64eq u (i - 72) (by omega)
      simp only [leafArgs] at this
      rw [show a.level + 72 + (i - 72) = a.level + i by omega] at this
      exact this

end Ssz.X86_64.ssz_subtree_root
