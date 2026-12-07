import SszProofs.X86_64.ssz_build_proof.PubDef

/-! The pieces of the two-run proof of `ssz_build_proof.publicTrace` (x86-64), as Lean
definitions, and the assembly of `publicTrace` from them.

Each piece is a statement about two runs (`Pr`) at related states, with one `BTwo` (a piece of
each run, one length, `SameObs`):
- `HeadPair`: ENTER, the argument block, the index checks and the size check; both runs end at
  one label (786, 779, 772 or 88).
- `CtxPair`: SETUP_CTX (label 88 to label 30 of pass 0).
- `TopPair`: label 30 to label 31 of the top level (`ssz_value_level` call and work block).
- `LevelsPair`: the level loop of one pass (induction on the fuel); both runs end in the same
  case `X` of the reference (`Out`).
- `Seg70ZeroPair`, `Seg70OnePair`: the end of pass 0 and of pass 1.
Proved here: the exits (`Pr.exit_*`), `Pieces.pass`, `Pieces.pair99`, `publicTrace_of`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

section defs
variable (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args)

/-- ENTER, the argument block, the index checks and the size check of both runs. -/
def HeadPair : Prop :=
  ∃ j u₁ u₂, BTwo e₁ e₂ m₁ m₂ a e₁.cpu u₁ e₂.cpu u₂ ∧ Hd e₁ m₁ a j u₁ ∧ Hd e₂ m₂ a j u₂ ∧
    (j = 786 ∨ j = 779 ∨ j = 772 ∨ (j = 88 ∧ 2 ≤ index m₁ a ∧ Big m₁ a ∧ Big m₂ a))

/-- SETUP_CTX: label 88 to label 30 of pass 0. -/
def CtxPair : Prop :=
  ∀ {u₁ u₂ : Cpu}, Hd e₁ m₁ a 88 u₁ → Hd e₂ m₂ a 88 u₂ → Big m₁ a → Big m₂ a → 2 ≤ index m₁ a →
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At30 e₁ m₁ a 0 v₁ ∧ At30 e₂ m₂ a 0 v₂

/-- Label 30 to label 31 of the top level: the `ssz_value_level` call and the work block. -/
def TopPair (P : Nat) : Prop :=
  ∀ {u₁ u₂ : Cpu}, At30 e₁ m₁ a P u₁ → At30 e₂ m₂ a P u₂ → Big m₁ a → Big m₂ a →
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At31 e₁ m₁ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (MerkleLinks.topSlot m₁ a.type a.value) 0 [] v₁ ∧
      At31 e₂ m₂ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (MerkleLinks.topSlot m₁ a.type a.value) 0 [] v₂ ∧ LvB (a.scratch + 160) v₁ v₂

/-- The level loop of pass `P` from every level of at most `f` nesting levels: both runs reach the
end of the pass in the same case of the reference (`X` is the reference of run 1). -/
def LevelsPair (P f : Nat) : Prop :=
  ∀ {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu},
    levelsOf (descriptorAt m₁ a.type) i ≤ f → Frame.SlotAgree m₁ m₂ a.type i s → Big m₁ a → Big m₂ a → P ≤ 1 →
    (P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) →
    (P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) →
    At31 e₁ m₁ a P lv w i s used acc₁ u₁ → At31 e₂ m₂ a P lv w i s used acc₂ u₂ → LvB lv u₁ u₂ →
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      Out e₁ m₁ a P acc₁ v₁ (proofLevels (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used)) ∧
      Out e₂ m₂ a P acc₂ v₂ (proofLevels (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used))

/-- The end of pass 0: the branch size check and the start of pass 1, or label 80. -/
def Seg70ZeroPair : Prop :=
  ∀ {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}, Big m₁ a → Big m₂ a → At70 e₁ m₁ a 0 acc₁ u₁ →
    At70 e₂ m₂ a 0 acc₂ u₂ →
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      ((branchSize m₁ a.branch < 24 + 32 * dOf m₁ a ∧ branchSize m₂ a.branch < 24 + 32 * dOf m₂ a ∧
          At e₁ 772 v₁ ∧ At e₂ 772 v₂) ∨
       (24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch ∧ 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch ∧
          At30 e₁ m₁ a 1 v₁ ∧ At30 e₂ m₂ a 1 v₂))

/-- The end of pass 1: label 70 to the `SSZ_OK` label 79. -/
def Seg70OnePair : Prop :=
  ∀ {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}, At70 e₁ m₁ a 1 acc₁ u₁ → At70 e₂ m₂ a 1 acc₂ u₂ →
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At e₁ 768 v₁ ∧ At e₂ 768 v₂

end defs

/-- All the open pieces. -/
structure Pieces : Prop where
  head : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → HeadPair e₁ e₂ m₁ m₂ a
  ctx : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → CtxPair e₁ e₂ m₁ m₂ a
  top : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → ∀ P, TopPair e₁ e₂ m₁ m₂ a P
  levels : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f
  seg0 : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → Seg70ZeroPair e₁ e₂ m₁ m₂ a
  seg1 : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → Seg70OnePair e₁ e₂ m₁ m₂ a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem hd_at {j : Nat} {u : Cpu} (hu : Hd e m a j u) : At e j u :=
  ⟨hu.live, h.keep0_text hu.keep, hu.df, hu.rip, hu.rsp, hu.saved⟩

/-- `xor %eax, %eax` at 768. -/
theorem ok0_piece {u : Cpu} (hu : At e 768 u) : ∃ tr z, BPiece e m a u z tr 1 ∧ At e 770 z := by
  have p1 := one_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 768 ok0 l_ok0 u hu.rip hu.live
    hu.text rfl rfl (by simp [ok0, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step ok0 u = _ from zeroEax_step u hu.live 2] at p1
  generalize hz : ({u with regs := u.regs.set .rax 0, rip := u.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags, oracle := u.oracle.draw.2} : Cpu) = z at p1
  have zl : z.ms = none := by rw [← hz]; exact hu.live
  have zm : z.mem = u.mem := by rw [← hz]
  refine ⟨_, z, p1, zl, by rw [zm]; exact hu.text, ?_, ?_, ?_, by rw [zm]; exact hu.saved⟩
  · rw [← hz]; show (Flags.logic .d 0 _ u.flags).df = false; rw [df_logic]; exact hu.df
  · rw [← hz]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  · rw [← hz]; show (u.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp

end Setup

section exits
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.mov_two {j : Nat} {c : Val} (l : listed bp j [⟨.mov .d (.reg .rax) (.imm c), 5⟩] = true) {u₁ u₂ : Cpu}
    (hu₁ : At e₁ j u₁) (hu₂ : At e₂ j u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ (j + 5) g₁ ∧ At e₂ (j + 5) g₂ := by
  obtain ⟨t₁, g₁, p₁, a₁, -⟩ := pr.h₁.movE_piece l hu₁
  obtain ⟨t₂, g₂, p₂, a₂, -⟩ := pr.h₂.movE_piece l hu₂
  exact ⟨g₁, g₂, BTwo.one pr.E p₁ p₂ l hu₁.rip hu₂.rip hu₁.live hu₂.live hu₁.text hu₂.text rfl
    (by simp [accessOf_movImmD]), a₁, a₂⟩

theorem Pr.jmp_two {j t len : Nat} {d : Val} (l : listed bp j [⟨.jmp (.rel d), len⟩] = true)
    (tgt₁ : pcAt e₁.link j + BitVec.ofNat 64 len + d = pcAt e₁.link t)
    (tgt₂ : pcAt e₂.link j + BitVec.ofNat 64 len + d = pcAt e₂.link t) (ht : t < 830) {u₁ u₂ : Cpu}
    (hu₁ : At e₁ j u₁) (hu₂ : At e₂ j u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ t g₁ ∧ At e₂ t g₂ := by
  obtain ⟨t₁, g₁, p₁, a₁, -⟩ := pr.h₁.jmp_piece l tgt₁ ht hu₁
  obtain ⟨t₂, g₂, p₂, a₂, -⟩ := pr.h₂.jmp_piece l tgt₂ ht hu₂
  exact ⟨g₁, g₂, BTwo.one pr.E p₁ p₂ l hu₁.rip hu₂.rip hu₁.live hu₂.live hu₁.text hu₂.text rfl
    (by simp [accessOf_jmp]), a₁, a₂⟩

/-- A refusal label `mov $c, %eax; jmp 99f`. -/
theorem Pr.exit_mj {j : Nat} {c d : Val} (l1 : listed bp j [⟨.mov .d (.reg .rax) (.imm c), 5⟩] = true)
    (l2 : listed bp (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (tgt : ∀ link : Link, pcAt link (j + 5) + BitVec.ofNat 64 2 + d = pcAt link 812) {u₁ u₂ : Cpu}
    (hu₁ : At e₁ j u₁) (hu₂ : At e₂ j u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ := by
  obtain ⟨g₁, g₂, T1, a₁, a₂⟩ := pr.mov_two l1 hu₁ hu₂
  obtain ⟨h₁, h₂, T2, b₁, b₂⟩ := pr.jmp_two l2 (tgt _) (tgt _) (by omega) a₁ a₂
  exact ⟨h₁, h₂, T1.append T2, b₁, b₂⟩

/-- Label 80 (772). -/
theorem Pr.exit80 {u₁ u₂ : Cpu} (hu₁ : At e₁ 772 u₁) (hu₂ : At e₂ 772 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.exit_mj l_e80 l_j80 j80_target hu₁ hu₂

/-- Label 81 (779). -/
theorem Pr.exit81 {u₁ u₂ : Cpu} (hu₁ : At e₁ 779 u₁) (hu₂ : At e₂ 779 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.exit_mj l_e81 l_j81 j81_target hu₁ hu₂

/-- Label 82 (786). -/
theorem Pr.exit82 {u₁ u₂ : Cpu} (hu₁ : At e₁ 786 u₁) (hu₂ : At e₂ 786 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.exit_mj l_e82 l_j82 j82_target hu₁ hu₂

/-- Label 83 (793). -/
theorem Pr.exit83 {u₁ u₂ : Cpu} (hu₁ : At e₁ 793 u₁) (hu₂ : At e₂ 793 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.exit_mj l_e83 l_j83 j83_target hu₁ hu₂

/-- Label 84 (800). -/
theorem Pr.exit84 {u₁ u₂ : Cpu} (hu₁ : At e₁ 800 u₁) (hu₂ : At e₂ 800 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.exit_mj l_e84 l_j84 j84_target hu₁ hu₂

/-- Label 85 (807): one `mov`, then label 99. -/
theorem Pr.exit85 {u₁ u₂ : Cpu} (hu₁ : At e₁ 807 u₁) (hu₂ : At e₂ 807 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ :=
  pr.mov_two l_e85 hu₁ hu₂

/-- Label 79 (768): `xor %eax, %eax; jmp 99f`. -/
theorem Pr.exit79 {u₁ u₂ : Cpu} (hu₁ : At e₁ 768 u₁) (hu₂ : At e₂ 768 u₂) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ := by
  obtain ⟨t₁, z₁, p₁, a₁⟩ := pr.h₁.ok0_piece hu₁
  obtain ⟨t₂, z₂, p₂, a₂⟩ := pr.h₂.ok0_piece hu₂
  have T1 : BTwo e₁ e₂ m₁ m₂ a u₁ z₁ u₂ z₂ :=
    BTwo.one pr.E p₁ p₂ l_ok0 hu₁.rip hu₂.rip hu₁.live hu₂.live hu₁.text hu₂.text rfl
      (by simp [ok0, accessOf_binRegReg])
  obtain ⟨h₁, h₂, T2, b₁, b₂⟩ := pr.jmp_two l_j99a (j99a_target _) (j99a_target _) (by decide) a₁ a₂
  exact ⟨h₁, h₂, T1.append T2, b₁, b₂⟩

end exits

/-- The top slot's agreement of the two memories. -/
theorem Pr.topAgree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a) :
    Frame.SlotAgree m₁ m₂ a.type (descriptorAt m₁ a.type).root (MerkleLinks.topSlot m₁ a.type a.value) := by
  have hv := pr.h₁.desc_valid
  have tv := CallSite.BuildProofCall.top_valid pr.h₁.entry
  have ts := CallSite.BuildProofCall.top_sub pr.h₁.entry
  have da : Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (pr.ag p (Or.inl hp)).symm
  have va : Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (pr.ag p (Or.inr (Or.inl hp))).symm
  exact Frame.SlotAgree.mk hv tv da (Frame.AgreeOn.mono va ts)

set_option maxHeartbeats 1000000 in
/-- One pass from label 30 to its end: both runs end in the same case of `topR m₁ a`. -/
theorem Pieces.pass (H : Pieces) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a) {P : Nat}
    (hP : P ≤ 1) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) {u₁ u₂ : Cpu} (hu₁ : At30 e₁ m₁ a P u₁)
    (hu₂ : At30 e₂ m₂ a P u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ Out e₁ m₁ a P [] v₁ (topR m₁ a) ∧ Out e₂ m₂ a P [] v₂ (topR m₁ a) := by
  obtain ⟨w₁, w₂, T1, A1, A2, lvb⟩ := H.top pr P hu₁ hu₂ hb₁ hb₂
  obtain ⟨l12, lf⟩ := pr.h₁.root_levels
  obtain ⟨v₁, v₂, T2, O1, O2⟩ := H.levels pr P _ lf pr.topAgree hb₁ hb₂ hP hbig₁ hbig₂ A1 A2 lvb
  have hX : proofLevels (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type))
      (refL m₁ a (descriptorAt m₁ a.type).root (MerkleLinks.topSlot m₁ a.type a.value)) (index m₁ a)
      (dOf m₁ a - 0) = topR m₁ a := by rw [Nat.sub_zero (dOf m₁ a)]
  rw [hX] at O1 O2
  exact ⟨v₁, v₂, T1.append T2, O1, O2⟩

/-- From the entry to label 99 in both runs. -/
theorem Pieces.pair99 (H : Pieces) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a e₁.cpu g₁ e₂.cpu g₂ ∧ At e₁ 812 g₁ ∧ At e₂ 812 g₂ := by
  obtain ⟨j, u₁, u₂, T0, H1, H2, hj⟩ := H.head pr
  rcases hj with rfl | rfl | rfl | ⟨rfl, i2, hb₁, hb₂⟩
  · obtain ⟨g₁, g₂, T1, x₁, x₂⟩ := pr.exit82 (pr.h₁.hd_at H1) (pr.h₂.hd_at H2)
    exact ⟨g₁, g₂, T0.append T1, x₁, x₂⟩
  · obtain ⟨g₁, g₂, T1, x₁, x₂⟩ := pr.exit81 (pr.h₁.hd_at H1) (pr.h₂.hd_at H2)
    exact ⟨g₁, g₂, T0.append T1, x₁, x₂⟩
  · obtain ⟨g₁, g₂, T1, x₁, x₂⟩ := pr.exit80 (pr.h₁.hd_at H1) (pr.h₂.hd_at H2)
    exact ⟨g₁, g₂, T0.append T1, x₁, x₂⟩
  obtain ⟨v₁, v₂, Tc, C1, C2⟩ := H.ctx pr H1 H2 hb₁ hb₂ i2
  obtain ⟨w₁, w₂, Tp, O1, O2⟩ := H.pass pr (Nat.zero_le 1) hb₁ hb₂ (fun c => absurd c (by decide))
    (fun c => absurd c (by decide)) C1 C2
  have pre : BTwo e₁ e₂ m₁ m₂ a e₁.cpu w₁ e₂.cpu w₂ := (T0.append Tc).append Tp
  cases hr : topR m₁ a with
  | error c =>
    rw [hr] at O1 O2
    obtain ⟨-, k₁⟩ := O1
    obtain ⟨-, k₂⟩ := O2
    rcases k₁ with ⟨rfl, x₁⟩ | ⟨rfl, x₁⟩ | ⟨rfl, x₁⟩ <;> rcases k₂ with ⟨c₂, x₂⟩ | ⟨c₂, x₂⟩ | ⟨c₂, x₂⟩
    all_goals first
      | exact absurd c₂ (by decide)
      | skip
    · obtain ⟨g₁, g₂, T1, y₁, y₂⟩ := pr.exit83 x₁ x₂
      exact ⟨g₁, g₂, pre.append T1, y₁, y₂⟩
    · obtain ⟨g₁, g₂, T1, y₁, y₂⟩ := pr.exit84 x₁ x₂
      exact ⟨g₁, g₂, pre.append T1, y₁, y₂⟩
    · obtain ⟨g₁, g₂, T1, y₁, y₂⟩ := pr.exit85 x₁ x₂
      exact ⟨g₁, g₂, pre.append T1, y₁, y₂⟩
  | ok rest =>
    rw [hr] at O1 O2
    have A1 : At70 e₁ m₁ a 0 ([] ++ rest) w₁ := O1
    have A2 : At70 e₂ m₂ a 0 ([] ++ rest) w₂ := O2
    obtain ⟨x₁, x₂, Ts, hs⟩ := H.seg0 pr hb₁ hb₂ A1 A2
    rcases hs with ⟨-, -, s₁, s₂⟩ | ⟨big₁, big₂, s₁, s₂⟩
    · obtain ⟨g₁, g₂, T1, y₁, y₂⟩ := pr.exit80 s₁ s₂
      exact ⟨g₁, g₂, (pre.append Ts).append T1, y₁, y₂⟩
    · obtain ⟨y₁, y₂, Tq, P1, P2⟩ := H.pass pr (le_refl 1) hb₁ hb₂ (fun _ => big₁) (fun _ => big₂) s₁ s₂
      rw [hr] at P1 P2
      have B1 : At70 e₁ m₁ a 1 ([] ++ rest) y₁ := P1
      have B2 : At70 e₂ m₂ a 1 ([] ++ rest) y₂ := P2
      obtain ⟨z₁, z₂, Tz, q₁, q₂⟩ := H.seg1 pr B1 B2
      obtain ⟨g₁, g₂, T1, r₁, r₂⟩ := pr.exit79 q₁ q₂
      exact ⟨g₁, g₂, (((pre.append Ts).append Tq).append Tz).append T1, r₁, r₂⟩

/-- **`ssz_build_proof` on x86-64: public trace**, from the pieces. -/
theorem publicTrace_of (H : Pieces) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨⟨A₁, hb₁⟩, al₁⟩ := adm₁
  obtain ⟨⟨A₂, hb₂⟩, al₂⟩ := adm₂
  have pr : Pr e₁ e₂ m₁ m₂ a :=
    ⟨⟨ent₁, A₁, hb₁, al₁⟩, ⟨ent₂, A₂, hb₂, al₂⟩, SameEnv.of_public same, fun p hp => agree p hp id⟩
  obtain ⟨g₁, g₂, ⟨tr₁, tr₂, n, P₁, P₂, S⟩, x₁, x₂⟩ := H.pair99 pr
  obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := pr.tail x₁ x₂
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ (P₁.run.append Ry₁) (by rw [P₁.closes]; exact Cy₁)
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ (P₂.run.append Ry₂) (by rw [P₂.closes]; exact Cy₂)
  exact sameRun_of_obs (SameObs.run_app P₁.run P₂.run S Sy) (by simp [P₁.len, P₂.len, Ly])

end Ssz.X86_64.ssz_build_proof
