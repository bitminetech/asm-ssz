import SszProofs.X86_64.ssz_subtree_root.PubC2

/-! The closing loop of `ssz_subtree_root` in the two runs: `close_turn_two` (one turn from
0x170, both runs take the same branch: the bit of `m` and the pending flag are equal) and
`close_loop_two` (label 41 to 0x1dc). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

section
variable {n : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (X : Pair n e₁ e₂ m₁ m₂ a)
include X

/-- The zero roots' address is the same in both runs (`ctx` bytes agree). -/
theorem Pair.ctxZero_eq : ctxZero m₂ a.ctx = ctxZero m₁ a.ctx := by
  have cf := X.h₁.ctxFits
  have rg : SameBytes m₁ m₂ (a.ctx + 40) 8 := by
    intro i hi
    symm
    apply X.ag
    refine Or.inl (Or.inr (Or.inl ⟨?_, ?_⟩))
    · unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    · unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  unfold ctxZero
  exact Frame.u64At_same rg

theorem close_turn_two {u₁ u₂ : Cpu} {j : Nat} {F₁ F₂ : Frontier} {hc₁ hc₂ : ByteArray} {p : Bool}
    (s₁ : CSt e₁ m₁ a u₁ j F₁ hc₁ p) (s₂ : CSt e₂ m₂ a u₂ j F₂ hc₂ p)
    (pc₁ : u₁.rip = pcAt e₁.link 0x170) (pc₂ : u₂.rip = pcAt e₂.link 0x170) (hj : j < dp m₁ a)
    (lv : LvEq a u₁ u₂) :
    ∃ v₁ v₂ p' G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ CSt e₁ m₁ a v₁ (j + 1) G₁ g₁ p' ∧
      CSt e₂ m₂ a v₂ (j + 1) G₂ g₂ p' ∧ v₁.rip = pcAt e₁.link 0x169 ∧ v₂.rip = pcAt e₂.link 0x169 ∧
      LvEq a v₁ v₂ := by
  have PN := X.PN
  have hj₂ : j < dp m₂ a := by rw [PN.dp]; exact hj
  have d64 := X.h₁.depth_le64
  have CZ := X.ctxZero_eq
  obtain ⟨a₁, P1, A1, r1, mem1⟩ := X.h₁.bit41_x s₁ pc₁ hj
  obtain ⟨a₂, P2, A2, r2, mem2⟩ := X.h₂.bit41_x s₂ pc₂ hj₂
  have T1 : T2 e₁ e₂ m₁ m₂ a u₁ a₁ u₂ a₂ := Two.of_xp X.E P1 P2 (by rw [fs_same X.E])
  have lv1 := lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)
  rw [PN.mm_eq] at r2
  suffices H : ∃ v₁ v₂ p' G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a a₁ v₁ a₂ v₂ ∧ CSt e₁ m₁ a v₁ (j + 1) G₁ g₁ p' ∧
      CSt e₂ m₂ a v₂ (j + 1) G₂ g₂ p' ∧ v₁.rip = pcAt e₁.link 0x169 ∧ v₂.rip = pcAt e₂.link 0x169 ∧
      LvEq a v₁ v₂ by
    obtain ⟨v₁, v₂, p', G₁, G₂, g₁, g₂, T, rest⟩ := H
    exact ⟨v₁, v₂, p', G₁, G₂, g₁, g₂, T1.append T, rest⟩
  cases hb : (mm m₁ a).testBit j
  · rw [hb, if_neg (by decide)] at r1 r2
    cases p
    · obtain ⟨v₁, Q1, V1, rv1, mv1⟩ := X.h₁.clearF_x A1 r1
      obtain ⟨v₂, Q2, V2, rv2, mv2⟩ := X.h₂.clearF_x A2 r2
      exact ⟨v₁, v₂, false, _, _, _, _, Two.of_xp X.E Q1 Q2 (by rw [fs_same X.E]), V1, V2, rv1, rv2,
        lv1.keep (LvKeep.of_mem mv1) (LvKeep.of_mem mv2)⟩
    · obtain ⟨b₁, Q1, B1, rb1, rdi1, rsi1, rdx1, rcx1, mb1⟩ := X.h₁.clearT_x A1 r1 hj
      obtain ⟨b₂, Q2, B2, rb2, rdi2, rsi2, rdx2, rcx2, mb2⟩ := X.h₂.clearT_x A2 r2 hj₂
      have TQ : T2 e₁ e₂ m₁ m₂ a a₁ b₁ a₂ b₂ := Two.of_xp X.E Q1 Q2 (by rw [fs_same X.E])
      rw [PN.hN_eq] at rsi2
      rw [CZ] at rdx2
      obtain ⟨f₁, f₂, TH, H₁, H₂⟩ := hash_two X.h₁ X.h₂ X.E X.ag 0x1d2 _ l_callQ (by decide) _ l_inc41 rfl
        (by decide) (hN m₁ a) (ctxZero m₁ a.ctx + 32 * j) B1.l.core B2.l.core rb1 rb2 X.h₁.h_node
        (X.h₁.zero_node j (by omega)) (by rw [← PN.hN_eq]; exact X.h₂.h_node)
        (by rw [← CZ]; exact X.h₂.zero_node j (by omega)) rdi1 rsi1 rdx1 rcx1 rdi2 rsi2 rdx2 rcx2
      have C1 := X.h₁.cst_hash B1 H₁
      have C2 := X.h₂.cst_hash B2 H₂
      obtain ⟨v₁, R1, V1, rv1, mv1⟩ := X.h₁.close_inc_x C1 H₁.2.1
      obtain ⟨v₂, R2, V2, rv2, mv2⟩ := X.h₂.close_inc_x C2 H₂.2.1
      exact ⟨v₁, v₂, true, _, _, _, _, TQ.append (TH.append (Two.of_xp X.E R1 R2 rfl)), V1, V2, rv1, rv2,
        ((lv1.keep (LvKeep.of_mem mb1) (LvKeep.of_mem mb2)).keep (X.h₁.lvKeep_hash H₁)
          (X.h₂.lvKeep_hash H₂)).keep (LvKeep.of_mem mv1) (LvKeep.of_mem mv2)⟩
  · rw [hb, if_pos rfl] at r1 r2
    cases p
    · obtain ⟨b₁, Q1, B1, rb1, rdi1, rsi1, rdx1, rcx1, mb1⟩ := X.h₁.setF_x A1 r1 hj
      obtain ⟨b₂, Q2, B2, rb2, rdi2, rsi2, rdx2, rcx2, mb2⟩ := X.h₂.setF_x A2 r2 hj₂
      have TQ : T2 e₁ e₂ m₁ m₂ a a₁ b₁ a₂ b₂ := Two.of_xp X.E Q1 Q2 (by rw [fs_same X.E])
      rw [CZ] at rdx2
      obtain ⟨f₁, f₂, TH, H₁, H₂⟩ := hash_two X.h₁ X.h₂ X.E X.ag 0x1af _ l_callP (by decide) _ l_jmpP2 rfl
        (by decide) (subtreeSlotAt a.work j) (ctxZero m₁ a.ctx + 32 * j) B1.l.core B2.l.core rb1 rb2
        (X.h₁.slot_node j (by omega)) (X.h₁.zero_node j (by omega)) (X.h₂.slot_node j (by omega))
        (by rw [← CZ]; exact X.h₂.zero_node j (by omega)) rdi1 rsi1 rdx1 rcx1 rdi2 rsi2 rdx2 rcx2
      have C1 := X.h₁.cst_hash B1 H₁
      have C2 := X.h₂.cst_hash B2 H₂
      obtain ⟨v₁, R1, V1, rv1, mv1⟩ := X.h₁.set_post_x C1 H₁.2.1
      obtain ⟨v₂, R2, V2, rv2, mv2⟩ := X.h₂.set_post_x C2 H₂.2.1
      exact ⟨v₁, v₂, true, _, _, _, _, TQ.append (TH.append (Two.of_xp X.E R1 R2 rfl)), V1, V2, rv1, rv2,
        ((lv1.keep (X.h₁.lvKeep_off mb1) (X.h₂.lvKeep_off mb2)).keep (X.h₁.lvKeep_hash H₁)
          (X.h₂.lvKeep_hash H₂)).keep (LvKeep.of_mem mv1) (LvKeep.of_mem mv2)⟩
    · obtain ⟨b₁, Q1, B1, rb1, rdi1, rsi1, rdx1, rcx1, mb1⟩ := X.h₁.setT_x A1 r1 hj
      obtain ⟨b₂, Q2, B2, rb2, rdi2, rsi2, rdx2, rcx2, mb2⟩ := X.h₂.setT_x A2 r2 hj₂
      have TQ : T2 e₁ e₂ m₁ m₂ a a₁ b₁ a₂ b₂ := Two.of_xp X.E Q1 Q2 (by rw [fs_same X.E])
      rw [PN.hN_eq] at rdx2
      obtain ⟨f₁, f₂, TH, H₁, H₂⟩ := hash_two X.h₁ X.h₂ X.E X.ag 0x1af _ l_callP (by decide) _ l_jmpP2 rfl
        (by decide) (subtreeSlotAt a.work j) (hN m₁ a) B1.l.core B2.l.core rb1 rb2
        (X.h₁.slot_node j (by omega)) X.h₁.h_node (X.h₂.slot_node j (by omega))
        (by rw [← PN.hN_eq]; exact X.h₂.h_node) rdi1 rsi1 rdx1 rcx1 rdi2 rsi2 rdx2 rcx2
      have C1 := X.h₁.cst_hash B1 H₁
      have C2 := X.h₂.cst_hash B2 H₂
      obtain ⟨v₁, R1, V1, rv1, mv1⟩ := X.h₁.set_post_x C1 H₁.2.1
      obtain ⟨v₂, R2, V2, rv2, mv2⟩ := X.h₂.set_post_x C2 H₂.2.1
      exact ⟨v₁, v₂, true, _, _, _, _, TQ.append (TH.append (Two.of_xp X.E R1 R2 rfl)), V1, V2, rv1, rv2,
        ((lv1.keep (LvKeep.of_mem mb1) (LvKeep.of_mem mb2)).keep (X.h₁.lvKeep_hash H₁)
          (X.h₂.lvKeep_hash H₂)).keep (LvKeep.of_mem mv1) (LvKeep.of_mem mv2)⟩

theorem close_loop_two (q : Nat) : ∀ {u₁ u₂ : Cpu} {j : Nat} {F₁ F₂ : Frontier} {hc₁ hc₂ : ByteArray} {p : Bool},
    q + j = dp m₁ a → CSt e₁ m₁ a u₁ j F₁ hc₁ p → CSt e₂ m₂ a u₂ j F₂ hc₂ p →
    u₁.rip = pcAt e₁.link 0x169 → u₂.rip = pcAt e₂.link 0x169 → LvEq a u₁ u₂ →
    ∃ v₁ v₂ p' G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ CSt e₁ m₁ a v₁ (dp m₁ a) G₁ g₁ p' ∧
      CSt e₂ m₂ a v₂ (dp m₂ a) G₂ g₂ p' ∧ v₁.rip = pcAt e₁.link 0x1dc ∧ v₂.rip = pcAt e₂.link 0x1dc ∧
      LvEq a v₁ v₂ := by
  have PN := X.PN
  induction q with
  | zero =>
    intro u₁ u₂ j F₁ F₂ hc₁ hc₂ p hn s₁ s₂ pc₁ pc₂ lv
    obtain ⟨a₁, P1, A1, r1, mem1⟩ := X.h₁.test41_x s₁ pc₁ (by omega)
    obtain ⟨a₂, P2, A2, r2, mem2⟩ := X.h₂.test41_x s₂ pc₂ (by rw [PN.dp]; omega)
    rw [if_neg (by omega)] at r1
    rw [if_neg (by rw [PN.dp]; omega)] at r2
    rw [show dp m₁ a = j by omega]
    rw [show dp m₂ a = j by rw [PN.dp]; omega]
    exact ⟨a₁, a₂, p, F₁, F₂, hc₁, hc₂, Two.of_xp X.E P1 P2 (by rw [fs_same X.E]), A1, A2, r1, r2,
      lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)⟩
  | succ q ih =>
    intro u₁ u₂ j F₁ F₂ hc₁ hc₂ p hn s₁ s₂ pc₁ pc₂ lv
    obtain ⟨a₁, P1, A1, r1, mem1⟩ := X.h₁.test41_x s₁ pc₁ (by omega)
    obtain ⟨a₂, P2, A2, r2, mem2⟩ := X.h₂.test41_x s₂ pc₂ (by rw [PN.dp]; omega)
    rw [if_pos (by omega)] at r1
    rw [if_pos (by rw [PN.dp]; omega)] at r2
    obtain ⟨v₁, v₂, p', G₁, G₂, g₁, g₂, T, V1, V2, rv1, rv2, lv'⟩ :=
      close_turn_two X A1 A2 r1 r2 (by omega) (lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2))
    obtain ⟨w₁, w₂, p'', H₁, H₂, i₁, i₂, T', W1, W2, q1, q2, lv''⟩ := ih (j := j + 1) (by omega) V1 V2 rv1 rv2 lv'
    exact ⟨w₁, w₂, p'', H₁, H₂, i₁, i₂, (Two.of_xp X.E P1 P2 (by rw [fs_same X.E])).append (T.append T'), W1, W2,
      q1, q2, lv''⟩

end

end Ssz.X86_64.ssz_subtree_root
