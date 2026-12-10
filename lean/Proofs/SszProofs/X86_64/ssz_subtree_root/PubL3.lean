import SszProofs.X86_64.ssz_subtree_root.PubL2

/-! The leaf and merge loops of `ssz_subtree_root` in the two runs.

- `Pair n e₁ e₂ m₁ m₂ a`: the fixed context of the two runs (induction hypothesis, both
  `Setup`s at `bS`, both measures, `SameEnv`, agreement on `RdS`).
- `merge_turn_two`, `merge_loop_two`: label 21 in both runs, same `k`, same `j`.
- `leaf_turn_two`, `leaf_loop_two`: label 20 in both runs, same `k`.
The loop states are the one-run states (`LSt`, `MSt`) in each run with the same counters, and
`LvEq` (the first 80 `level` bytes equal in both runs). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- The fixed context of the two runs. -/
structure Pair (n : Nat) (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  J : ∀ n, Joint n
  ih : QP n
  h₁ : Setup e₁ m₁ a (bSub m₁ a)
  h₂ : Setup e₂ m₂ a (bSub m₂ a)
  μ₁ : CallSite.MeasureP.measure4 (D m₁ a) a.node .subtree < n + 1
  μ₂ : CallSite.MeasureP.measure4 (D m₂ a) a.node .subtree < n + 1
  E : SameEnv e₁ e₂
  ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p

/-- `Two` at the bounds `bS`. -/
abbrev T2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) := Two e₁ e₂ m₁ m₂ a (bSub m₁ a) (bSub m₂ a)

theorem Pair.PN {n : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (X : Pair n e₁ e₂ m₁ m₂ a) : PubNums m₁ m₂ a :=
  pubNums X.h₁.entry X.ag

theorem Setup.lvKeep_hash {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N) {j l r : Nat} {u f : Cpu}
    (hp : HashPost e m a j l r u f) : LvKeep a u f := fun i hi => by
  have lf := h.levelFits
  have w : Within a.level 96 (addr (a.level + i)) := by
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  exact hp.2.2.2.2.1 _ (h.level_apart _ w).1 (h.readable_not_stack (h.within_level i (by omega)))
    (h.level_apart _ w).2

section
variable {n : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (X : Pair n e₁ e₂ m₁ m₂ a)
include X

theorem merge_turn_two {u₁ u₂ : Cpu} {k j : Nat} {F₁ F₂ : Frontier} {hc₁ hc₂ : ByteArray}
    (s₁ : MSt e₁ m₁ a u₁ k j F₁ hc₁) (s₂ : MSt e₂ m₂ a u₂ k j F₂ hc₂)
    (pc₁ : u₁.rip = pcAt e₁.link 0xff) (pc₂ : u₂.rip = pcAt e₂.link 0xff)
    (hk : k < mm m₁ a) (hj : j < 64) (hjd : j ≤ dp m₁ a) (hb : k.testBit j = true) (lv : LvEq a u₁ u₂) :
    ∃ v₁ v₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ MSt e₁ m₁ a v₁ k (j + 1) F₁ (hashPair (F₁ j) hc₁) ∧
      MSt e₂ m₂ a v₂ k (j + 1) F₂ (hashPair (F₂ j) hc₂) ∧ v₁.rip = pcAt e₁.link 0xff ∧
      v₂.rip = pcAt e₂.link 0xff ∧ LvEq a v₁ v₂ := by
  have PN := X.PN
  have hk₂ : k < mm m₂ a := by rw [PN.mm_eq]; exact hk
  have hjd₂ : j ≤ dp m₂ a := by rw [PN.dp]; exact hjd
  obtain ⟨a₁, P1, M1, r1, rdi1, rsi1, rdx1, rcx1, mem1⟩ := X.h₁.merge_pre_x s₁ pc₁ hk hj hjd hb
  obtain ⟨a₂, P2, M2, r2, rdi2, rsi2, rdx2, rcx2, mem2⟩ := X.h₂.merge_pre_x s₂ pc₂ hk₂ hj hjd₂ hb
  have T1 : T2 e₁ e₂ m₁ m₂ a u₁ a₁ u₂ a₂ := Two.of_xp X.E P1 P2 (by rw [fs_same X.E])
  rw [PN.hN_eq] at rdx2
  obtain ⟨f₁, f₂, TH, H₁, H₂⟩ := hash_two X.h₁ X.h₂ X.E X.ag 0x11f 0xfffffffffffff99c l_callM (by decide) _ l_incJ
    rfl (by decide) (subtreeSlotAt a.work j) (hN m₁ a) M1.l.core M2.l.core r1 r2 (X.h₁.slot_node j hjd)
    X.h₁.h_node (X.h₂.slot_node j hjd₂) (by rw [← PN.hN_eq]; exact X.h₂.h_node) rdi1 rsi1 rdx1 rcx1
    rdi2 rsi2 rdx2 rcx2
  have L₁ := X.h₁.lvKeep_hash H₁
  have L₂ := X.h₂.lvKeep_hash H₂
  rw [← PN.hN_eq] at H₂
  have N₁ := X.h₁.mst_hash M1 hjd H₁
  have N₂ := X.h₂.mst_hash M2 hjd₂ H₂
  obtain ⟨v₁, Q1, V1, rv1, off1⟩ := X.h₁.merge_post_x N₁ H₁.2.1
  obtain ⟨v₂, Q2, V2, rv2, off2⟩ := X.h₂.merge_post_x N₂ H₂.2.1
  have T3 : T2 e₁ e₂ m₁ m₂ a f₁ v₁ f₂ v₂ := Two.of_xp X.E Q1 Q2 (by rw [fs_same X.E])
  refine ⟨v₁, v₂, T1.append (TH.append T3), V1, V2, rv1, rv2, ?_⟩
  exact ((lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)).keep L₁ L₂).keep (X.h₁.lvKeep_off off1)
    (X.h₂.lvKeep_off off2)

theorem merge_loop_two (q : Nat) : ∀ {u₁ u₂ : Cpu} {k j : Nat} {F₁ F₂ : Frontier} {hc₁ hc₂ : ByteArray},
    q + j = 64 → MSt e₁ m₁ a u₁ k j F₁ hc₁ → MSt e₂ m₂ a u₂ k j F₂ hc₂ →
    u₁.rip = pcAt e₁.link 0xff → u₂.rip = pcAt e₂.link 0xff → k < mm m₁ a →
    (∀ i < j, k.testBit i = true) → LvEq a u₁ u₂ →
    ∃ v₁ v₂ j' G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ MSt e₁ m₁ a v₁ k j' G₁ g₁ ∧
      MSt e₂ m₂ a v₂ k j' G₂ g₂ ∧ v₁.rip = pcAt e₁.link 0x12b ∧ v₂.rip = pcAt e₂.link 0x12b ∧
      j' ≤ dp m₁ a ∧ LvEq a v₁ v₂ := by
  induction q with
  | zero =>
    intro u₁ u₂ k j F₁ F₂ hc₁ hc₂ hn s₁ s₂ pc₁ pc₂ hk bits lv
    have := (X.h₁.bits_bound hk bits).1
    omega
  | succ q ih =>
    intro u₁ u₂ k j F₁ F₂ hc₁ hc₂ hn s₁ s₂ pc₁ pc₂ hk bits lv
    have PN := X.PN
    have hk₂ : k < mm m₂ a := by rw [PN.mm_eq]; exact hk
    obtain ⟨hj, hjd⟩ := X.h₁.bits_bound hk bits
    cases hb : k.testBit j with
    | false =>
      obtain ⟨v₁, P1, M1, -, r1, mem1⟩ := X.h₁.test21_x s₁ pc₁ hk hj
      obtain ⟨v₂, P2, M2, -, r2, mem2⟩ := X.h₂.test21_x s₂ pc₂ hk₂ hj
      rw [hb, if_neg (by decide)] at r1 r2
      exact ⟨v₁, v₂, j, F₁, F₂, hc₁, hc₂, Two.of_xp X.E P1 P2 (by rw [fs_same X.E]), M1, M2, r1, r2, hjd,
        lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)⟩
    | true =>
      obtain ⟨v₁, v₂, T, M1, M2, r1, r2, lv'⟩ := merge_turn_two X s₁ s₂ pc₁ pc₂ hk hj hjd hb lv
      obtain ⟨w₁, w₂, j', G₁, G₂, g₁, g₂, T', N1, N2, q1, q2, hd, lv''⟩ := ih (j := j + 1) (by omega) M1 M2 r1 r2 hk
        (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact bits i hi
          · rw [hi]; exact hb) lv'
      exact ⟨w₁, w₂, j', G₁, G₂, g₁, g₂, T.append T', N1, N2, q1, q2, hd, lv''⟩

theorem leaf_turn_two {u₁ u₂ : Cpu} {k : Nat} {F₁ F₂ : Frontier} {hv₁ hv₂ : ByteArray}
    (s₁ : LSt e₁ m₁ a u₁ k F₁ hv₁) (s₂ : LSt e₂ m₂ a u₂ k F₂ hv₂)
    (pc₁ : u₁.rip = pcAt e₁.link 0xc7) (pc₂ : u₂.rip = pcAt e₂.link 0xc7) (hk : k < mm m₁ a) (lv : LvEq a u₁ u₂) :
    ∃ v₁ v₂ G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LSt e₁ m₁ a v₁ (k + 1) G₁ g₁ ∧
      LSt e₂ m₂ a v₂ (k + 1) G₂ g₂ ∧ v₁.rip = pcAt e₁.link 0xc7 ∧ v₂.rip = pcAt e₂.link 0xc7 ∧ LvEq a v₁ v₂ := by
  have PN := X.PN
  have hk₂ : k < mm m₂ a := by rw [PN.mm_eq]; exact hk
  -- label 20 test
  obtain ⟨a₁, P1, A1, r1, mem1⟩ := X.h₁.test20_x s₁ pc₁ (by omega)
  obtain ⟨a₂, P2, A2, r2, mem2⟩ := X.h₂.test20_x s₂ pc₂ (by omega)
  rw [if_pos hk] at r1
  rw [if_pos hk₂] at r2
  have T1 : T2 e₁ e₂ m₁ m₂ a u₁ a₁ u₂ a₂ := Two.of_xp X.E P1 P2 (by rw [fs_same X.E])
  have lv1 := lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)
  -- the leaf block
  obtain ⟨b₁, Q1, B1, rb1, rdi1, rsi1, rdx1, rcx1, r81, sx1, off1⟩ := X.h₁.leafB_x A1 r1
  obtain ⟨b₂, Q2, B2, rb2, rdi2, rsi2, rdx2, rcx2, r82, sx2, off2⟩ := X.h₂.leafB_x A2 r2
  have T2' : T2 e₁ e₂ m₁ m₂ a a₁ b₁ a₂ b₂ := Two.of_xp X.E Q1 Q2 (by simp only [fs_same X.E])
  have lv2 := lv1.keep (X.h₁.lvKeep_off off1) (X.h₂.lvKeep_off off2)
  -- the leaf call
  obtain ⟨f₁, f₂, TL, ⟨cf₁, rf₁, gf₁, hf₁, frf₁, slf₁, wkf₁⟩, ⟨cf₂, rf₂, gf₂, hf₂, frf₂, slf₂, wkf₂⟩, lv3⟩ :=
    leaf_two X.J n X.ih X.h₁ X.h₂ X.μ₁ X.μ₂ X.E X.ag B1.core B2.core rb1 rb2 k hk hk₂ rdi1 rsi1 rdx1 rcx1 r81
      rdi2 rsi2 rdx2 rcx2 r82 sx1 sx2 lv2
  have L₁ : LSt e₁ m₁ a f₁ k F₁ (leafF m₁ a (lo0 m₁ a + k)) :=
    ⟨cf₁, by rw [gf₁ .rbp (by simp [calleeSaved])]; exact B1.rbp, frf₁ F₁ B1.fr, hf₁,
      fun i hi => by rw [wkf₁ i hi]; exact B1.wz i hi⟩
  have L₂ : LSt e₂ m₂ a f₂ k F₂ (leafF m₂ a (lo0 m₂ a + k)) :=
    ⟨cf₂, by rw [gf₂ .rbp (by simp [calleeSaved])]; exact B2.rbp, frf₂ F₂ B2.fr, hf₂,
      fun i hi => by rw [wkf₂ i hi]; exact B2.wz i hi⟩
  -- `j := 0`
  obtain ⟨c₁, R1, C1, rc1, offc1⟩ := X.h₁.j0_x L₁ rf₁
  obtain ⟨c₂, R2, C2, rc2, offc2⟩ := X.h₂.j0_x L₂ rf₂
  have T4 : T2 e₁ e₂ m₁ m₂ a f₁ c₁ f₂ c₂ := Two.of_xp X.E R1 R2 (by rw [fs_same X.E])
  have lv4 := (show LvEq a f₁ f₂ from lv3).keep (X.h₁.lvKeep_off offc1) (X.h₂.lvKeep_off offc2)
  -- label 21
  obtain ⟨d₁, d₂, j', G₁, G₂, g₁, g₂, T5, D1, D2, rd1, rd2, hd, lv5⟩ :=
    merge_loop_two X 64 (j := 0) rfl C1 C2 rc1 rc2 hk (fun i hi => absurd hi (by omega)) lv4
  -- the store
  obtain ⟨_, k64⟩ := X.h₁.k_lt k hk
  have hd₂ : j' ≤ dp m₂ a := by rw [PN.dp]; exact hd
  obtain ⟨v₁, S1, V1, rv1, offv1⟩ := X.h₁.store_part_x D1 rd1 hd (by omega)
  obtain ⟨v₂, S2, V2, rv2, offv2⟩ := X.h₂.store_part_x D2 rd2 hd₂ (by omega)
  have T6 : T2 e₁ e₂ m₁ m₂ a d₁ v₁ d₂ v₂ := Two.of_xp X.E S1 S2 (by rw [fs_same X.E, PN.hN_eq])
  have lk₁ : LvKeep a d₁ v₁ := X.h₁.lvKeep_work (fun p ns nw => offv1 p (fun w => nw (by
    have := X.h₁.workFits
    obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := X.h₁.work_split
    unfold Within subtreeSlotAt at *; omega)))
  have lk₂ : LvKeep a d₂ v₂ := X.h₂.lvKeep_work (fun p ns nw => offv2 p (fun w => nw (by
    have := X.h₂.workFits
    obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := X.h₂.work_split
    have hd' := hd₂
    unfold Within subtreeSlotAt at *; omega)))
  exact ⟨v₁, v₂, _, _, _, _, T1.append (T2'.append (TL.append (T4.append (T5.append T6)))), V1, V2, rv1, rv2,
    lv5.keep lk₁ lk₂⟩

theorem leaf_loop_two (q : Nat) : ∀ {u₁ u₂ : Cpu} {k : Nat} {F₁ F₂ : Frontier} {hv₁ hv₂ : ByteArray},
    q + k = mm m₁ a → LSt e₁ m₁ a u₁ k F₁ hv₁ → LSt e₂ m₂ a u₂ k F₂ hv₂ →
    u₁.rip = pcAt e₁.link 0xc7 → u₂.rip = pcAt e₂.link 0xc7 → LvEq a u₁ u₂ →
    ∃ v₁ v₂ G₁ G₂ g₁ g₂, T2 e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LSt e₁ m₁ a v₁ (mm m₁ a) G₁ g₁ ∧
      LSt e₂ m₂ a v₂ (mm m₁ a) G₂ g₂ ∧ v₁.rip = pcAt e₁.link 0x15e ∧ v₂.rip = pcAt e₂.link 0x15e ∧
      LvEq a v₁ v₂ := by
  induction q with
  | zero =>
    intro u₁ u₂ k F₁ F₂ hv₁ hv₂ hn s₁ s₂ pc₁ pc₂ lv
    have PN := X.PN
    obtain ⟨a₁, P1, A1, r1, mem1⟩ := X.h₁.test20_x s₁ pc₁ (by omega)
    obtain ⟨a₂, P2, A2, r2, mem2⟩ := X.h₂.test20_x s₂ pc₂ (by rw [PN.mm_eq]; omega)
    rw [if_neg (by omega)] at r1
    rw [if_neg (by rw [PN.mm_eq]; omega)] at r2
    rw [show mm m₁ a = k by omega]
    exact ⟨a₁, a₂, F₁, F₂, hv₁, hv₂, Two.of_xp X.E P1 P2 (by rw [fs_same X.E]), A1, A2, r1, r2,
      lv.keep (LvKeep.of_mem mem1) (LvKeep.of_mem mem2)⟩
  | succ q ih =>
    intro u₁ u₂ k F₁ F₂ hv₁ hv₂ hn s₁ s₂ pc₁ pc₂ lv
    obtain ⟨v₁, v₂, G₁, G₂, g₁, g₂, T, L1, L2, r1, r2, lv'⟩ := leaf_turn_two X s₁ s₂ pc₁ pc₂ (by omega) lv
    obtain ⟨w₁, w₂, H₁, H₂, i₁, i₂, T', M1, M2, q1, q2, lv''⟩ := ih (k := k + 1) (by omega) L1 L2 r1 r2 lv'
    exact ⟨w₁, w₂, H₁, H₂, i₁, i₂, T.append T', M1, M2, q1, q2, lv''⟩

end

end Ssz.X86_64.ssz_subtree_root
