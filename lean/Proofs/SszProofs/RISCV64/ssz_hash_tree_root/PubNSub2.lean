import SszProofs.RISCV64.ssz_hash_tree_root.PubNSub1

/-! Copy of ssz_subtree_root/PubLoopR.lean, PubCloseR.lean, PubMain.lean. Generated copy of the named file with the narrow sets: same proofs, suffixed names. -/


namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier)
open Ssz.RISCV64 (routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (leafArgs hashArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- A block with one hash call in the two runs. -/
theorem threeNw (P : PCNw b e₁ e₂ m₁ m₂ a) {u₁ s₁ o₁ v₁ u₂ s₂ o₂ v₂ : CPU} {c₁ c₂ : Env} {t₁ t₂ : List Event}
    {A1 A1' A3 A3' : List Access} {n1 n3 : Nat} {args : Ssz.Contract.HashPair.Args}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 s₁ 0 A1 n1 [])
    (cg₁ : Seg e₁.base e₁.cpu.mem s₁ 0 o₁ 0 ([.fetch s₁.pc 4] ++ Machine.accesses t₁) (1 + t₁.length)
      (Machine.calleeName e₁.base (routineBase e₁.base Image.ssz_hash_pair) :: Machine.calls e₁.base t₁))
    (f₁ : Seg e₁.base e₁.cpu.mem o₁ 0 v₁ 0 A3 n3 [])
    (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 s₂ 0 A1' n1 [])
    (cg₂ : Seg e₂.base e₂.cpu.mem s₂ 0 o₂ 0 ([.fetch s₂.pc 4] ++ Machine.accesses t₂) (1 + t₂.length)
      (Machine.calleeName e₂.base (routineBase e₂.base Image.ssz_hash_pair) :: Machine.calls e₂.base t₂))
    (f₂ : Seg e₂.base e₂.cpu.mem o₂ 0 v₂ 0 A3' n3 [])
    (hA1 : A1' = A1) (hA3 : A3' = A3) (pc : s₁.pc = s₂.pc)
    (cb₁ : c₁.base = e₁.base) (cb₂ : c₂.base = e₂.base) (csp₁ : c₁.cpu.reg 2 = sp1 e₁) (csp₂ : c₂.cpu.reg 2 = sp1 e₂)
    (ad₁ : ssz_hash_pair.Adm c₁ (fun p => s₁.mem.read8 p) args) (ad₂ : ssz_hash_pair.Adm c₂ (fun p => s₂.mem.read8 p) args)
    (en₁ : Ssz.Contract.HashPair.entry (fun p => s₁.mem.read8 p) args)
    (en₂ : Ssz.Contract.HashPair.entry (fun p => s₂.mem.read8 p) args)
    (sh₁ : Ssz.Contract.HashPair.sha (fun p => s₁.mem.read8 p) args = ctxSha m₁ a.ctx)
    (sh₂ : Ssz.Contract.HashPair.sha (fun p => s₂.mem.read8 p) args = ctxSha m₂ a.ctx)
    (ru₁ : runCall e₁.base c₁.cpu 0 t₁.length = some (o₁, t₁)) (ru₂ : runCall e₂.base c₂.cpu 0 t₂.length = some (o₂, t₂)) :
    TwoNw e₁ e₂ u₁ v₁ u₂ v₂ := by
  have S := ssz_hash_pair.hash_same en₁ en₂ ad₁ ad₂ (by rw [cb₁, cb₂, P.hB]) (by rw [csp₁, csp₂, P.sp1_eqNw])
    (by rw [sh₁, sh₂, P.sha_eqNw]) (by rw [cb₁]; exact ru₁) (by rw [cb₂]; exact ru₂)
  rw [cb₁] at S
  exact ((TwoNw.of g₁ g₂ hA1 rfl).trans (TwoNw.call P.hB pc cg₁ cg₂ S)).trans (TwoNw.of f₁ f₂ hA3 rfl)

theorem lo_lt₂Nw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) : lo m₂ a < cnt m₂ a := by
  rw [P.lo_eqNw, P.cnt_eqNw]; exact hlt

/-- **The merge loop in the two runs.** -/
theorem mergeTwoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {r0₁ r0₂ : Frontier × ByteArray} {k : Nat}
    {Fk₁ Fk₂ : Frontier} :
    ∀ n j u₁ u₂, 64 - j = n → AtM b e₁ m₁ a r0₁ k j Fk₁ u₁ → AtM b e₂ m₂ a r0₂ k j Fk₂ u₂ → LvEqNw a u₁ u₂ →
      ∃ v₁ v₂, TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (k + 1) v₁ ∧ AtL b e₂ m₂ a r0₂ (k + 1) v₂ ∧
        LvEqNw a v₁ v₂ := by
  have hlt₂ := lo_lt₂Nw P hlt
  intro n
  induction n with
  | zero =>
    intro j u₁ u₂ hn h₁ h₂ lv
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := mergeHashT_x P.ent₁ P.adm₁ P.hb hlt h₁ hbit
      omega
    · obtain ⟨v₁, g₁, -, -, H₁, l₁⟩ := mergeEndT_x P.ent₁ P.adm₁ (by have := P.hb; omega) hlt h₁ (by omega)
      obtain ⟨v₂, g₂, -, -, H₂, l₂⟩ := mergeEndT_x P.ent₂ P.adm₂ (by have := P.hb; omega) hlt₂ h₂ (by omega)
      exact ⟨v₁, v₂, TwoNw.of g₁ g₂ (by simp only [mergeEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eqNw]) rfl, H₁, H₂,
        fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi⟩
  | succ n ih =>
    intro j u₁ u₂ hn h₁ h₂ lv
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, pc₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, l₁, g₁, cg₁, f₁, hj, H₁⟩ :=
        mergeHashT_x P.ent₁ P.adm₁ P.hb hlt h₁ hbit
      obtain ⟨s₂, o₂, v₂, c₂, t₂, pc₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, l₂, g₂, cg₂, f₂, -, H₂⟩ :=
        mergeHashT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hbit
      rw [P.hN_eqNw, P.hargs_eqNw] at ad₂ en₂ sh₂
      have T := threeNw P g₁ cg₁ f₁ g₂ cg₂ f₂ (by simp only [mergeHashT_x_A1, sp1, ← P.hB, ← P.hSP])
        (by simp only [mergeHashT_x_A2, sp1, ← P.hB, ← P.hSP]) (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂
        ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂
      obtain ⟨w₁, w₂, T', L₁, L₂, lw⟩ := ih (j + 1) v₁ v₂ (by omega) H₁ H₂
        (fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi)
      exact ⟨w₁, w₂, T.trans T', L₁, L₂, lw⟩
    · obtain ⟨v₁, g₁, -, -, H₁, l₁⟩ := mergeEndT_x P.ent₁ P.adm₁ (by have := P.hb; omega) hlt h₁ (by omega)
      obtain ⟨v₂, g₂, -, -, H₂, l₂⟩ := mergeEndT_x P.ent₂ P.adm₂ (by have := P.hb; omega) hlt₂ h₂ (by omega)
      exact ⟨v₁, v₂, TwoNw.of g₁ g₂ (by simp only [mergeEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eqNw]) rfl, H₁, H₂,
        fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi⟩

/-- The leaf's step hypothesis of the two-run induction. -/
abbrev PubLeafNw (b : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
    ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubLn (b - 128) mc ac

/-- **One leaf turn in the two runs.** -/
theorem turnTwoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) (eqL₁ : LeafEq b m₁ a) (eqL₂ : LeafEq b m₂ a)
    (pubL : PubLeafNw b m₁ a) {r0₁ r0₂ : Frontier × ByteArray} {k : Nat} {u₁ u₂ : CPU}
    (h₁ : AtL b e₁ m₁ a r0₁ k u₁) (h₂ : AtL b e₂ m₂ a r0₂ k u₂) (lv : LvEqNw a u₁ u₂) (hk : k < mm m₁ a) :
    ∃ v₁ v₂, TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (k + 1) v₁ ∧ AtL b e₂ m₂ a r0₂ (k + 1) v₂ ∧
      LvEqNw a v₁ v₂ := by
  have hlt₂ := lo_lt₂Nw P hlt
  obtain ⟨s₁, o₁, v₁, c₁, t₁, pc₁, M₁, w₁, ls₁, cb₁, csp₁, ad₁, en₁, ru₁, k₁, r₁, lo₁, g₁, cg₁, f₁, H₁⟩ :=
    turnLeafT_x P.ent₁ P.adm₁ P.hb hlt eqL₁ h₁ hk
  obtain ⟨s₂, o₂, v₂, c₂, t₂, pc₂, M₂, w₂, ls₂, cb₂, csp₂, ad₂, en₂, ru₂, k₂, r₂, lo₂, g₂, cg₂, f₂, H₂⟩ :=
    turnLeafT_x P.ent₂ P.adm₂ P.hb hlt₂ eqL₂ h₂ (by rw [P.mm_eqNw]; exact hk)
  have hsp : (sp1 e₂).toNat = (sp1 e₁).toNat := by rw [P.sp1_eqNw]
  rw [hsp, P.args_eqNw] at ad₂ en₂ r₂
  have ag := rdL_twoNw P M₁ M₂ w₁ w₂ ls₁ ls₂ lv
  have hD : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun q => s₁.mem.read8 q) :=
    fun p hp => keptSNw P.ent₁ P.adm₁ M₁.chg (Or.inl hp)
  have S := pubL _ _ en₁ rfl rfl hD (fun q => s₂.mem.read8 q) c₁ c₂ en₂ ad₁ ad₂ (by rw [cb₁, cb₂, P.hB])
    (by rw [csp₁, csp₂, P.sp1_eqNw]) ag _ _ _ _ t₁ t₂ (by rw [cb₁]; exact ru₁) (by rw [cb₂]; exact ru₂)
  rw [cb₁] at S
  have lvO := lv_afterNw rfl en₁ ag r₁ r₂ k₁ k₂ (fun i hi => by rw [ls₁ i hi, ls₂ i hi]; exact lv i hi)
  have lvV : LvEqNw a v₁ v₂ := fun i hi => by rw [lo₁ i hi, lo₂ i hi]; exact lvO i hi
  have T := ((TwoNw.of g₁ g₂ (by simp only [turnLeafT_x_A1, sp1, ← P.hB, ← P.hSP]) rfl).trans
    (TwoNw.call P.hB (by rw [pc₁, pc₂, P.hB]) cg₁ cg₂ S)).trans
    (TwoNw.of f₁ f₂ (by simp only [turnLeafT_x_A2, sp1, ← P.hB, ← P.hSP]) rfl)
  obtain ⟨w₁', w₂', T', L₁, L₂, lw⟩ := mergeTwoNw P hlt 64 0 v₁ v₂ rfl H₁ H₂ lvV
  exact ⟨w₁', w₂', T.trans T', L₁, L₂, lw⟩

/-- **The leaf loop in the two runs.** -/
theorem leafTwoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) (eqL₁ : LeafEq b m₁ a) (eqL₂ : LeafEq b m₂ a)
    (pubL : PubLeafNw b m₁ a) {r0₁ r0₂ : Frontier × ByteArray} :
    ∀ n k u₁ u₂, mm m₁ a - k = n → AtL b e₁ m₁ a r0₁ k u₁ → AtL b e₂ m₂ a r0₂ k u₂ → LvEqNw a u₁ u₂ →
      ∃ v₁ v₂, TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (mm m₁ a) v₁ ∧ AtL b e₂ m₂ a r0₂ (mm m₂ a) v₂ := by
  intro n
  induction n with
  | zero =>
    intro k u₁ u₂ hn h₁ h₂ lv
    have hk : k = mm m₁ a := by have := h₁.hk; omega
    subst hk
    exact ⟨u₁, u₂, TwoNw.refl h₁.mem.auth h₂.mem.auth, h₁, by rw [P.mm_eqNw]; exact h₂⟩
  | succ n ih =>
    intro k u₁ u₂ hn h₁ h₂ lv
    obtain ⟨v₁, v₂, T, h₁', h₂', lv'⟩ := turnTwoNw P hlt eqL₁ eqL₂ pubL h₁ h₂ lv (by omega)
    obtain ⟨w₁, w₂, T', L₁, L₂⟩ := ih (k + 1) v₁ v₂ (by omega) h₁' h₂' lv'
    exact ⟨w₁, w₂, T.trans T', L₁, L₂⟩

end

end Ssz.RISCV64.ssz_subtree_root



namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (Frontier)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes)

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **One closing step in the two runs.** -/
theorem closeStepTwoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {F1₁ F1₂ : Frontier}
    {c0₁ c0₂ : Bool × ByteArray} {j : Nat} {p : Bool} {u₁ u₂ : CPU}
    (h₁ : AtC b e₁ m₁ a F1₁ c0₁ j p u₁) (h₂ : AtC b e₂ m₂ a F1₂ c0₂ j p u₂) (hj : j < dp m₁ a) :
    ∃ v₁ v₂ p', TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtC b e₁ m₁ a F1₁ c0₁ (j + 1) p' v₁ ∧ AtC b e₂ m₂ a F1₂ c0₂ (j + 1) p' v₂ := by
  have hlt₂ := lo_lt₂Nw P hlt
  have hj₂ : j < dp m₂ a := by rw [P.dp_eqNw]; exact hj
  have em : mm m₂ a = mm m₁ a := P.mm_eqNw
  have h2 : mm m₁ a / 2 ^ j % 2 = 0 ∨ mm m₁ a / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  cases p with
  | true =>
    rcases h2 with h2 | h2
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁⟩ :=
        closeCT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂⟩ :=
        closeCT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eqNw, P.zero_eqNw, P.hN_eqNw] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, threeNw P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeCT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by simp only [closeCT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂⟩
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁⟩ :=
        closeBT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂⟩ :=
        closeBT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eqNw, P.zero_eqNw, P.hN_eqNw] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, threeNw P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeBT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by simp only [closeBT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂⟩
  | false =>
    rcases h2 with h2 | h2
    · obtain ⟨v₁, g₁, -, H₁⟩ := closeD_x P.ent₁ P.adm₁ (by have := P.hb; omega) h₁ hj h2
      obtain ⟨v₂, g₂, -, H₂⟩ := closeD_x P.ent₂ P.adm₂ (by have := P.hb; omega) h₂ hj₂ (by rw [em]; exact h2)
      exact ⟨v₁, v₂, false, TwoNw.of g₁ g₂ (by simp only [closeD_x_A, closeTail_x_A, sp1, ← P.hB, ← P.hSP]) rfl, H₁, H₂⟩
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, pc₁, g₁, cg₁, f₁, H₁⟩ :=
        closeAT_x P.ent₁ P.adm₁ P.hb hlt h₁ hj h2
      obtain ⟨s₂, o₂, v₂, c₂, t₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, pc₂, g₂, cg₂, f₂, H₂⟩ :=
        closeAT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hj₂ (by rw [em]; exact h2)
      simp only [P.hargs_eqNw, P.zero_eqNw, P.hN_eqNw] at ad₂ en₂ sh₂
      exact ⟨v₁, v₂, true, threeNw P g₁ cg₁ f₁ g₂ cg₂ f₂
        (by simp only [closeAT_x_A1, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by simp only [closeAT_x_A2, closeTail_x_A, closeJump_x_A, sp1, ← P.hB, ← P.hSP, P.zero_eqNw, P.hN_eqNw, P.dp_eqNw])
        (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂ ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂, H₁, H₂⟩

/-- **The closing loop in the two runs.** -/
theorem closeTwoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {F1₁ F1₂ : Frontier}
    {c0₁ c0₂ : Bool × ByteArray} :
    ∀ n j p u₁ u₂, dp m₁ a - j = n → AtC b e₁ m₁ a F1₁ c0₁ j p u₁ → AtC b e₂ m₂ a F1₂ c0₂ j p u₂ →
      ∃ v₁ v₂ p', TwoNw e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtC b e₁ m₁ a F1₁ c0₁ (dp m₁ a) p' v₁ ∧
        AtC b e₂ m₂ a F1₂ c0₂ (dp m₂ a) p' v₂ := by
  intro n
  induction n with
  | zero =>
    intro j p u₁ u₂ hn h₁ h₂
    have hj : j = dp m₁ a := by have := h₁.hj; omega
    subst hj
    exact ⟨u₁, u₂, p, TwoNw.refl h₁.mem.auth h₂.mem.auth, h₁, by rw [P.dp_eqNw]; exact h₂⟩
  | succ n ih =>
    intro j p u₁ u₂ hn h₁ h₂
    obtain ⟨v₁, v₂, p', T, h₁', h₂'⟩ := closeStepTwoNw P hlt h₁ h₂ (by omega)
    obtain ⟨w₁, w₂, p'', T', L₁, L₂⟩ := ih (j + 1) p' v₁ v₂ (by omega) h₁' h₂'
    exact ⟨w₁, w₂, p'', T.trans T', L₁, L₂⟩

end

end Ssz.RISCV64.ssz_subtree_root



namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Bounds

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The end state with the result (the last part of `subStep`). -/
theorem fin_ofNw (hlt : lo m a < cnt m a) {u1 u2 u4 u5 : CPU} {p : Bool}
    (h2 : AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u1.mem) (Hm m a u1.mem)) (mm m a) u2)
    (h4 : AtC b e m a (Fm m a u2.mem) (closeRun (Fm m a u2.mem) (mm m a) (dp m a) 0 false (Hm m a u2.mem))
      (dp m a) p u4)
    (h5 : AtE b e m a u5)
    (hroot : rootAt (fun q => u5.mem.read8 q) a.out = (if p then Hm m a u4.mem else Fm m a u2.mem (dp m a))) :
    AtFin b e m a u5 := by
  refine ⟨h5.pc, h5.sp, h5.r8, h5.r27, h5.slots, h5.auth, h5.chg, ?_⟩
  refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a 0 _ (Fm m a u1.mem)
    (Hm m a u1.mem)).mpr ⟨rfl, ?_, h5.walk, h5.ws⟩
  rw [hroot]
  exact (res_walk hlt h2.inv h4.inv).symm

end

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two runs from the entry to the end state. -/
theorem key_twoNw (P : PCNw b e₁ e₂ m₁ m₂ a) (eqL₁ : LeafEq b m₁ a) (eqL₂ : LeafEq b m₂ a) (pubL : PubLeafNw b m₁ a) :
    ∃ u₁ u₂, TwoNw e₁ e₂ e₁.cpu u₁ e₂.cpu u₂ ∧ AtFin b e₁ m₁ a u₁ ∧ AtFin b e₂ m₂ a u₂ := by
  have hb := P.hb
  obtain ⟨s₁, g0₁, st₁⟩ := (pre_x P.ent₁ P.adm₁ (by omega)).1 P.adm₁.placed e₁.cpu (st0 P.ent₁ P.adm₁)
  obtain ⟨s₂, g0₂, st₂⟩ := (pre_x P.ent₂ P.adm₂ (by omega)).1 P.adm₂.placed e₂.cpu (st0 P.ent₂ P.adm₂)
  have T0 : TwoNw e₁ e₂ e₁.cpu s₁ e₂.cpu s₂ := TwoNw.of g0₁ g0₂ (by simp only [pre_x_A, ← P.hB, ← P.hSP]) rfl
  by_cases hle : cnt m₁ a ≤ lo m₁ a
  · have hle₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt_eqNw, P.lo_eqNw]; exact hle
    obtain ⟨u₁, g₁, -, f₁⟩ := pathZero_x P.ent₁ P.adm₁ (by omega) hle st₁
    obtain ⟨u₂, g₂, -, f₂⟩ := pathZero_x P.ent₂ P.adm₂ (by omega) hle₂ st₂
    exact ⟨u₁, u₂, T0.trans (TwoNw.of g₁ g₂ (by simp only [pathZero_x_A, ← P.hB, P.zero_eqNw, P.dp_eqNw]) rfl), f₁, f₂⟩
  · have hlt : lo m₁ a < cnt m₁ a := by omega
    have hlt₂ := lo_lt₂Nw P hlt
    obtain ⟨u1₁, g1₁, -, -, h1₁, lv1₁⟩ := pathSetupT_x P.ent₁ P.adm₁ (by omega) hlt st₁
    obtain ⟨u1₂, g1₂, -, -, h1₂, lv1₂⟩ := pathSetupT_x P.ent₂ P.adm₂ (by omega) hlt₂ st₂
    try simp only [P.dp_eqNw, P.cnt_eqNw, P.lo_eqNw, P.L_eqNw] at g1₂
    have T1 := TwoNw.of g1₁ g1₂ (by simp only [pathSetupT_x_A, sp1, ← P.hB, ← P.hSP, P.dp_eqNw, P.cnt_eqNw, P.lo_eqNw,
      P.L_eqNw]) rfl
    have lv1 : LvEqNw a u1₁ u1₂ := by
      intro i hi
      have lF := (facts P.ent₁ P.adm₁).lF
      rw [lv1₁ i hi, lv1₂ i hi]
      exact P.ag _ (Or.inr (Or.inr (Or.inr (Or.inl (Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega))))))
    obtain ⟨u2₁, u2₂, T2, h2₁, h2₂⟩ := leafTwoNw P hlt eqL₁ eqL₂ pubL (mm m₁ a) 0 u1₁ u1₂ (by omega) h1₁ h1₂ lv1
    obtain ⟨u3₁, g3₁, -, h3₁⟩ := exitLoop_x P.ent₁ P.adm₁ (by omega) hlt h2₁
    obtain ⟨u3₂, g3₂, -, h3₂⟩ := exitLoop_x P.ent₂ P.adm₂ (by omega) hlt₂ h2₂
    have T3 := TwoNw.of g3₁ g3₂ (by simp only [exitLoop_x_A, sp1, ← P.hB, ← P.hSP]) rfl
    obtain ⟨u4₁, u4₂, p, T4, h4₁, h4₂⟩ := closeTwoNw P hlt (dp m₁ a) 0 false u3₁ u3₂ (by omega) h3₁ h3₂
    cases p with
    | true =>
      obtain ⟨u5₁, g5₁, -, -, e5₁, r5₁⟩ := pathEndT_x P.ent₁ P.adm₁ (by omega) h4₁
      obtain ⟨u5₂, g5₂, -, -, e5₂, r5₂⟩ := pathEndT_x P.ent₂ P.adm₂ (by omega) h4₂
      exact ⟨u5₁, u5₂, (((T0.trans T1).trans T2).trans T3).trans (T4.trans (TwoNw.of g5₁ g5₂
        (by simp only [pathEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eqNw]) rfl)),
        fin_ofNw hlt h2₁ h4₁ e5₁ r5₁, fin_ofNw hlt₂ h2₂ h4₂ e5₂ r5₂⟩
    | false =>
      obtain ⟨u5₁, g5₁, -, -, e5₁, r5₁⟩ := pathEndF_x P.ent₁ P.adm₁ (by omega) h4₁
      obtain ⟨u5₂, g5₂, -, -, e5₂, r5₂⟩ := pathEndF_x P.ent₂ P.adm₂ (by omega) h4₂
      exact ⟨u5₁, u5₂, (((T0.trans T1).trans T2).trans T3).trans (T4.trans (TwoNw.of g5₁ g5₂
        (by simp only [pathEndF_x_A, sp1, ← P.hB, ← P.hSP, P.dp_eqNw]) rfl)),
        fin_ofNw hlt h2₁ h4₁ e5₁ r5₁, fin_ofNw hlt₂ h2₂ h4₂ e5₂ r5₂⟩

end

/-- **The two-run step of `ssz_subtree_root`.** -/
theorem sub_pubNw : Ssz.RISCV64.ssz_hash_tree_root.PubT.SubPubStepN := by
  intro b m₁ a ent₁ hb1 _hb2 eqL pubL m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent₁
  have hss := stack_sub_hash .riscv64 hl1
  have hb : 128 + 576 ≤ b := by
    simp only [frameSub, hpStack] at hss
    have : Ssz.Contract.SubtreeRoot.D m₁ a = descriptorAt m₁ a.desc := rfl
    unfold lvS Ssz.RISCV64.ssz_hash_tree_root.Tight.subT at hb1; (try rw [this] at hl1); omega
  have P : PCNw b e₁ e₂ m₁ m₂ a := ⟨ent₁, ent₂, adm₁', adm₂', hb, hB, hSP, ag⟩
  obtain ⟨hdesc, -, -⟩ := P.sharedNw
  have eqL₂ : LeafEq b m₂ a := fun mc ac he hd hn hag => eqL mc ac he hd hn (fun p hp => by
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl hp)).symm)
  obtain ⟨u₁, u₂, ⟨A, n, cs, g₁, g₂⟩, f₁, f₂⟩ := key_twoNw P eqL eqL₂ pubL
  obtain ⟨d₁, dn₁, -, -, -⟩ := finish adm₁' (by omega) f₁
  obtain ⟨d₂, dn₂, -, -, -⟩ := finish adm₂' (by omega) f₂
  obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := g₁.done dn₁
  obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := g₂.done dn₂
  have u₁' := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂' := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁' u₂'
  obtain ⟨-, rfl⟩ := u₁'
  obtain ⟨-, rfl⟩ := u₂'
  refine ⟨?_, ?_, ?_⟩
  · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
    rw [da₁, da₂]
    simp only [finAcc, hB, hSP]
  · rw [dc₁, hB, dc₂]
  · rw [dl₁, dl₂]

end Ssz.RISCV64.ssz_subtree_root
