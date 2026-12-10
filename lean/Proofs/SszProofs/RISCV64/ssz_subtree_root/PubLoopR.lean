import SszProofs.RISCV64.ssz_subtree_root.PubLeafT

/-! The loops of `ssz_subtree_root` in the two runs: a block with a hash call (`three`), the
merge loop (`mergeTwo`), one leaf turn (`turnTwo`), the leaf loop (`leafTwo`), one closing
step (`closeStepTwo`) and the closing loop (`closeTwo`). The two runs keep the same counters
`k`, `j` and pending flag, and (in the leaf loop) the same first 80 bytes of `level`. -/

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
theorem three (P : PC b e₁ e₂ m₁ m₂ a) {u₁ s₁ o₁ v₁ u₂ s₂ o₂ v₂ : CPU} {c₁ c₂ : Env} {t₁ t₂ : List Event}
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
    Two e₁ e₂ u₁ v₁ u₂ v₂ := by
  have S := ssz_hash_pair.hash_same en₁ en₂ ad₁ ad₂ (by rw [cb₁, cb₂, P.hB]) (by rw [csp₁, csp₂, P.sp1_eq])
    (by rw [sh₁, sh₂, P.sha_eq]) (by rw [cb₁]; exact ru₁) (by rw [cb₂]; exact ru₂)
  rw [cb₁] at S
  exact ((Two.of g₁ g₂ hA1 rfl).trans (Two.call P.hB pc cg₁ cg₂ S)).trans (Two.of f₁ f₂ hA3 rfl)

theorem lo_lt₂ (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) : lo m₂ a < cnt m₂ a := by
  rw [P.lo_eq, P.cnt_eq]; exact hlt

/-- **The merge loop in the two runs.** -/
theorem mergeTwo (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {r0₁ r0₂ : Frontier × ByteArray} {k : Nat}
    {Fk₁ Fk₂ : Frontier} :
    ∀ n j u₁ u₂, 64 - j = n → AtM b e₁ m₁ a r0₁ k j Fk₁ u₁ → AtM b e₂ m₂ a r0₂ k j Fk₂ u₂ → LvEq a u₁ u₂ →
      ∃ v₁ v₂, Two e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (k + 1) v₁ ∧ AtL b e₂ m₂ a r0₂ (k + 1) v₂ ∧
        LvEq a v₁ v₂ := by
  have hlt₂ := lo_lt₂ P hlt
  intro n
  induction n with
  | zero =>
    intro j u₁ u₂ hn h₁ h₂ lv
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := mergeHashT_x P.ent₁ P.adm₁ P.hb hlt h₁ hbit
      omega
    · obtain ⟨v₁, g₁, -, -, H₁, l₁⟩ := mergeEndT_x P.ent₁ P.adm₁ (by have := P.hb; omega) hlt h₁ (by omega)
      obtain ⟨v₂, g₂, -, -, H₂, l₂⟩ := mergeEndT_x P.ent₂ P.adm₂ (by have := P.hb; omega) hlt₂ h₂ (by omega)
      exact ⟨v₁, v₂, Two.of g₁ g₂ (by simp only [mergeEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eq]) rfl, H₁, H₂,
        fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi⟩
  | succ n ih =>
    intro j u₁ u₂ hn h₁ h₂ lv
    by_cases hbit : k / 2 ^ j % 2 = 1
    · obtain ⟨s₁, o₁, v₁, c₁, t₁, pc₁, cb₁, csp₁, ad₁, en₁, sh₁, ru₁, l₁, g₁, cg₁, f₁, hj, H₁⟩ :=
        mergeHashT_x P.ent₁ P.adm₁ P.hb hlt h₁ hbit
      obtain ⟨s₂, o₂, v₂, c₂, t₂, pc₂, cb₂, csp₂, ad₂, en₂, sh₂, ru₂, l₂, g₂, cg₂, f₂, -, H₂⟩ :=
        mergeHashT_x P.ent₂ P.adm₂ P.hb hlt₂ h₂ hbit
      rw [P.hN_eq, P.hargs_eq] at ad₂ en₂ sh₂
      have T := three P g₁ cg₁ f₁ g₂ cg₂ f₂ (by simp only [mergeHashT_x_A1, sp1, ← P.hB, ← P.hSP])
        (by simp only [mergeHashT_x_A2, sp1, ← P.hB, ← P.hSP]) (by rw [pc₁, pc₂, P.hB]) cb₁ cb₂ csp₁ csp₂
        ad₁ ad₂ en₁ en₂ sh₁ sh₂ ru₁ ru₂
      obtain ⟨w₁, w₂, T', L₁, L₂, lw⟩ := ih (j + 1) v₁ v₂ (by omega) H₁ H₂
        (fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi)
      exact ⟨w₁, w₂, T.trans T', L₁, L₂, lw⟩
    · obtain ⟨v₁, g₁, -, -, H₁, l₁⟩ := mergeEndT_x P.ent₁ P.adm₁ (by have := P.hb; omega) hlt h₁ (by omega)
      obtain ⟨v₂, g₂, -, -, H₂, l₂⟩ := mergeEndT_x P.ent₂ P.adm₂ (by have := P.hb; omega) hlt₂ h₂ (by omega)
      exact ⟨v₁, v₂, Two.of g₁ g₂ (by simp only [mergeEndT_x_A, sp1, ← P.hB, ← P.hSP, P.hN_eq]) rfl, H₁, H₂,
        fun i hi => by rw [l₁ i hi, l₂ i hi]; exact lv i hi⟩

/-- The leaf's step hypothesis of the two-run induction. -/
abbrev PubLeaf (b : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
    ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubL (b - 128) mc ac

/-- **One leaf turn in the two runs.** -/
theorem turnTwo (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat} {KL : Nat} (eqL₁ : LeafEq sbL KL b m₁ a) (eqL₂ : LeafEq sbL KL b m₂ a)
    (pubL : PubLeaf b m₁ a) {r0₁ r0₂ : Frontier × ByteArray} {k : Nat} {u₁ u₂ : CPU}
    (h₁ : AtL b e₁ m₁ a r0₁ k u₁) (h₂ : AtL b e₂ m₂ a r0₂ k u₂) (lv : LvEq a u₁ u₂) (hk : k < mm m₁ a) :
    ∃ v₁ v₂, Two e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (k + 1) v₁ ∧ AtL b e₂ m₂ a r0₂ (k + 1) v₂ ∧
      LvEq a v₁ v₂ := by
  have hlt₂ := lo_lt₂ P hlt
  obtain ⟨s₁, o₁, v₁, c₁, t₁, pc₁, M₁, w₁, ls₁, cb₁, csp₁, ad₁, en₁, ru₁, k₁, r₁, lo₁, g₁, cg₁, f₁, H₁⟩ :=
    turnLeafT_x P.ent₁ P.adm₁ P.hb hlt eqL₁ h₁ hk
  obtain ⟨s₂, o₂, v₂, c₂, t₂, pc₂, M₂, w₂, ls₂, cb₂, csp₂, ad₂, en₂, ru₂, k₂, r₂, lo₂, g₂, cg₂, f₂, H₂⟩ :=
    turnLeafT_x P.ent₂ P.adm₂ P.hb hlt₂ eqL₂ h₂ (by rw [P.mm_eq]; exact hk)
  have hsp : (sp1 e₂).toNat = (sp1 e₁).toNat := by rw [P.sp1_eq]
  rw [hsp, P.args_eq] at ad₂ en₂ r₂
  have ag := rdL_two P M₁ M₂ w₁ w₂ ls₁ ls₂ lv
  have hD : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun q => s₁.mem.read8 q) :=
    fun p hp => keptS P.ent₁ P.adm₁ M₁.chg (Or.inl hp)
  have S := pubL _ _ en₁ rfl rfl hD (fun q => s₂.mem.read8 q) c₁ c₂ en₂ ad₁ ad₂ (by rw [cb₁, cb₂, P.hB])
    (by rw [csp₁, csp₂, P.sp1_eq]) ag _ _ _ _ t₁ t₂ (by rw [cb₁]; exact ru₁) (by rw [cb₂]; exact ru₂)
  rw [cb₁] at S
  have lvO := lv_after rfl en₁ ag r₁ r₂ k₁ k₂ (fun i hi => by rw [ls₁ i hi, ls₂ i hi]; exact lv i hi)
  have lvV : LvEq a v₁ v₂ := fun i hi => by rw [lo₁ i hi, lo₂ i hi]; exact lvO i hi
  have T := ((Two.of g₁ g₂ (by simp only [turnLeafT_x_A1, sp1, ← P.hB, ← P.hSP]) rfl).trans
    (Two.call P.hB (by rw [pc₁, pc₂, P.hB]) cg₁ cg₂ S)).trans
    (Two.of f₁ f₂ (by simp only [turnLeafT_x_A2, sp1, ← P.hB, ← P.hSP]) rfl)
  obtain ⟨w₁', w₂', T', L₁, L₂, lw⟩ := mergeTwo P hlt 64 0 v₁ v₂ rfl H₁ H₂ lvV
  exact ⟨w₁', w₂', T.trans T', L₁, L₂, lw⟩

/-- **The leaf loop in the two runs.** -/
theorem leafTwo (P : PC b e₁ e₂ m₁ m₂ a) (hlt : lo m₁ a < cnt m₁ a) {sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat} {KL : Nat} (eqL₁ : LeafEq sbL KL b m₁ a) (eqL₂ : LeafEq sbL KL b m₂ a)
    (pubL : PubLeaf b m₁ a) {r0₁ r0₂ : Frontier × ByteArray} :
    ∀ n k u₁ u₂, mm m₁ a - k = n → AtL b e₁ m₁ a r0₁ k u₁ → AtL b e₂ m₂ a r0₂ k u₂ → LvEq a u₁ u₂ →
      ∃ v₁ v₂, Two e₁ e₂ u₁ v₁ u₂ v₂ ∧ AtL b e₁ m₁ a r0₁ (mm m₁ a) v₁ ∧ AtL b e₂ m₂ a r0₂ (mm m₂ a) v₂ ∧
        LvEq a v₁ v₂ := by
  intro n
  induction n with
  | zero =>
    intro k u₁ u₂ hn h₁ h₂ lv
    have hk : k = mm m₁ a := by have := h₁.hk; omega
    subst hk
    exact ⟨u₁, u₂, Two.refl h₁.mem.auth h₂.mem.auth, h₁, by rw [P.mm_eq]; exact h₂, lv⟩
  | succ n ih =>
    intro k u₁ u₂ hn h₁ h₂ lv
    obtain ⟨v₁, v₂, T, h₁', h₂', lv'⟩ := turnTwo P hlt eqL₁ eqL₂ pubL h₁ h₂ lv (by omega)
    obtain ⟨w₁, w₂, T', L₁, L₂, lw⟩ := ih (k + 1) v₁ v₂ (by omega) h₁' h₂' lv'
    exact ⟨w₁, w₂, T.trans T', L₁, L₂, lw⟩

end

end Ssz.RISCV64.ssz_subtree_root
