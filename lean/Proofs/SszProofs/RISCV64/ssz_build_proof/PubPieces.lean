import SszProofs.RISCV64.ssz_build_proof.PubTop2

/-! `ssz_build_proof` public trace: the assembly (`Pr.all`, `publicTrace_of_levels`) from ONE open piece,
the two-run level induction `LevelsP`.

`LevelsP e₁ e₂ m₁ m₂ a P f`: from label 31 of a level of at most `f` nesting levels in both runs (the same
`lv`, `w`, `i`, `s`, `used`; slots that agree; the same 80 `Level` bytes `LvB`), the two runs have one access list and reach the same outcome
of the reference `proofLevels` (`OutP`: label 70 with the nodes, or an exit state with the refusal). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (proofLevels)

local notation "ofN" => BitVec.ofNat 64

/-- The outcome of a run from a level: label 70 with the nodes appended, or an exit state. -/
def OutP (e : Env) (m : Bytes) (a : Args) (P : Nat) (acc : List ByteArray) (r : Except Nat (List ByteArray))
    (t : CPU) : Prop :=
  match r with
  | .ok nodes => t.pc = e.base + ofN 0xa5e ∧ (∃ lv w i s, Cr bound e m a P lv w i s (dD m a) (acc ++ nodes) t) ∧
      (P = 1 → (acc ++ nodes).length = dD m a)
  | .error c => c < 2 ^ 64 ∧ ExitSt bound e m a c t

/-- **The open piece**: the level induction of pass `P` for two runs. -/
def LevelsP (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (P f : Nat) : Prop :=
  ∀ {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : CPU}
    {r : Except Nat (List ByteArray)},
    r = proofLevels (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dD m₁ a - used) →
    levelsOf (descriptorAt m₁ a.type) i ≤ f → 1 ≤ levelsOf (descriptorAt m₁ a.type) i →
    Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s →
    (P = 1 → acc₁.length = used) → (P = 1 → acc₂.length = used) →
    Cr bound e₁ m₁ a P lv w i s used acc₁ u₁ → u₁.pc = e₁.base + ofN 0x94c →
    Cr bound e₂ m₂ a P lv w i s used acc₂ u₂ → u₂.pc = e₂.base + ofN 0x94c → LvB lv u₁ u₂ →
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
      OutP e₁ m₁ a P acc₁ r t₁ ∧ OutP e₂ m₂ a P acc₂ r t₂

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- One pass from label 30 to its end, from the level induction. -/
theorem Pr.pass (L : ∀ P f, LevelsP e₁ e₂ m₁ m₂ a P f) (hbig : ¬scr m₁ a < nScr m₁ a) {P : Nat} {u₁ u₂ : CPU}
    {r : Except Nat (List ByteArray)} (hr : r = passL m₁ a)
    (h₁ : At30 bound e₁ m₁ a P u₁) (h₂ : At30 bound e₂ m₂ a P u₂) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ OutP e₁ m₁ a P [] r t₁ ∧ OutP e₂ m₂ a P [] r t₂ := by
  obtain ⟨t₁, t₂, A, n, cs, S0, pc₁, pc₂, lvb, c₁, c₂⟩ := pr.top hbig h₁ h₂
  have hpos := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos pr.ent₁.1.1 c₁.st.level
  obtain ⟨v₁, v₂, A', n', cs', S1, O1, O2⟩ := L P (valueFuel (descriptorAt m₁ a.type)) (lv := a.scratch + 160) (w := a.scratch + 256)
    (i := (descriptorAt m₁ a.type).root) (s := Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value)
    (used := 0) (acc₁ := []) (acc₂ := []) (r := r) (by rw [hr, Nat.sub_zero]) (root_fuel pr.ent₁) hpos
    pr.topAgree (fun _ => rfl) (fun _ => rfl) c₁ pc₁ c₂ pc₂ lvb
  exact ⟨v₁, v₂, _, _, _, S0.trans S1, O1, O2⟩

/-- **The whole run in both runs**, from the level induction. -/
theorem Pr.all (L : ∀ P f, LevelsP e₁ e₂ m₁ m₂ a P f) : ∃ A n cs, DonP e₁ e₂ A n cs := by
  by_cases h0 : index m₁ a = 0
  · exact pr.early0 h0
  by_cases h1 : index m₁ a = 1
  · exact pr.early1 h0 h1
  by_cases hsm : scr m₁ a < nScr m₁ a
  · exact pr.earlySmall h0 h1 hsm
  obtain ⟨u₁, u₂, A0, S0, c₁, c₂⟩ := pr.start h0 h1 hsm
  have hs : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hsm; omega
  obtain ⟨r, hr⟩ : ∃ r, r = passL m₁ a := ⟨_, rfl⟩
  obtain ⟨t₁, t₂, A1, n1, cs1, S1, O1, O2⟩ := pr.pass L hsm hr c₁ c₂
  cases r with
  | error c =>
    obtain ⟨-, x₁⟩ := O1
    obtain ⟨-, x₂⟩ := O2
    obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
    exact ⟨_, _, _, SegP.done rfl rfl (S0.trans S1) d₁ d₂⟩
  | ok nodes =>
    obtain ⟨pc₁, ⟨lv₁, w₁, i₁, s₁, cr₁⟩, -⟩ := O1
    obtain ⟨pc₂, ⟨lv₂, w₂, i₂, s₂, cr₂⟩, -⟩ := O2
    obtain ⟨v₁, v₂, A2, n2, S2, hs2⟩ := pr.seg0 hs cr₁ pc₁ cr₂ pc₂
    rcases hs2 with ⟨-, -, x₁, x₂⟩ | ⟨-, -, y₁, y₂⟩
    · obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
      exact ⟨_, _, _, SegP.done rfl rfl ((S0.trans S1).trans S2) d₁ d₂⟩
    · obtain ⟨t₁', t₂', A3, n3, cs3, S3, O1', O2'⟩ := pr.pass L hsm hr y₁ y₂
      obtain ⟨pc₁', ⟨lv₁', w₁', i₁', s₁', cr₁'⟩, -⟩ := O1'
      obtain ⟨pc₂', ⟨lv₂', w₂', i₂', s₂', cr₂'⟩, -⟩ := O2'
      obtain ⟨z₁, z₂, A4, S4, x₁, x₂⟩ := pr.seg1 cr₁' pc₁' cr₂' pc₂'
      obtain ⟨f₁, f₂, d₁, d₂⟩ := pr.finishE x₁ x₂
      exact ⟨_, _, _, SegP.done rfl rfl ((((S0.trans S1).trans S2).trans S3).trans S4) d₁ d₂⟩

end

/-- **`ssz_build_proof` public trace on RISC-V, from the level induction `LevelsP` of both passes.** -/
theorem publicTrace_of_levels
    (L : ∀ {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}, Pr e₁ e₂ m₁ m₂ a → ∀ P f, LevelsP e₁ e₂ m₁ m₂ a P f) :
    spec.PublicTrace machine :=
  publicTrace_of fun pr => pr.all (L pr)

end Ssz.RISCV64.ssz_build_proof
