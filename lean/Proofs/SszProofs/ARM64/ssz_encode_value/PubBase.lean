import SszProofs.ARM64.ssz_encode_value.DoneEq
import SszProofs.ARM64.ssz_encode_value.PubNarrowDef
import SszProofs.ARM64.MerkleRecPub

/-!
The two-run frame of `publicTrace` for `ssz_encode_value` (asm-standard section 8).

- `PubE m₁ a`: two entries admissible for the induction contract `bspec` with the same
  arguments `a`, the same placement and the same SP, whose memories agree on `RdE` (the
  contract's `readable` bytes but the slot's unread `scope` word), have walks with equal event lists. The contract has no
  secret bytes and `ssz_encode_value` calls no `crypto_sha256`, so the events are equal,
  not only alike outside `crypto_sha256`.
- `QE n`: `PubE` at every entry of fewer than `n` levels; `qe_all` from the step
  statement `PubStep` (the same measure `encMeasure` as `equal_of_step`).
- `publicTrace_of`: the contract's `PublicTrace` from `PubStep`.
- `callTr`: the events of one whole call from the events at label 90.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes the two runs must agree on: the contract's `readable` bytes without the
slot's last word (`scope`, bytes 24 to 32), which `ssz_encode_value` never reads and which a
parent call (`SER_CHILD`) leaves unwritten in its frame. -/
abbrev RdE (m : Bytes) (a : Args) (p : Address) : Prop := RdN m a p

theorem rdE_readable {m : Bytes} {a : Args} {p : Address} (h : RdE m a p) : readable m a p := by
  rcases h with (h | h) | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
  · exact Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega))
  · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
  · exact Or.inr (Or.inr (Or.inr h))

/-- The two-run statement at one entry of the induction contract. -/
def PubE (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : State) (evs₁ evs₂ : List Event),
    entry m₂ a → Adm e₁ m₁ a → Adm e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, RdE m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ → evs₁ = evs₂

/-- The induction statement of the two-run proof. -/
def QE (n : Nat) : Prop := ∀ m a, entry m a → encMeasure m a < n → PubE m a

/-- The induction step: `PubE` at an entry from `PubE` at every entry of fewer levels. -/
def PubStep : Prop :=
  ∀ m a, entry m a → (∀ m' a', entry m' a' → encMeasure m' a' < encMeasure m a → PubE m' a') → PubE m a

theorem qe_all (hs : PubStep) : ∀ n, QE n
  | 0 => fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun m a he _ => hs m a he fun m' a' he' lt => qe_all hs n m' a' he' (by
      have := lt; omega)

/-- An entry admissible for the contract is admissible for `bspec` with the level grant. -/
theorem adm_of_contract {e : Env} {m : Bytes} {a : Args} (he : entry m a) (adm : machine.admissible e m a) :
    Adm { e with stackBytes := levelStack m a } m a := by
  have A : Admissible 3632 (argList a) (Ssz.Layout.Builder.maxLevels * 144) (spec.readable m a) (spec.writable m a) e m :=
    adm
  have hB : levelStack m a ≤ Ssz.Layout.Builder.maxLevels * 144 := by
    have h1 := (Ssz.Proofs.Reference.CallSite.EncodeLevels.enc_stack .arm64 he).2
    have h2 : levelStack m a = Ssz.Proofs.Reference.CallSite.EncodeLevels.encStack (encMeasure m a) := by
      unfold levelStack; rfl
    have h3 : spec.stackBound .arm64 m a = Ssz.Layout.Builder.maxLevels * 144 := rfl
    rw [h2, ← h3]; exact h1
  exact shrink_adm A hB

/-- The narrow `PublicTraceN` from the induction step. -/
theorem publicTraceN_of (hs : PubStep) : PublicTraceN := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := qe_all hs _ m₁ a he₁ (Nat.lt_succ_self _) { e₁ with stackBytes := levelStack m₁ a }
    { e₂ with stackBytes := levelStack m₂ a } m₂ f₁ f₂ evs₁ evs₂ he₂ (adm_of_contract he₁ adm₁)
    (adm_of_contract he₂ adm₂) pub.1 pub.2.1 pub.2.2.2.2.1 agree w₁ w₂
  subst h
  exact MerkleRec.project_same pub (MerkleRec.SameEv.refl _ _)

/-- The contract's `PublicTrace` from the induction step (agreement on all of `readable` gives
agreement on `RdN`). -/
theorem publicTrace_of (hs : PubStep) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  exact publicTraceN_of hs e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub
    (fun p hp => agree p (rdE_readable hp) (fun h => h)) x₁ x₂

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The events of one whole call that reaches label 90 with `Done`. -/
def callTr (base sp : BitVec 64) (evs : List Event) : List Event :=
  enterTrace base 3632 sp 144 ++ (evs ++ pev base 4560 (sp + (0 - BitVec.ofNat 64 144)) :: pev base 4564 (sp + (0 - BitVec.ofNat 64 144)) ::
    leaveTrace base 4580 (sp + (0 - BitVec.ofNat 64 144)) 144)

end

end Ssz.ARM64.ssz_encode_value
