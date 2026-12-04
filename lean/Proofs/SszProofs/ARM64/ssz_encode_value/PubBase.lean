import SszProofs.ARM64.ssz_encode_value.DoneEq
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
- `walk_of_done`: the whole walk of one call from `Done` at label 90; `pub_of_done`:
  two runs that reach `Done` with the same events have equal walks.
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
def RdE (m : Bytes) (a : Args) (p : Address) : Prop :=
  Ssz.Contract.L0.sharedReads m a.ctx a.desc p ∨ Ssz.Layout.Within a.slot 24 p ∨ Ssz.Layout.Within a.cursor 16 p ∨
    Ssz.Contract.L0.slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

theorem rdE_readable {m : Bytes} {a : Args} {p : Address} (h : RdE m a p) : readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega))
  · exact Or.inr (Or.inr (Or.inl h))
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
  have A : Admissible 0 (argList a) (Ssz.Layout.Builder.maxLevels * 144) (spec.readable m a) (spec.writable m a) e m :=
    adm
  have hB : levelStack m a ≤ Ssz.Layout.Builder.maxLevels * 144 := by
    have h1 := (Ssz.Proofs.Reference.CallSite.EncodeLevels.enc_stack .arm64 he).2
    have h2 : levelStack m a = Ssz.Proofs.Reference.CallSite.EncodeLevels.encStack (encMeasure m a) := by
      unfold levelStack; rfl
    have h3 : spec.stackBound .arm64 m a = Ssz.Layout.Builder.maxLevels * 144 := rfl
    rw [h2, ← h3]; exact h1
  exact shrink_adm A hB

/-- The contract's `PublicTrace` from the induction step. -/
theorem publicTrace_of (hs : PubStep) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := qe_all hs _ m₁ a he₁ (Nat.lt_succ_self _) { e₁ with stackBytes := levelStack m₁ a }
    { e₂ with stackBytes := levelStack m₂ a } m₂ f₁ f₂ evs₁ evs₂ he₂ (adm_of_contract he₁ adm₁)
    (adm_of_contract he₂ adm₂) pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p (rdE_readable hp) (fun h => h)) w₁ w₂
  subst h
  exact MerkleRec.project_same pub (MerkleRec.SameEv.refl _ _)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The events of one whole call that reaches label 90 with `Done`. -/
def callTr (base sp : BitVec 64) (evs : List Event) : List Event :=
  enterTrace base 3632 sp 144 ++ (evs ++ pev base 4560 (sp + (0 - BitVec.ofNat 64 144)) ::
    leaveTrace base 4580 (sp + (0 - BitVec.ofNat 64 144)) 144)

/-- The whole walk of one call from `Done` at label 90. -/
theorem walk_of_done (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} (D : Done e m a u evs) :
    ∃ fin, DWalk e.base e.sha 0 e.state fin (callTr e.base e.state.sp evs) := by
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
    intro p hp hw
    have hs : Contract.stack e p := in_frame A he (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A he (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans (stack144 he) A.stackRoom
    unfold S0; bv_omega
  obtain ⟨fin, tw, -⟩ := tail D.ctx D.pc (by decide) rfl frameOut frameRd al
  have seg0 := (enter (ret := ret e) (W := Wset e (writable m a)) (ready A he)).1
  exact ⟨fin, (seg0.walk (D.seg.walk tw)).1⟩

end

/-- Two runs that reach label 90 with the same events have equal walks. -/
theorem pub_of_done {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base) (hs : e₁.sha = e₂.sha)
    (hsp : e₁.state.sp = e₂.state.sp) {u₁ u₂ : State} {evs : List Event}
    (D₁ : Done e₁ m₁ a u₁ evs) (D₂ : Done e₂ m₂ a u₂ evs) {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ := by
  obtain ⟨_, k₁⟩ := walk_of_done he₁ A₁ D₁
  obtain ⟨_, k₂⟩ := walk_of_done he₂ A₂ D₂
  rw [(w₁.unique k₁).2, (w₂.unique k₂).2, hb, hsp]

/-- Two runs whose `Done` events are equal: the conclusion of one step. -/
def Done2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∃ u₁ u₂ evs, Done e₁ m₁ a u₁ evs ∧ Done e₂ m₂ a u₂ evs

/-- `PubE` from `Done2` at every pair of admissible runs. -/
theorem pubE_of_done2 {m₁ : Bytes} {a : Args} (he₁ : entry m₁ a)
    (h : ∀ (e₁ e₂ : Env) (m₂ : Bytes), entry m₂ a → Adm e₁ m₁ a → Adm e₂ m₂ a →
      e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
      (∀ p, RdE m₁ a p → m₁ p = m₂ p) → Done2 e₁ e₂ m₁ m₂ a) : PubE m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ A₁ A₂ hb hs hsp ag w₁ w₂
  obtain ⟨u₁, u₂, evs, D₁, D₂⟩ := h e₁ e₂ m₂ he₂ A₁ A₂ hb hs hsp ag
  exact pub_of_done he₁ he₂ A₁ A₂ hb hs hsp D₁ D₂ w₁ w₂

end Ssz.ARM64.ssz_encode_value
