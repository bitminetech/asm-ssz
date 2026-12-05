import SszProofs.X86_64.ssz_encode_value.Shrink
import SszProofs.X86_64.MerkleRecPub2

/-! The narrow trace statement of `ssz_encode_value` on x86-64.

`pubRead m a`: the bytes that fix the trace: the descriptor, the first 24 bytes of the `Ctx`
(`nodes`, `fields`, `write`), the first 24 bytes of the slot (`p`, `b`, `form`), `cursor.out`
(8 bytes) and the value's span. A caller writes only these words of the slot, the cursor and
the `Ctx`; the `sha` message area and the rest of the readable bytes are not needed.

`TraceN`: two finished runs of the contract machine from entries that meet the contract's
entry conditions, have the same placement and stack pointer (`MerkleRec.SameEnv`) and whose
memories agree on `pubRead m₁ a` have the same reads, writes, calls and step count. The
theorem `publicTraceN : TraceN` is the proof; the serialize pair takes `TraceN` as its
hypothesis for the calls of `ssz_encode_value`.

`PubAtN`/`PubStepN`: the same at the induction machine (stack bound 144 × levels) and the
induction step on the levels. `publicTrace_of_traceN` is proved here; `traceN_of_step` is in PubNarrow.lean. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue
open Ssz.X86_64.MerkleRec (shrink admissible_shrink stack_shrink)
set_option maxHeartbeats 1000000

def pubRead (m : Bytes) (a : Args) (p : Address) : Prop :=
  Within a.desc (descriptorAt m a.desc).size p ∨ Within a.ctx 24 p ∨ Within a.slot 24 p ∨
    Within a.cursor 8 p ∨ Ssz.Contract.L0.slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

/-- The narrow trace statement at the contract's machine. -/
def TraceN : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run),
    Ssz.Contract.EncodeValue.entry m₁ a → Ssz.Contract.EncodeValue.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → MerkleRec.SameEnv e₁ e₂ →
    (∀ p, pubRead m₁ a p → m₁ p = m₂ p) → Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → MerkleRec.SameRun r₁ r₂

/-- The narrow statement at the induction machine. -/
def PubAtN (m₁ : Bytes) (a : Args) : Prop :=
  MerkleRec.PubAt ev args boundL readable writable Ssz.Contract.EncodeValue.entry pubRead m₁ a

/-- The induction step of the two-run proof. -/
def PubStepN : Prop :=
  ∀ n, (∀ m a, Ssz.Contract.EncodeValue.entry m a → lv m a < n → PubAtN m a) →
    ∀ m a, Ssz.Contract.EncodeValue.entry m a → lv m a < n + 1 → PubAtN m a

theorem pubAtN_all (H : PubStepN) (n : Nat) :
    ∀ m a, Ssz.Contract.EncodeValue.entry m a → lv m a < n → PubAtN m a := by
  induction n with
  | zero => intro m a _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih => intro m a ent h; exact H n ih m a ent h

theorem pubRead_readable {m : Bytes} {a : Args} {p : Address} (h : pubRead m a p) : readable m a p := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (by unfold Within at *; omega)))
  · exact Or.inr (Or.inl (by unfold Within at *; omega))
  · exact Or.inr (Or.inr (Or.inl (by unfold Within at *; omega)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem levelsOf_agreeN {m₁ m₂ : Bytes} {a : Args} (ent : Ssz.Contract.EncodeValue.entry m₁ a)
    (ag : ∀ p, pubRead m₁ a p → m₁ p = m₂ p) : lv m₂ a = lv m₁ a := by
  have hD : Ssz.Proofs.Reference.Frame.DescSame (D m₁ a) (D m₂ a) :=
    MerkleRec.desc_agree ent.1.1 (fun p hp => ag p (Or.inl hp))
  unfold lv
  have hn : nodeIndex m₂ a = nodeIndex m₁ a := Ssz.Proofs.Reference.Frame.nodeIndex_same hD a.node
  rw [hn]
  exact MerkleRec.levelsOf_same hD _

/-- The contract's `PublicTrace` from `TraceN`: agreement on `readable` gives agreement on `pubRead`. -/
theorem publicTrace_of_traceN (T : TraceN) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  exact T e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ (MerkleRec.SameEnv.of_public same)
    (fun p hp => agree p (pubRead_readable hp) (fun h => h)) ex₁ ex₂

end Ssz.X86_64.ssz_encode_value
