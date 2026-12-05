import SszProofs.X86_64.ssz_decode_value.Spec
import SszProofs.Reference.DecodeEntry3

/-! From the induction's contract `specW` to the contract.

`StoresIn` (a reference fact, carried as a hypothesis; see the handoff note, "Reference
requests"): in write mode every byte of every store of an accepted walk lies in the
contract's value region. Then `writableW ⊆ writable`, an admissible entry of the
contract's machine cut to `boundW` is admissible for `machineW`, and the guarantees of
`specW` give those of the contract (`result` through `decodeValue_link_entry`, the stack
through `dv_stack_spec`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Proofs.Reference.CallSite.DecodeBounds Ssz.Proofs.Reference.CallSite.Measure

theorem writable_iff (m : Bytes) (a : Args) (p : Address) :
    writable m a p ↔ (Within a.cursor 16 p ∨ (writes m a = true ∧ InRegion m a p)) := by
  unfold InRegion writable; exact Iff.rfl

/-- Reference request R1: in write mode the walk's stores lie in the value region. -/
def StoresIn : Prop :=
  ∀ (m : Bytes) (a : Args), Ssz.Contract.DecodeValue.entry m a → writes m a = true →
    ∀ st, walk m a = .ok st → ∀ p, InStores st.writes p → InRegion m a p

theorem writableW_sub (hR : StoresIn) {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a)
    (p : Address) (h : writableW m a p) : writable m a p := by
  rcases h with h | ⟨hw, st, hs, hi⟩
  · exact (writable_iff m a p).mpr (Or.inl h)
  · exact (writable_iff m a p).mpr (Or.inr ⟨hw, hR m a he hw st hs p hi⟩)

/-- An admissible entry stays admissible for a smaller writable set and a read set inside
the readable and writable sets. -/
theorem admissible_sub {r : Routine} {args : List Nat} {R R' W W' : Address → Prop} {e : Env} {m : Bytes}
    (subR : ∀ p, R' p → R p ∨ W p) (sub : ∀ p, W' p → W p) (adm : Admissible r args R W e m) :
    Admissible r args R' W' e m :=
  { valid := adm.valid
    loaded := adm.loaded
    live := adm.live
    pc := adm.pc
    memory := adm.memory
    argCount := adm.argCount
    argFit := adm.argFit
    argValues := adm.argValues
    direction := adm.direction
    aligned := adm.aligned
    stackFits := adm.stackFits
    returnCanonical := adm.returnCanonical
    stackApart := fun p hp => by
      obtain ⟨a1, a2, a3⟩ := adm.stackApart p hp
      exact ⟨a1, fun r' => (subR p r').elim a2 a3, fun w => a3 (sub p w)⟩
    dataApart := fun p hp => adm.dataApart p (sub p hp)
    codePerm := adm.codePerm
    stackPerm := adm.stackPerm
    readPerm := fun p hp => (subR p hp).elim (adm.readPerm p) (fun w => (adm.writePerm p w).1)
    writePerm := fun p hp => adm.writePerm p (sub p hp) }

/-- The contract's result from the induction's. -/
theorem result_of_W {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) (status : Nat) (m' : Bytes)
    (h : resultW m a status m') : spec.result m a status m' := by
  apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry m a he status m'
  have hwk := walk_eq m a
  unfold resultW at h
  generalize hW : walk m a = W at h hwk
  rw [← hwk]
  cases W with
  | ok st => exact h
  | error c => exact h

section
variable {A : Type}

/-- Generic transfer: a contract with a smaller writable set, a result that implies the
contract's, and a smaller stack bound. -/
theorem equalAt_change {sp : Ssz.Contract.Spec A} {R W : Bytes → A → Address → Prop}
    {Res : Bytes → A → Nat → Bytes → Prop} {b B SB : Bytes → A → Nat} {r : Routine} {argsOf : A → List Nat}
    {m : Bytes} {a : A}
    (hle : b m a ≤ B m a) (hspec : b m a ≤ sp.stackBound .x86_64 m a)
    (hR : ∀ p, R m a p → sp.readable m a p ∨ sp.writable m a p)
    (hW : ∀ p, W m a p → sp.writable m a p) (hRes : ∀ s m', Res m a s m' → sp.result m a s m')
    (h : LocalCall.EqualAt { sp with readable := R, writable := W, result := Res, stackBound := fun _ => b } .x86_64 SB
      (Machine.machine r argsOf b R W) m a) :
    LocalCall.EqualAt sp .x86_64 SB (Machine.machine r argsOf B sp.readable sp.writable) m a := by
  intro e adm
  obtain ⟨Ad, hb⟩ := adm
  have fits := Ad.stackFits
  have hn : b m a ≤ e.bound := by rw [hb]; exact hle
  have sub := MerkleRec.stack_shrink hn (by omega) fits.2
  have adm' : (Machine.machine r argsOf b R W).admissible (MerkleRec.shrink e (b m a)) m a :=
    ⟨admissible_sub hR hW (MerkleRec.admissible_shrink hn Ad), rfl⟩
  obtain ⟨⟨f, run, ex⟩, G⟩ := h _ adm'
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, rn, cl, _⟩ := ex
    exact ⟨f, project e f tr, tr, rn, cl, rfl⟩
  · intro f run ex
    obtain ⟨tr, rn, cl, hr⟩ := ex
    subst hr
    obtain ⟨G', R'⟩ := G f (project (MerkleRec.shrink e (b m a)) f tr) ⟨tr, rn, cl, rfl⟩
    refine ⟨⟨hRes _ _ G'.result, ?_, ?_, ?_, G'.rollback, G'.calls, ?_, G'.steps⟩, R'⟩
    · intro p hp
      exact hW p (G'.writes p (MerkleRec.dataBytes_shrink sub true _ p hp))
    · intro p hp
      rcases G'.reads p (MerkleRec.dataBytes_shrink sub false _ p hp) with r | w
      · exact hR p r
      · exact Or.inr (hW p w)
    · intro p nw ns
      exact G'.unchanged p (fun w => nw (hW p w)) (fun s => ns (sub p s))
    · exact Nat.le_trans G'.stack hspec

end

/-- **Lift.** `EqualAt` of the induction gives `EqualAt` of the contract. -/
theorem equalAt_lift (hR : StoresIn) {SB : Bytes → Args → Nat} {m : Bytes} {a : Args}
    (he : Ssz.Contract.DecodeValue.entry m a)
    (h : LocalCall.EqualAt specW .x86_64 SB machineW m a) :
    LocalCall.EqualAt spec .x86_64 SB machine m a := by
  have h1 : boundW m a ≤ spec.stackBound .x86_64 m a := le_of_eq (dv_stack_spec .x86_64 m a).symm
  have h0 : ∀ p, readableW m a p → spec.readable m a p ∨ spec.writable m a p := fun p hp => by
    rcases hp with r | ⟨hw, hr⟩
    · exact Or.inl r
    · exact Or.inr ((writable_iff m a p).mpr (Or.inr ⟨hw, hr⟩))
  have h2 : ∀ p, writableW m a p → spec.writable m a p := writableW_sub hR he
  have h3 : ∀ s m', resultW m a s m' → spec.result m a s m' := result_of_W he
  exact equalAt_change (sp := spec) (R := readableW) (W := writableW) (Res := resultW) (b := boundW)
    (B := spec.stackBound .x86_64) (r := dv) (argsOf := args) h1 h1 h0 h2 h3 h

/-- **Lift.** The induction's `Spec.Equal` gives the contract's. -/
theorem equal_lift (hR : StoresIn) {SB : Bytes → Args → Nat}
    (h : specW.Equal .x86_64 SB machineW) : spec.Equal .x86_64 SB machine := by
  rw [LocalCall.equal_iff] at h ⊢
  exact fun m a he => equalAt_lift hR he (h m a he)

end Ssz.X86_64.ssz_decode_value
