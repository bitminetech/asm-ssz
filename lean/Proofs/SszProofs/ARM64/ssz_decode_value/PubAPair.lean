import SszProofs.ARM64.ssz_decode_value.PubALeaf3

/-!
Piece `PathAP`, the pair tools: two runs of a `Pr` pair (`Pr`, `RefAgree`) take the same events
and reach the same labels.

- `T0sp`, `Pr.two`: two segments with equal event lists give `Two`.
- `st0_agree`, `nst_agree`, `leafSt_agree`, `byte_agree`: the reference quantities of two agreeing
  memories are equal.
- `LF`, `LS`: the decisions of a leaf (place slot, `ssz_size`, kind; scope and fit).
- `AtPart.cast`, `At40.cast`, `At288.cast`, `partAt_*`, `fieldsAt_*`: the label facts of the second run
  for the `r`, `b`, `v` and state of the first.
- `pair5424`: from both runs at 5424, the rest of both.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem T0sp (pr : Pr e₁ e₂ m₁ m₂ a) : (T0 e₁).sp = (T0 e₂).sp := by
  rw [sp_T0, sp_T0]; unfold S0; rw [pr.sp]

/-- Two segments with equal event lists. -/
theorem Pr.two (_pr : Pr e₁ e₂ m₁ m₂ a) {u₁ v₁ u₂ v₂ : State} {L₁ L₂ : List Event}
    (s₁ : Seg e₁.base e₁.sha (ret e₁) u₁ v₁ L₁) (s₂ : Seg e₂.base e₂.sha (ret e₂) u₂ v₂ L₂) (h : L₁ = L₂) :
    Two e₁ e₂ u₁ v₁ u₂ v₂ := Two.of_eq s₁ (by rw [h]; exact s₂)

theorem st0_agree (ra : RefAgree m₁ m₂ a) (hpl : (slotRef m₁ a).form = Ssz.Layout.formPlace) : st0 m₂ a = st0 m₁ a := by
  unfold st0; rw [ra.pos, ra.next hpl]

theorem nst_agree (ra : RefAgree m₁ m₂ a) : nst m₂ a = nst m₁ a := by
  unfold nst st0
  simp only [ra.pos, ra.slot, ra.nd]

/-- The decisions of a leaf: a place slot, a fixed size that is not a container or a vector. -/
structure LF (m : Bytes) (a : Args) : Prop where
  hpl : (slotRef m a).form = Ssz.Layout.formPlace
  hz : (nd m a).sszSize ≠ 0
  hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer
  hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector

/-- The checks of a leaf: the scope is the size and the encoding holds it. -/
structure LS (m : Bytes) (a : Args) : Prop where
  hsc : scope m a = (nd m a).sszSize
  hfit : pos m a + (nd m a).sszSize ≤ endAddr m a

theorem LF.agree (ra : RefAgree m₁ m₂ a) (h : LF m₁ a) : LF m₂ a :=
  ⟨by rw [ra.slot]; exact h.hpl, by rw [ra.nd]; exact h.hz, by rw [ra.nd]; exact h.hk9,
    by rw [ra.nd]; exact h.hk7⟩

theorem LS.agree (ra : RefAgree m₁ m₂ a) (h : LS m₁ a) : LS m₂ a :=
  ⟨by rw [ra.scope, ra.nd]; exact h.hsc, by rw [ra.pos, ra.nd, ra.endA]; exact h.hfit⟩

theorem endAddr_le (he : entry m₁ a) : endAddr m₁ a ≤ 2 ^ 56 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h

/-- A byte of the encoding is the same in both memories. -/
theorem byte_agree (pr : Pr e₁ e₂ m₁ m₂ a) {x : Nat} (h1 : pos m₁ a ≤ x) (h2 : x < endAddr m₁ a) :
    Ssz.Layout.byteAt m₂ x = Ssz.Layout.byteAt m₁ x := by
  have h3 : x < 2 ^ 64 := by have := endAddr_le pr.he₁; omega
  have hx : Ssz.Layout.Within (pos m₁ a) (endAddr m₁ a - pos m₁ a) (BitVec.ofNat 64 x) := by
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
    omega
  have := pr.ag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
  unfold Ssz.Layout.byteAt Ssz.Layout.addr
  rw [← this]

/-- The walk state of an accepted leaf is the same for both memories. -/
theorem leafSt_agree (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a) (hpl : (slotRef m₁ a).form = Ssz.Layout.formPlace)
    (ls : LS m₁ a) :
    leafSt m₂ a = leafSt m₁ a := by
  have e63 := endAddr_le pr.he₁
  have hb : Ssz.Layout.bytesAt m₂ (pos m₁ a) (nd m₁ a).sszSize = Ssz.Layout.bytesAt m₁ (pos m₁ a) (nd m₁ a).sszSize :=
    Ssz.Proofs.Reference.Frame.bytesAt_same
      (Ssz.Proofs.Reference.Frame.sameBytes_of_agree (m := m₁) (m' := m₂)
        (fun p hp => (pr.ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          unfold Ssz.Layout.Within at hp ⊢; have := ls.hfit; omega))))))).symm) (by have := ls.hfit; omega))
  unfold leafSt
  rw [st0_agree ra hpl, ra.slot, ra.nd, ra.pos, hb]

theorem AtPart.cast {m : Bytes} {e : Env} {u : State} {evs : List Event} {pc r b r' b' : Nat} {stp stp' : DState}
    (hr : r = r') (hb : b = b') (hs : stp = stp') (d : AtPart e m a u evs pc r b stp) :
    AtPart e m a u evs pc r' b' stp' := by
  subst hr hb hs; exact d

theorem At40.cast {m : Bytes} {e : Env} {u : State} {evs : List Event} {v v' : Nat} {stf stf' : DState}
    (hv : v = v') (hs : stf = stf') (d : At40 e m a u evs v stf) : At40 e m a u evs v' stf' := by
  subst hv hs; exact d

theorem At288.cast {m : Bytes} {e : Env} {u : State} {evs : List Event} {st st' : DState}
    (hs : st = st') (d : At288 e m a u evs st) : At288 e m a u evs st' := by
  subst hs; exact d

theorem partAt_p30 {m : Bytes} {r b : Nat} {stp : DState} (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize = 0) (hr : r = (slotRef m a).p) (hb : b = (slotRef m a).b) (hs : stp = st0 m a) :
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp := by
  subst hr hb hs; exact Or.inr ⟨hpl, hz, rfl, rfl, rfl⟩

theorem partAt_n30 {m : Bytes} {r b : Nat} {stp : DState} (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hr : r = (slotRef m a).p + 8) (hb : b = (slotRef m a).p)
    (hs : stp = nst m a) :
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp := by
  subst hr hb hs; exact Or.inl ⟨hpl, hk9, rfl, rfl, rfl⟩

theorem fieldsAt_p40 {m : Bytes} {v : Nat} {stf : DState} (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize ≠ 0) (hk9 : (nd m a).kind = Ssz.Layout.kindContainer) (hv : v = (slotRef m a).p)
    (hs : stf = st0 m a) : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf := by
  subst hv hs; exact ⟨hk9, rfl, Or.inr ⟨hpl, hz, rfl⟩⟩

theorem fieldsAt_n40 {m : Bytes} {v : Nat} {stf : DState} (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace)
    (hk9 : (nd m a).kind = Ssz.Layout.kindContainer) (hv : v = (slotRef m a).p) (hs : stf = nst m a) :
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf := by
  subst hv hs; exact ⟨hk9, rfl, Or.inl ⟨hpl, rfl⟩⟩

/-- From both runs at 5424 (every check passed), the rest of both. -/
theorem pair5424 (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} (d₁ : AtLf e₁ m₁ a u₁ evs₁ 5424) (d₂ : AtLf e₂ m₂ a u₂ evs₂ 5424)
    (lf : LF m₁ a) (ls : LS m₁ a)
    (nb1 : ¬((nd m₁ a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m₁ (pos m₁ a)).toNat))
    (nb2 : ¬((nd m₁ a).kind = Ssz.Layout.kindBitVector ∧ (nd m₁ a).length % 8 ≠ 0 ∧
      (Ssz.Layout.byteAt m₁ (pos m₁ a + (nd m₁ a).sszSize - 1)).toNat >>> ((nd m₁ a).length % 8) ≠ 0)) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have lf₂ := lf.agree ra
  have ls₂ := ls.agree ra
  obtain ⟨v₁, s₁, k₁⟩ := leaf_end pr.he₁ pr.A₁ d₁ lf.hpl lf.hz lf.hk9 lf.hk7 ls.hfit
  obtain ⟨v₂, s₂, k₂⟩ := leaf_end pr.he₂ pr.A₂ d₂ lf₂.hpl lf₂.hz lf₂.hk9 lf₂.hk7 ls₂.hfit
  have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr, ra.pos, ra.slot, ra.nd, ra.writes])
  have hst := leaf_walk lf.hpl lf.hz lf.hk9 lf.hk7 ls.hsc ls.hfit
  rw [if_neg nb1, if_neg nb2] at hst
  exact two.rest (j288 v₁ _ v₂ _ (leafSt m₁ a) hst k₁ (k₂.cast (leafSt_agree pr ra lf.hpl ls)))

end

end Ssz.ARM64.ssz_decode_value.Pub
