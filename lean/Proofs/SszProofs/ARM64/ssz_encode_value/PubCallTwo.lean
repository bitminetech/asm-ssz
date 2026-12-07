import SszProofs.ARM64.ssz_encode_value.PubCall
import SszProofs.ARM64.ssz_level_root.PubAgree

/-!
One child call in both runs: the callee's events are equal (`callee_two`), by the
induction hypothesis `IHP` at the callee's entry. The two call memories agree on the
callee's `RdE` (`cagree`): its shared bytes and its value are the parent's (unchanged
since the parent's entry, and the same in both runs), its slot's three words and
`cursor.out` hold the same numbers in both runs, and the cursor's second word is the
parent's.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 HoldsBytes SlotRef slotAt descriptorAt addr)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall CallFacts)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs ChildSetup)
open Ssz.Proofs.Reference.Frame (SlotAgree AgreeOn sharedReads_frame nodeIndex_same)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The callee's memory at a BL state. -/
def cm (u : State) : Bytes := fun p => u.mem.read8 p

/-- The callee's arguments for node `j`. -/
def cA (m : Bytes) (a : Args) (e : Env) (j : Nat) : Args := childArgs m a j (slA e).toNat

/-- The callee's environment at a BL state. -/
def cE (e : Env) (off : BitVec 64) (u : State) (j : Nat) (m : Bytes) (a : Args) : Env :=
  calleeEnv e.base e.sha (.bl off) u (levelStack (cm u) (cA m a e j))

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem slA_eq (P : EntryPair e₁ e₂ m₁ m₂ a) : slA e₂ = slA e₁ := by unfold slA; rw [P.hT]

theorem cargs_eq (P : EntryPair e₁ e₂ m₁ m₂ a) (j : Nat) : cA m₂ a e₂ j = cA m₁ a e₁ j := by
  unfold cA childArgs
  show (⟨a.ctx, (D m₂ a).nodeAddr j, (slA e₂).toNat, a.cursor, a.desc⟩ : Args) =
    ⟨a.ctx, (D m₁ a).nodeAddr j, (slA e₁).toNat, a.cursor, a.desc⟩
  rw [P.nodeAddr j, slA_eq P]

/-- A byte of three words that hold the same numbers. -/
theorem slot_bytes {x : Nat} {q₁ q₂ : Bytes} (hx : x + 24 ≤ 2 ^ 64) (h : slotAt q₁ x = slotAt q₂ x) {p : Address}
    (hp : Ssz.Layout.Within x 24 p) : q₁ p = q₂ p := by
  obtain ⟨i, hi, rfl⟩ := MerkleRec.within_addr' hp
  have hP : u64At q₁ x = u64At q₂ x := congrArg SlotRef.p h
  have hB : u64At q₁ (x + 8) = u64At q₂ (x + 8) := congrArg SlotRef.b h
  have hF : u64At q₁ (x + 16) = u64At q₂ (x + 16) := congrArg SlotRef.form h
  by_cases h8 : i < 8
  · exact MerkleRec.byte_of_u64 hP h8
  by_cases h16 : i < 16
  · have := MerkleRec.byte_of_u64 hB (i := i - 8) (by omega)
    rwa [show x + 8 + (i - 8) = x + i by omega] at this
  · have := MerkleRec.byte_of_u64 hF (i := i - 16) (by omega)
    rwa [show x + 16 + (i - 16) = x + i by omega] at this

/-- The two call memories agree on the callee's `RdE`. -/
theorem cagree (P : EntryPair e₁ e₂ m₁ m₂ a) {u₁ u₂ : State} {j : Nat} {t : SlotRef} {pre : ByteArray} {n : Nat}
    (c₁ : Ctx e₁.base e₁.sha (T0 e₁) F18 (WS e₁ m₁ a) u₁) (c₂ : Ctx e₂.base e₂.sha (T0 e₂) F18 (WS e₂ m₂ a) u₂)
    (hs₁ : slotAt (cm u₁) (slA e₁).toNat = t) (hs₂ : slotAt (cm u₂) (slA e₂).toNat = t)
    (cu₁ : HoldsU64 (cm u₁) a.cursor n) (cu₂ : HoldsU64 (cm u₂) a.cursor n)
    (hc : ParentCall m₁ a j t pre) :
    ∀ p, RdE (cm u₁) (cA m₁ a e₁ j) p → cm u₁ p = cm u₂ p := by
  have he₁ := P.he₁
  have v₁ : ∀ q, RdV m₁ a q → cm u₁ q = m₁ q := fun q hq => val8 P.he₁ P.A₁ c₁ hq
  have v₂ : ∀ q, RdV m₂ a q → cm u₂ q = m₂ q := fun q hq => val8 P.he₂ P.A₂ c₂ hq
  have dbEq : Ssz.Layout.descriptorBytes m₂ a.desc = Ssz.Layout.descriptorBytes m₁ a.desc :=
    Ssz.Proofs.Reference.Frame.descriptorBytes_frame he₁.1.1 fun q hq => (P.ag q (Or.inl (Or.inl hq))).symm
  have hA : SlotAgree m₁ m₂ a.desc (nodeIndex m₁ a) (slotRef m₁ a) :=
    ⟨he₁.1.1, slotValid he₁, fun q hq => (P.ag q (Or.inl (Or.inl hq))).symm,
      fun q hq => (P.ag q (Or.inr (Or.inr (Or.inr hq)))).symm⟩
  have spEq : slotSpan (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
      slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
    rw [P.idx, P.slot]; exact hA.slotSame.span
  have viaSh : ∀ q, (Ssz.Layout.descriptorBytes m₁ a.desc q ∨ Ssz.Layout.Within a.ctx 24 q) →
      cm u₁ q = cm u₂ q := fun q hq => by
    rcases hq with hq | hq
    · rw [v₁ q (Or.inl (Or.inl hq)), P.ag q (Or.inl (Or.inl hq)), v₂ q (Or.inl (Or.inl (by rw [dbEq]; exact hq)))]
    · have h64 : Ssz.Layout.Within a.ctx 64 q := by unfold Ssz.Layout.Within at hq ⊢; omega
      rw [v₁ q (Or.inl (Or.inr (Or.inl h64))), P.ag q (Or.inl (Or.inr hq)),
        v₂ q (Or.inl (Or.inr (Or.inl h64)))]
  have viaSp : ∀ q, slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) q → cm u₁ q = cm u₂ q := fun q hq => by
    rw [v₁ q (Or.inr (Or.inr hq)), P.ag q (Or.inr (Or.inr (Or.inr hq))),
      v₂ q (Or.inr (Or.inr (by rw [spEq]; exact hq)))]
  intro p hp
  rcases hp with hp | hp | hp | hp
  · rcases hp with hd | hc
    · have e1 : Ssz.Layout.descriptorBytes (cm u₁) a.desc = Ssz.Layout.descriptorBytes m₁ a.desc :=
        Ssz.Proofs.Reference.Frame.descriptorBytes_frame he₁.1.1 (fun q hq => v₁ q (Or.inl (Or.inl hq)))
      have hd' : Ssz.Layout.descriptorBytes (cm u₁) a.desc p := hd
      rw [e1] at hd'
      exact viaSh p (Or.inl hd')
    · exact viaSh p (Or.inr hc)
  · have hsl : (cA m₁ a e₁ j).slot = (slA e₁).toNat := rfl
    rw [hsl] at hp
    have hx : (slA e₁).toNat + 24 ≤ 2 ^ 64 := by
      have := slot_stack he₁ P.A₁ (p := slA e₁) (by unfold Ssz.Layout.Within; omega)
      have := (slA e₁).isLt
      have tsp := (T0_sp he₁ P.A₁).2.1
      have h144 := stack144 he₁
      have room := P.A₁.stackRoom
      have slN : (slA e₁).toNat = (T0 e₁).sp.toNat + 96 := by
        unfold slA; rw [BitVec.toNat_add]; simp; omega
      omega
    refine slot_bytes hx ?_ hp
    rw [hs₁, ← hs₂, slA_eq P]
  · have hcu : (cA m₁ a e₁ j).cursor = a.cursor := rfl
    rw [hcu] at hp
    obtain ⟨i, hi, rfl⟩ := MerkleRec.within_addr' hp
    exact MerkleRec.byte_of_u64 (cu₁.2.trans cu₂.2.symm) hi
  · obtain ⟨hcv, hsub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot he₁ hc
    have hA₁ : SlotAgree m₁ (cm u₁) a.desc (nodeIndex m₁ a) (slotRef m₁ a) :=
      ⟨he₁.1.1, slotValid he₁, fun q hq => v₁ q (Or.inl (Or.inl hq)), fun q hq => v₁ q (Or.inr (Or.inr hq))⟩
    have hC := hA₁.sub j t hcv hsub
    have hS := hC.same
    have hni : nodeIndex (cm u₁) (cA m₁ a e₁ j) = j := by
      show (descriptorAt (cm u₁) a.desc).nodeIndex ((descriptorAt m₁ a.desc).nodeAddr j) = j
      rw [nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
    have hsr : slotRef (cm u₁) (cA m₁ a e₁ j) = t := hs₁
    have hp' : slotSpan (descriptorAt (cm u₁) a.desc) (cm u₁) (nodeIndex (cm u₁) (cA m₁ a e₁ j))
        (slotRef (cm u₁) (cA m₁ a e₁ j)) p := hp
    rw [hni, hsr, hC.slotSame.span] at hp'
    exact viaSp p (hsub p hp')

/-- The callee's events in both runs are equal. -/
theorem callee_two (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {u₁ u₂ f₁ f₂ : State} {evs₁ evs₂ : List Event}
    {off : BitVec 64} {j : Nat} {t : SlotRef} {pre : ByteArray} {n : Nat}
    (c₁ : Ctx e₁.base e₁.sha (T0 e₁) F18 (WS e₁ m₁ a) u₁) (c₂ : Ctx e₂.base e₂.sha (T0 e₂) F18 (WS e₂ m₂ a) u₂)
    (hs₁ : slotAt (cm u₁) (slA e₁).toNat = t) (hs₂ : slotAt (cm u₂) (slA e₂).toNat = t)
    (cu₁ : HoldsU64 (cm u₁) a.cursor n) (cu₂ : HoldsU64 (cm u₂) a.cursor n)
    (hc : ParentCall m₁ a j t pre)
    (w₁ : DWalk e₁.base e₁.sha 0 (cE e₁ off u₁ j m₁ a).state f₁ evs₁)
    (w₂ : DWalk e₂.base e₂.sha 0 (cE e₂ off u₂ j m₂ a).state f₂ evs₂)
    (en₁ : entry (cm u₁) (cA m₁ a e₁ j)) (en₂ : entry (cm u₂) (cA m₂ a e₂ j))
    (ad₁ : Adm (cE e₁ off u₁ j m₁ a) (cm u₁) (cA m₁ a e₁ j)) (ad₂ : Adm (cE e₂ off u₂ j m₂ a) (cm u₂) (cA m₂ a e₂ j))
    (lt₁ : encMeasure (cm u₁) (cA m₁ a e₁ j) < encMeasure m₁ a) : evs₁ = evs₂ := by
  have ca := cargs_eq P j
  rw [ca] at en₂ ad₂
  have sp : (cE e₁ off u₁ j m₁ a).state.sp = (cE e₂ off u₂ j m₂ a).state.sp := by
    unfold cE; rw [MerkleRec.callee_sp, MerkleRec.callee_sp, c₁.sp, c₂.sp, P.hT]
  exact ihp.1 _ _ en₁ lt₁ _ _ (cm u₂) f₁ f₂ evs₁ evs₂ en₂ ad₁ ad₂ P.hb.symm P.hs.symm sp
    (cagree P c₁ c₂ hs₁ hs₂ cu₁ cu₂ hc) w₁ w₂

end

end Ssz.ARM64.ssz_encode_value
