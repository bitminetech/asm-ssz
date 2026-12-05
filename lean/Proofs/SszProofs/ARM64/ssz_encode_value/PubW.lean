import SszProofs.ARM64.ssz_encode_value.PubBase
import SszProofs.ARM64.ssz_encode_value.Body
import SszProofs.Reference.FrameContractCodec

/-!
Two runs of one call of `ssz_encode_value` side by side.

- `AtW`, `DoneW`: `At` and `Done` without the footprint, the result and the step count:
  only the segment from the state after ENTER, `Ctx` and the argument registers (`AtW`),
  or the segment, `Ctx` and label 90 (`DoneW`). The two-run proof needs no more:
  `walkW_of_done` closes one call from `DoneW`.
- `DoneW2`: both runs reach label 90 with the same events; `pubE_of_doneW2` gives `PubE`.
- `Run2 e₁ e₂ m₁ m₂ a`: the two runs: both entries, both admissible, the same placement and
  SP, memories that agree on `RdE m₁ a`. Its lemmas: every value the dispatch reads is
  the same in both memories (`u64`, `slot`, `nd`, `out`, `wrc`, `nodeRec`, `nodeAddr`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.Reference (nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `At` without the footprint. -/
structure AtW (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  seg : Seg e.base e.sha (ret e) (T0 e) u evs
  ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) u
  x19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.node
  x21 : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor

theorem At.w {u : State} {evs : List Event} (h : At e m a u evs) : AtW e m a u evs :=
  ⟨h.seg, h.ctx, h.x19, h.x20, h.x21⟩

theorem AtW.ext {u v : State} {evs evs' : List Event} (h : AtW e m a u evs)
    (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (r : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    AtW e m a v (evs ++ evs') :=
  ⟨h.seg.trans sg, c, by rw [r _ (Or.inl rfl), h.x19], by rw [r _ (Or.inr (Or.inl rfl)), h.x20],
    by rw [r _ (Or.inr (Or.inr rfl)), h.x21]⟩

/-- `Done` without the footprint. -/
structure DoneW (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  seg : Seg e.base e.sha (ret e) (T0 e) u evs
  ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) u
  pc : u.pc = e.base + BitVec.ofNat 64 4560

/-- The whole walk of one call from `DoneW` at label 90. -/
theorem walkW_of_done (he : EntryK m a) (A : Adm e m a) {u : State} {evs : List Event} (D : DoneW e m a u evs) :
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
    have h1 := A.spAligned; have h2 := Nat.le_trans (stack144 he.entry) A.stackRoom
    unfold S0; bv_omega
  obtain ⟨fin, tw, -⟩ := tail D.ctx D.pc (by decide) rfl frameOut frameRd al
  have seg0 := (enter (ret := ret e) (W := Wset e (writable m a)) (ready A he)).1
  exact ⟨fin, (seg0.walk (D.seg.walk tw)).1⟩

end

/-- Both runs reach label 90 with the same events. -/
def DoneW2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∃ u₁ u₂ evs, DoneW e₁ m₁ a u₁ evs ∧ DoneW e₂ m₂ a u₂ evs

/-- Both native entries agree on the encoder’s public reads. -/
structure EntryPair (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  he₁ : entry m₁ a
  he₂ : entry m₂ a
  A₁ : Adm e₁ m₁ a
  A₂ : Adm e₂ m₂ a
  hb : e₂.base = e₁.base
  hs : e₂.sha = e₁.sha
  hsp : e₂.state.sp = e₁.state.sp
  ag : ∀ p, RdE m₁ a p → m₁ p = m₂ p

namespace EntryPair

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : EntryPair e₁ e₂ m₁ m₂ a)
include P

open Ssz.Proofs.Reference.Frame

theorem agree : AgreeOn (RdE m₁ a) m₁ m₂ := fun p hp => (P.ag p hp).symm

theorem hT : (T0 e₂).sp = (T0 e₁).sp := by
  rw [sp_T0, sp_T0]; unfold S0; rw [P.hsp]

theorem u64 {x : Nat} (hx : x + 8 ≤ 2 ^ 64) (h : ∀ q, Ssz.Layout.Within x 8 q → RdE m₁ a q) :
    Ssz.Layout.u64At m₂ x = Ssz.Layout.u64At m₁ x :=
  u64At_same (sameBytes_of_agree (fun p hp => (P.ag p (h p hp)).symm) hx)

theorem desc : DescSame (D m₁ a) (D m₂ a) :=
  descSame_of_agree P.he₁.1.1 fun p hp => (P.ag p (Or.inl (Or.inl hp))).symm

theorem idx : nodeIndex m₂ a = nodeIndex m₁ a := nodeIndex_same P.desc a.node

theorem slot : slotRef m₂ a = slotRef m₁ a :=
  slotAt_same (sameBytes_of_agree (fun p hp => (P.ag p (Or.inr (Or.inl hp))).symm)
    (by have := slot_fits P.he₁; omega))

theorem outE : out m₂ a = out m₁ a :=
  u64At_same (sameBytes_of_agree (fun p hp => (P.ag p (Or.inr (Or.inr (Or.inl
    (by unfold Ssz.Layout.Within at hp ⊢; omega))))).symm) (by have := cur_fits P.he₁; omega))

theorem oc : Oc m₂ a = Oc m₁ a := by unfold Oc; rw [P.outE]

theorem wrc : wrc m₂ a = wrc m₁ a := by
  have hx := sameBytes_of_agree (a := a.ctx) (n := 24) (fun p hp => (P.ag p (Or.inl (Or.inr hp))).symm)
    (by have := P.he₁.1.2.2.1; unfold Ssz.Layout.Fits at this; omega)
  unfold Ssz.ARM64.ssz_encode_value.wrc Ssz.Layout.ctxWrite
  rw [u64_in hx 16 (by omega)]

theorem nodeAddr (j : Nat) : (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j := nodeAddr_same P.desc j

theorem nodeRec {j : Nat} (hj : j < (D m₁ a).nodesCount) : nodeRec (D m₂ a) j = nodeRec (D m₁ a) j := by
  have h := P.desc.node j
  have hj' : j < (D m₂ a).nodesCount := by rw [P.desc.nodesCount]; exact hj
  unfold Ssz.Layout.Descriptor.node? at h
  rw [if_pos hj, if_pos hj'] at h
  exact Option.some.inj h

theorem nd : nd m₂ a = nd m₁ a := by
  unfold Ssz.ARM64.ssz_encode_value.nd
  rw [P.idx]; exact P.nodeRec (node_of P.he₁).1


/-- Agreement of the public read footprint gives the same reference verdict and encoding. -/
theorem encode_eq :
    Ssz.Reference.encodeValue (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
      Ssz.Reference.encodeValue (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
  obtain ⟨⟨hdv, _⟩, _, _, _, hsv, _⟩ := P.he₁
  rw [P.idx, P.slot]
  exact encodeValue_frame_at (m := m₁) (m' := m₂) (d := a.desc) (i := nodeIndex m₁ a)
    (s := slotRef m₁ a) hdv (fun p hp => (P.ag p (Or.inl (Or.inl hp))).symm)
    hsv (fun p hp => (P.ag p (Or.inr (Or.inr (Or.inr hp)))).symm)

end EntryPair

/-- The two runs of one step. -/
structure Run2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  he₁ : EntryK m₁ a
  he₂ : entry m₂ a
  A₁ : Adm e₁ m₁ a
  A₂ : Adm e₂ m₂ a
  hb : e₂.base = e₁.base
  hs : e₂.sha = e₁.sha
  hsp : e₂.state.sp = e₁.state.sp
  ag : ∀ p, RdE m₁ a p → m₁ p = m₂ p

namespace Run2

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Run2 e₁ e₂ m₁ m₂ a)
include P

open Ssz.Proofs.Reference.Frame

def entries : EntryPair e₁ e₂ m₁ m₂ a :=
  ⟨P.he₁.entry, P.he₂, P.A₁, P.A₂, P.hb, P.hs, P.hsp, P.ag⟩

theorem agree : AgreeOn (RdE m₁ a) m₁ m₂ := P.entries.agree

theorem hT : (T0 e₂).sp = (T0 e₁).sp := P.entries.hT

theorem u64 {x : Nat} (hx : x + 8 ≤ 2 ^ 64) (h : ∀ q, Ssz.Layout.Within x 8 q → RdE m₁ a q) :
    Ssz.Layout.u64At m₂ x = Ssz.Layout.u64At m₁ x := P.entries.u64 hx h

theorem desc : DescSame (D m₁ a) (D m₂ a) := P.entries.desc

theorem idx : nodeIndex m₂ a = nodeIndex m₁ a := P.entries.idx

theorem slot : slotRef m₂ a = slotRef m₁ a := P.entries.slot

theorem outE : out m₂ a = out m₁ a := P.entries.outE

theorem oc : Oc m₂ a = Oc m₁ a := P.entries.oc

theorem wrc : wrc m₂ a = wrc m₁ a := P.entries.wrc

theorem nodeAddr (j : Nat) : (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j := P.entries.nodeAddr j

theorem nodeRec {j : Nat} (hj : j < (D m₁ a).nodesCount) : nodeRec (D m₂ a) j = nodeRec (D m₁ a) j :=
  P.entries.nodeRec hj

theorem nd : nd m₂ a = nd m₁ a := P.entries.nd

/-- The reference also accepts at the second memory. -/
theorem k₂ : EntryK m₂ a := by
  obtain ⟨bytes, hb⟩ := P.he₁.ok
  exact ⟨P.he₂, bytes, P.entries.encode_eq.trans hb⟩

end Run2

/-- `PubE` from `DoneW2` at every two runs. -/
theorem pubE_of_doneW2 {m₁ : Bytes} {a : Args}
    (h : ∀ (e₁ e₂ : Env) (m₂ : Bytes), Run2 e₁ e₂ m₁ m₂ a → DoneW2 e₁ e₂ m₁ m₂ a) (he₁ : EntryK m₁ a) :
    PubE m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ A₁ A₂ hb hs hsp ag w₁ w₂
  have P : Run2 e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb.symm, hs.symm, hsp.symm, ag⟩
  obtain ⟨u₁, u₂, evs, D₁, D₂⟩ := h e₁ e₂ m₂ P
  obtain ⟨_, k₁⟩ := walkW_of_done he₁ A₁ D₁
  obtain ⟨_, k₂⟩ := walkW_of_done P.k₂ A₂ D₂
  rw [(w₁.unique k₁).2, (w₂.unique k₂).2, hb, hsp]

end Ssz.ARM64.ssz_encode_value
