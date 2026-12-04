import SszProofs.ARM64.ssz_encode_value.Rd
import SszProofs.ARM64.ssz_value_level.Entry

/-!
`At e m a u evs`: a state `u` of the call after the events `evs` from the state after
ENTER: the segment, `Ctx`, the guarantees of the events, and X19 = ctx, X20 = node,
X21 = cursor. `pro_at`: ENTER and the prologue (28 to 52) to 56, with X22, X23, X9
holding the slot and X24 the node's kind.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The good events of the call so far. -/
abbrev GoodE (e : Env) (m : Bytes) (a : Args) (evs : List Event) : Prop :=
  Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a) evs

/-- A state of the call. -/
structure At (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  seg : Seg e.base e.sha (ret e) (T0 e) u evs
  ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) u
  good : GoodE e m a evs
  x19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.node
  x21 : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor

section
variable {e : Env} {m : Bytes} {a : Args}

theorem At.ext {u v : State} {evs evs' : List Event} (h : At e m a u evs)
    (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v) (g : GoodE e m a evs')
    (r : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    At e m a v (evs ++ evs') :=
  ⟨h.seg.trans sg, c, h.good.append g, by rw [r _ (Or.inl rfl), h.x19], by rw [r _ (Or.inr (Or.inl rfl)), h.x20],
    by rw [r _ (Or.inr (Or.inr rfl)), h.x21]⟩

theorem sp_T0 : (T0 e).sp = S0 e.state := (enter_regs e.state 144).1

theorem x0_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
  rw [(enter_regs e.state 144).2.2.2.2.1 _ (by decide)]; exact A.argRegs 0 (by simp [argList])
theorem x1_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.node := by
  rw [(enter_regs e.state 144).2.2.2.2.1 _ (by decide)]; exact A.argRegs 1 (by simp [argList])
theorem x2_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.slot := by
  rw [(enter_regs e.state 144).2.2.2.2.1 _ (by decide)]; exact A.argRegs 2 (by simp [argList])
theorem x3_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor := by
  rw [(enter_regs e.state 144).2.2.2.2.1 _ (by decide)]; exact A.argRegs 3 (by simp [argList])

theorem slot_fits (he : EntryK m a) : a.slot + 32 ≤ 2 ^ 64 := he.1.2.2.2.1

theorem slot_rdv {c : Nat} (hc : c + 8 ≤ 32) : ∀ q, Ssz.Layout.Within (a.slot + c) 8 q → RdV m a q := fun q hq =>
  Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega))

/-- The node of the call. -/
theorem node_of (he : EntryK m a) :
    nodeIndex m a < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr (nodeIndex m a) ∧
      nodeRec (D m a) (nodeIndex m a) = Ssz.Layout.nodeAt m a.node := by
  obtain ⟨j, hj, hn⟩ := he.1.2.1
  have hi : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn]; exact Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr _ j
  rw [hi]
  exact ⟨hj, hn, by rw [hn]; rfl⟩

/-- Bytes of node record `j` at offset `c`. -/
theorem node_bytes (he : EntryK m a) (j : Nat) (hj : j < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    (D m a).nodeAddr j + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within ((D m a).nodeAddr j + c) 8 p → RdV m a p := by
  have := Ssz.ARM64.ssz_value_level.node_rec he.1.1.1 j hj
  have hf : a.desc + (D m a).size ≤ 2 ^ 64 := he.1.1.1.2.1
  rw [show D m a = Ssz.Layout.descriptorAt m a.desc from rfl] at *
  refine ⟨by omega, fun p hp => Or.inl (Or.inl ?_)⟩
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

theorem node_rdv (he : EntryK m a) (c : Nat) (hc : c + 8 ≤ 72) :
    a.node + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within (a.node + c) 8 p → RdV m a p := by
  obtain ⟨hi, hn, _⟩ := node_of he
  have := node_bytes he _ hi c hc
  rw [← hn] at this; exact this

theorem ofNat_add (x c : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 c = BitVec.ofNat 64 (x + c) :=
  (BitVec.ofNat_add x c).symm

theorem low0' (he : EntryK m a) (A : Adm e m a) : (e.state.sp - (T0 e).sp).toNat ≤ levelStack m a := by
  rw [sp_T0]; exact low0 A he

end

end Ssz.ARM64.ssz_encode_value
