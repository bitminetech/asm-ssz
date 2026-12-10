import SszProofs.ARM64.ssz_decode_value.PubDef
import SszProofs.ARM64.ssz_decode_value.ProDone

/-!
Piece `PathProP` (P0) of the public trace of `ssz_decode_value` on ARM64: ENTER and the prologue
(6448 to 6520) of one call reach 6524 with the facts `At5276` (`pro_state`); both runs of a `Pr`
pair do so with the same events (the events depend on the base, the stack pointer and the
arguments only), so `Two` holds, and `J5276P` gives the rest.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (nodeRec)
open Ssz.ARM64.MerkleRec (pairEv)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events from the entry to 6524: ENTER and the prologue. -/
def proEv (base sp S N L K : BitVec 64) : List Event :=
  enterTrace base 6448 sp 192 ++ proTr base S N L K

/-- **One call reaches 5276.** The state after ENTER and the prologue: the segment from the entry,
the facts `At5276`. The events depend on the base, the stack pointer and the arguments only. -/
theorem pro_state {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a) :
    ∃ u, Seg e.base e.sha (ret e) e.state u
        (proEv e.base e.state.sp (S0 e.state) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
          (BitVec.ofNat 64 a.cursor)) ∧
      ∃ evs, At5276 e m a u evs := by
  obtain ⟨sE, c0, pc0⟩ := enter (ret := ret e) (W := WS e m a) (ready A)
  have sf : a.slot + 32 ≤ 2 ^ 64 := he.2.2.2.1
  have r0 : BitVec.ofNat 64 a.slot + 0#64 = BitVec.ofNat 64 (a.slot + 0) := ofNat_add _ _
  have r8 : BitVec.ofNat 64 a.slot + 8#64 = BitVec.ofNat 64 (a.slot + 8) := ofNat_add _ _
  have r16 : BitVec.ofNat 64 a.slot + 16#64 = BitVec.ofNat 64 (a.slot + 16) := ofNat_add _ _
  have r24 : BitVec.ofNat 64 a.slot + 24#64 = BitVec.ofNat 64 (a.slot + 24) := ofNat_add _ _
  have n0 : BitVec.ofNat 64 a.node + 0#64 = BitVec.ofNat 64 a.node := BitVec.add_zero _
  obtain ⟨nf, nr⟩ := node_rdv he 0 (by omega)
  simp only [Nat.add_zero] at nf nr
  have okP := rdok he A (x := a.slot + 0) (by omega) (slot_rdv (by omega))
  have okB := rdok he A (x := a.slot + 8) (by omega) (slot_rdv (by omega))
  have okF := rdok he A (x := a.slot + 16) (by omega) (slot_rdv (by omega))
  have okS := rdok he A (x := a.slot + 24) (by omega) (slot_rdv (by omega))
  have okK := rdok he A nf nr
  rw [← r0] at okP; rw [← r8] at okB; rw [← r16] at okF; rw [← r24] at okS; rw [← n0] at okK
  rw [← x2_T0 A] at okP okB okF okS; rw [← x1_T0 A] at okK
  have rc : ∀ k, k < 16 → (T0 e).mem.canRead ((T0 e).readReg64 (.gpr 3#5) + 0#64 + BitVec.ofNat 64 k) 1 = true := by
    rw [x3_T0 A]; exact fun k hk => cur_rd_T0 he A hk
  obtain ⟨u, sg, cu, po⟩ := pro (ret := ret e) c0 pc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl (al_T0 A) rc
    (fun k hk => fr_wr_T0 A hk) (fun p hp => fr_ws A hp) okP okB okF okS okK
  have val : ∀ x, x + 8 ≤ 2 ^ 64 → (∀ q, Ssz.Layout.Within x 8 q → RdV m a q) →
      (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := fun x hx h => rd_val0 A hx h
  have same := po.same
  rw [x1_T0 A, x2_T0 A, x3_T0 A, sp_T0] at sg
  have core : Core e m a u (proTr e.base (S0 e.state) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
      (BitVec.ofNat 64 a.cursor)) := by
    refine ⟨sg, cu, good_pro he A, by rw [po.x19, x0_T0 A], by rw [po.x20, x1_T0 A], by rw [po.x21, x3_T0 A],
      ?_, ?_, ?_⟩
    · intro k hk
      have h := po.saved k hk
      rw [sp_T0, x3_T0 A, BitVec.add_zero] at h
      rw [h, cur_T0 he A hk]
    · have h := po.v144
      rw [sp_T0, x2_T0 A, r0, val _ (by omega) (slot_rdv (by omega))] at h
      rw [h]; rfl
    · have h := po.v152
      rw [sp_T0, x2_T0 A, r16, val _ (by omega) (slot_rdv (by omega))] at h
      rw [h]; rfl
  refine ⟨u, sE.trans sg, _, core, po.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [po.x22, x2_T0 A, r0, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x23, x2_T0 A, r8, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x9, x2_T0 A, r16, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x25, x2_T0 A, r24, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x24, x1_T0 A, n0, val _ nf nr, nd, (node_of he).2.2]; rfl
  · show _ = u64At m a.cursor
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => cur_byte he A same (by omega)
  · have h8 : (st0 m a).next % 2 ^ 64 = u64At m (a.cursor + 8) :=
      Nat.mod_eq_of_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m _)
    rw [h8]
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => by
      have := cur_byte he A same (i := 8 + i) (by omega)
      rwa [← Nat.add_assoc] at this
  · intro _ p x h
    simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at h

/-- **`PathProP`.** -/
theorem pathProP : PathProP := by
  intro e₁ e₂ m₁ m₂ a pr J
  obtain ⟨u₁, s₁, evs₁, h₁⟩ := pro_state pr.he₁ pr.A₁
  obtain ⟨u₂, s₂, evs₂, h₂⟩ := pro_state pr.he₂ pr.A₂
  have eq : proEv e₁.base e₁.state.sp (S0 e₁.state) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
        (BitVec.ofNat 64 a.cursor) =
      proEv e₂.base e₂.state.sp (S0 e₂.state) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
        (BitVec.ofNat 64 a.cursor) := by
    simp only [S0]
    rw [pr.base, pr.sp]
  exact (Two.of_eq s₁ (eq ▸ s₂)).rest (J u₁ evs₁ u₂ evs₂ h₁ h₂)

end Ssz.ARM64.ssz_decode_value.Pub
