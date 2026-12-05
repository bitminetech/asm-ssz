import SszProofs.ARM64.ssz_decode_value.ProDone
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (nodeRec)
open Ssz.ARM64.MerkleRec (pairEv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem path_pro_keeping (stB : Bytes → Args → Nat) :
    ∀ e m a, entry m a → bmachine.admissible e m a → J5276K stB e m a → DoneKeeping e m a stB := by
  intro e m a he adm J
  have A : Adm e m a := adm
  obtain ⟨_, c0, pc0⟩ := enter (ret := ret e) (W := WS e m a) (ready A)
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
  erw [x1_T0 A, x2_T0 A, x3_T0 A, sp_T0] at sg
  have core : Core e m a u (proTr e.base (S0 e.state) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
      (BitVec.ofNat 64 a.cursor)) := by
    refine ⟨sg, cu, good_pro he A, by rw [po.x19, x0_T0 A], by rw [po.x20, x1_T0 A], by rw [po.x21, x3_T0 A],
      ?_, ?_, ?_⟩
    · intro k hk
      have h := po.saved k hk
      erw [sp_T0] at h
      rw [x3_T0 A, BitVec.add_zero] at h
      rw [h, cur_T0 he A hk]
    · have h := po.v144
      erw [sp_T0] at h
      rw [x2_T0 A, r0, val _ (by omega) (slot_rdv (by omega))] at h
      rw [h]; rfl
    · have h := po.v152
      erw [sp_T0] at h
      rw [x2_T0 A, r16, val _ (by omega) (slot_rdv (by omega))] at h
      rw [h]; rfl
  refine J u _ core (by simp [proTr]) po.pc ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ (keepsUnstored_prologue A same)
  · rw [po.x22, x2_T0 A, r0, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x23, x2_T0 A, r8, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x9, x2_T0 A, r16, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x25, x2_T0 A, r24, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x24, x1_T0 A, n0, val _ nf nr, nd, (node_of he).2.2]; rfl
  · show _ = u64At m a.cursor
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => cur_byte he A same (by omega)
  · have h8 : (st0 m a).next % 2 ^ 64 = u64At m (a.cursor + 8) := Nat.mod_eq_of_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m _)
    rw [h8]
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => by
      have := cur_byte he A same (i := 8 + i) (by omega)
      rwa [← Nat.add_assoc] at this
  · intro _ p x h
    simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at h

end
end Ssz.ARM64.ssz_decode_value
