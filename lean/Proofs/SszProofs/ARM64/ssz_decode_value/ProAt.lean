import SszProofs.ARM64.ssz_decode_value.Paths
import SszProofs.ARM64.Bridge
import SszProofs.ARM64.Projection
import SszProofs.ARM64.ssz_value_level.Entry

/-!
ENTER and the prologue of `ssz_decode_value` to the state at 6524 (`path_pro : PathPro stB`
for every `stB` of at least 2^7 events).

- `RdV m a`: readable bytes other than the cursor (shared bytes, the slot, the encoding).
  They are outside the write set (`rdv_not_w`), so loads of them are `RdOk` and keep their
  entry values (`rdok`, `rd_val0`).
- `cur_T0`: the cursor bytes after ENTER are the entry bytes.
- `pro_core`: the state at 6524 meets `Core`, the registers of `J5276` and `CurAt` at
  `st0 m a`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (nodeRec)
open Ssz.ARM64.MerkleRec (pairEv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state after ENTER. -/
abbrev T0 (e : Env) : State := enterState e.state 192

/-- The write set of the call. -/
abbrev WS (e : Env) (m : Bytes) (a : Args) : BitVec 64 → Prop := Wset e (writable m a)

/-- Readable bytes other than the cursor. -/
def RdV (m : Bytes) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Ssz.Layout.Within a.slot 32 p ∨
    Ssz.Layout.Within (pos m a) (endAddr m a - pos m a) p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem rdv_readable {p : Address} (h : RdV m a p) : readable m a p := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem apart_nw {x n y k : Nat} {p : Address} (h : Ssz.Layout.Apart x n y k) (hp : Ssz.Layout.Within y k p) :
    ¬Ssz.Layout.Within x n p := by
  unfold Ssz.Layout.Apart at h; unfold Ssz.Layout.Within at hp ⊢; omega

theorem rdv_cursor (he : entry m a) {p : Address} (h : RdV m a p) : ¬Ssz.Layout.Within a.cursor 16 p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cS, cSl, cE, _⟩ := he
  obtain ⟨s1, s2, s3, s4⟩ := cS
  rcases h with (h | h | h | h) | h | h
  · exact apart_nw s1 h
  · exact apart_nw s2 h
  · exact apart_nw s3 h
  · exact apart_nw s4 h
  · exact apart_nw cSl h
  · rcases cE with h0 | cE
    · unfold Ssz.Layout.Within at h; omega
    · exact apart_nw cE h

theorem rdv_not_writable (he : entry m a) {p : Address} (h : RdV m a p) : ¬writable m a p := by
  have hc := rdv_cursor he h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
  rintro (hp | ⟨hwr, hp⟩)
  · exact hc hp
  · obtain ⟨_, hv, _⟩ := (writeRegion_iff m a).mp wr hwr
    obtain ⟨_, n2, n3, n4⟩ := hv p hp
    rcases h with h | h | h
    · exact n4 h
    · exact n2 h
    · exact n3 h

theorem rdv_not_stack (A : Adm e m a) {p : Address} (h : RdV m a p) : ¬Contract.stack e p :=
  fun hs => (A.stackApart p hs).2.1 (rdv_readable h)

theorem rdv_not_w (he : entry m a) (A : Adm e m a) {p : Address} (h : RdV m a p) : ¬WS e m a p := by
  rintro (hw | ⟨hs, _⟩)
  · exact rdv_not_writable he h hw
  · exact rdv_not_stack A h hs

theorem cur_not_stack (A : Adm e m a) {p : Address} (h : Ssz.Layout.Within a.cursor 16 p) : ¬Contract.stack e p :=
  fun hs => (A.stackApart p hs).2.1 (Or.inr (Or.inr (Or.inl h)))

/-- A byte outside the stack keeps its entry value after ENTER. -/
theorem read8_T0' (A : Adm e m a) {p : Address} (hs : ¬Contract.stack e p) :
    (T0 e).mem.read8 p = m p := by
  have h1 := (stack192 : 192 ≤ levelStack m a)
  rw [(enter_regs e.state 192).2.2.2.2.2, enter_outside _ _ _ _ ?_, A.memory]
  intro hp
  apply hs
  unfold Contract.stack; rw [A.stackBytes]
  unfold Within at hp
  have := A.stackRoom
  constructor <;> bv_omega

/-- A u64 outside the stack keeps its entry value after ENTER. -/
theorem rd64_T0 (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (hs : ∀ q, Ssz.Layout.Within x 8 q → ¬Contract.stack e q) :
    (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  rw [u64At_read64 m e.state.mem A.memory x, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply read64_congr
  intro k hk
  have hq := within_offset_nat hx hk
  rw [read8_T0' A (hs _ hq), A.memory]

theorem rdok (he : entry m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) : RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 x) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [(enter_regs e.state 192).2.2.2.2.2]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (rdv_readable (h _ (within_offset_nat hx hi))))
  · rw [within_nat_iff hx] at hp
    exact rdv_not_w he A (h p hp)

theorem rd_val0 (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) :
    (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) :=
  rd64_T0 A hx fun q hq => rdv_not_stack A (h q hq)

theorem slot_rdv {c : Nat} (hc : c + 8 ≤ 32) : ∀ q, Ssz.Layout.Within (a.slot + c) 8 q → RdV m a q := fun q hq =>
  Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega))

/-- The node of the call. -/
theorem node_of (he : entry m a) :
    nodeIndex m a < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr (nodeIndex m a) ∧
      nodeRec (D m a) (nodeIndex m a) = Ssz.Layout.nodeAt m a.node := by
  obtain ⟨j, hj, hn⟩ := he.2.1
  have hi : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn]; exact Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr _ j
  rw [hi]
  exact ⟨hj, hn, by rw [hn]; rfl⟩

theorem node_bytes (he : entry m a) (j : Nat) (hj : j < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    (D m a).nodeAddr j + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within ((D m a).nodeAddr j + c) 8 p → RdV m a p := by
  have := Ssz.ARM64.ssz_value_level.node_rec he.1.1 j hj
  have hf : a.desc + (D m a).size ≤ 2 ^ 64 := he.1.1.2.1
  rw [show D m a = Ssz.Layout.descriptorAt m a.desc from rfl] at *
  refine ⟨by omega, fun p hp => Or.inl (Or.inl ?_)⟩
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

theorem node_rdv (he : entry m a) (c : Nat) (hc : c + 8 ≤ 72) :
    a.node + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within (a.node + c) 8 p → RdV m a p := by
  obtain ⟨hi, hn, _⟩ := node_of he
  have := node_bytes he _ hi c hc
  rw [← hn] at this; exact this

theorem ofNat_add (x c : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 c = BitVec.ofNat 64 (x + c) :=
  (BitVec.ofNat_add x c).symm

theorem sp_T0 : (T0 e).sp = S0 e.state := (enter_regs e.state 192).1

theorem x0_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
  rw [(enter_regs e.state 192).2.2.2.2.1 _ (by decide)]; exact A.argRegs 0 (Nat.le_of_ble_eq_true rfl)
theorem x1_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.node := by
  rw [(enter_regs e.state 192).2.2.2.2.1 _ (by decide)]; exact A.argRegs 1 (Nat.le_of_ble_eq_true rfl)
theorem x2_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.slot := by
  rw [(enter_regs e.state 192).2.2.2.2.1 _ (by decide)]; exact A.argRegs 2 (Nat.le_of_ble_eq_true rfl)
theorem x3_T0 (A : Adm e m a) : (T0 e).readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor := by
  rw [(enter_regs e.state 192).2.2.2.2.1 _ (by decide)]; exact A.argRegs 3 (Nat.le_of_ble_eq_true rfl)

theorem al_T0 (A : Adm e m a) : (T0 e).sp.toNat % 16 = 0 := by
  rw [sp_T0]
  have h1 := A.spAligned; have h2 := A.stackRoom; have h3 := (stack192 : 192 ≤ levelStack m a)
  unfold S0; bv_omega

/-- The cursor bytes are readable after ENTER. -/
theorem cur_rd_T0 (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k < 16) :
    (T0 e).mem.canRead (BitVec.ofNat 64 a.cursor + 0#64 + BitVec.ofNat 64 k) 1 = true := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  rw [(enter_regs e.state 192).2.2.2.2.2, BitVec.add_zero]
  apply enter_canRead
  apply (A.writePerm _ (Or.inl _)).1
  unfold Ssz.Layout.Within; bv_omega

/-- Frame bytes from `S0 + 128` are writable after ENTER. -/
theorem fr_wr_T0 (A : Adm e m a) {k : Nat} (hk : k < 32) :
    (T0 e).mem.canWrite ((T0 e).sp + 128#64 + BitVec.ofNat 64 k) 1 = true := by
  rw [(enter_regs e.state 192).2.2.2.2.2, enter_canWrite, sp_T0]
  have e1 : S0 e.state + 128#64 + BitVec.ofNat 64 k = e.state.sp + (0 - BitVec.ofNat 64 192) +
      BitVec.ofNat 64 (128 + k) := by unfold S0; bv_omega
  rw [e1]
  exact (A.stackPerm _ (frame_k A (by omega))).2

theorem fr_ws (A : Adm e m a) {p : BitVec 64} (hp : Within ((T0 e).sp + 128#64) 32 p) : WS e m a p := by
  rw [sp_T0] at hp
  refine Or.inr ⟨in_frame A ?_, ?_⟩
  · unfold Within at hp; unfold S0 at hp ⊢; bv_omega
  · unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega

/-- The cursor bytes after ENTER and outside `[S0 + 128, S0 + 160)` are the entry bytes. -/
theorem cur_T0 (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k < 16) :
    (T0 e).mem.read8 (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) = m (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  apply read8_T0' A
  apply cur_not_stack A
  unfold Ssz.Layout.Within; bv_omega

theorem cur_not_fr (A : Adm e m a) {p : BitVec 64}
    (hp : Ssz.Layout.Within a.cursor 16 p) : ¬Within ((T0 e).sp + 128#64) 32 p := fun h =>
  cur_not_stack A hp (in_frame A (by rw [sp_T0] at h; unfold Within at h; unfold S0 at h ⊢; bv_omega))

end

end Ssz.ARM64.ssz_decode_value
