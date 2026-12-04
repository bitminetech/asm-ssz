import SszProofs.ARM64.ssz_encode_value.Foot
import SszProofs.ARM64.Bridge

/-!
The bytes the call reads, at the state after ENTER (`T0 e`), with write set
`Wset e (writable m a)`:

- `RdV m a`: readable bytes other than the cursor (shared bytes, the slot, the value).
  They are not in the write set (`rdv_not_w`), so loads of them are `RdOk` and keep
  their entry values (`rdok`, `rd_val0`).
- The cursor: readable and writable, in the write set; `curS` its facts for `COPY_OUT`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state after ENTER. -/
abbrev T0 (e : Env) : State := enterState e.state 144

/-- The write set of the call. -/
abbrev WS (e : Env) (m : Bytes) (a : Args) : BitVec 64 → Prop := Wset e (writable m a)

/-- Readable bytes other than the cursor. -/
def RdV (m : Bytes) (a : Args) (p : Address) : Prop :=
  sharedReads m a.ctx a.desc p ∨ Ssz.Layout.Within a.slot 32 p ∨
    slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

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

/-- `RdV` bytes are apart from `[w, w + n)` when the entry puts that range apart from the inputs. -/
theorem rdv_apart {w n : Nat} (sh : ApartFromShared m a.ctx a.desc w n) (sl : Ssz.Layout.Apart w n a.slot 32)
    (va : ApartFromValue (D m a) m (nodeIndex m a) (slotRef m a) w n) {p : Address} (h : RdV m a p) :
    ¬Ssz.Layout.Within w n p := by
  obtain ⟨s1, s2, s3, s4⟩ := sh
  rcases h with (h | h | h | h) | h | h
  · exact apart_nw s1 h
  · exact apart_nw s2 h
  · exact apart_nw s3 h
  · exact apart_nw s4 h
  · exact apart_nw sl h
  · exact va p h

theorem rdv_cursor (he : EntryK m a) {p : Address} (h : RdV m a p) : ¬Ssz.Layout.Within a.cursor 16 p := by
  obtain ⟨_, _, _, _, _, _, _, cS, cSl, cV, _⟩ := he.1
  exact rdv_apart cS cSl cV h

theorem rdv_not_writable (he : EntryK m a) {p : Address} (h : RdV m a p) : ¬writable m a p := by
  have hc := rdv_cursor he h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := he.1
  rintro (hp | ⟨hwr, hp⟩)
  · exact hc (by unfold Ssz.Layout.Within at hp ⊢; omega)
  · obtain ⟨w1, w2, _, w4⟩ := hw hwr
    exact rdv_apart w1 w2 w4 h hp

theorem rdv_not_stack (A : Adm e m a) {p : Address} (h : RdV m a p) : ¬Contract.stack e p :=
  fun hs => (A.stackApart p hs).2.1 (rdv_readable h)

theorem rdv_not_w (he : EntryK m a) (A : Adm e m a) {p : Address} (h : RdV m a p) : ¬WS e m a p := by
  rintro (hw | ⟨hs, _⟩)
  · exact rdv_not_writable he h hw
  · exact rdv_not_stack A h hs

/-- A byte outside the stack keeps its entry value after ENTER. -/
theorem read8_T0' (he : EntryK m a) (A : Adm e m a) {p : Address} (hs : ¬Contract.stack e p) :
    (T0 e).mem.read8 p = m p := by
  have h1 := stack144 he
  rw [(enter_regs e.state 144).2.2.2.2.2, enter_outside _ _ _ _ ?_, A.memory]
  intro hp
  apply hs
  unfold Contract.stack; rw [A.stackBytes]
  unfold Within at hp
  have := A.stackRoom
  constructor <;> bv_omega

/-- A u64 outside the stack keeps its entry value after ENTER. -/
theorem rd64_T0 (he : EntryK m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (hs : ∀ q, Ssz.Layout.Within x 8 q → ¬Contract.stack e q) :
    (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  rw [u64At_read64 m e.state.mem A.memory x, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply read64_congr
  intro k hk
  have hq := within_offset_nat hx hk
  rw [read8_T0' he A (hs _ hq), A.memory]

/-- A load of `RdV` bytes. -/
theorem rdok (he : EntryK m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) : RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 x) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [(enter_regs e.state 144).2.2.2.2.2]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (rdv_readable (h _ (within_offset_nat hx hi))))
  · rw [within_nat_iff hx] at hp
    exact rdv_not_w he A (h p hp)

theorem rd_val0 (he : EntryK m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) :
    (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) :=
  rd64_T0 he A hx fun q hq => rdv_not_stack A (h q hq)

theorem rd_fp {x : Nat} (hx : x + 8 ≤ 2 ^ 64) (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) :
    ∀ p, Within (BitVec.ofNat 64 x) 8 p → readable m a p ∨ writable m a p := fun p hp => by
  rw [within_nat_iff hx] at hp; exact Or.inl (rdv_readable (h p hp))

/-- A load of `RdV` bytes: `RdOk`, its value, its footprint. -/
theorem rd3 (he : EntryK m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → RdV m a q) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 x) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) ∧
      ∀ p, Within (BitVec.ofNat 64 x) 8 p → readable m a p ∨ writable m a p :=
  ⟨rdok he A hx h, rd_val0 he A hx h, rd_fp hx h⟩

end

end Ssz.ARM64.ssz_encode_value
