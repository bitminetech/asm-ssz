import SszProofs.ARM64.ssz_serialize_size.Code
import SszProofs.ARM64.ssz_serialize_size.ZStepX
import SszProofs.ARM64.MerkleRecGood
import SszProofs.ARM64.MerkleRecLeave
import SszProofs.ARM64.Bridge

/-!
`ssz_serialize_size` (text 4608) and `ssz_serialize` (text 4880) on ARM64: the facts of the
entry that both share. Both start with the same 51 words up to the first BL to
`ssz_encode_value` (ENTER 48, the head, SETUP_CTX, the slot, the cursor, the
arguments); `o0` is the entry offset (4608 or 4880).

`Adm o0 t v sc x3 R W e m`: the shared ARM64 admissible entry at `o0` with the argument
registers `t, v, sc, x3` (type, value, scratch, and `size` or `serialized`), the stack
grant 1872 of both contracts, and the caller's readable `R` and writable `W` bytes.

Frame: ENTER 48, 144 bytes; the slot at SP + 96 (32 bytes), the cursor at SP + 128
(16 bytes).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge

set_option maxRecDepth 100000

/-- The shared admissible entry with the stack grant 1872. -/
abbrev Adm (o0 t v sc x3 : Nat) (R W : Address → Prop) (e : Env) (m : Bytes) : Prop :=
  Admissible o0 [t, v, sc, x3] 1872 R W e m

abbrev s0 (s : State) : State := enterState s 144
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The entry registers. -/
abbrev rT (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rV (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rS (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rX (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 144).2.2.2.2.1 j h

theorem S0_eq (s : State) : S0 s = s.sp - BitVec.ofNat 64 144 := by
  show (enterState s 144).sp = _
  rw [(enter_regs s 144).1]; bv_omega

theorem S0_eq' (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 144) := (enter_regs s 144).1

theorem S0_toNat {s : State} (h : 144 ≤ s.sp.toNat) : (S0 s).toNat = s.sp.toNat - 144 := by
  rw [S0_eq]; exact sp_sub_toNat h

theorem S0_aligned {s : State} (al : s.sp.toNat % 16 = 0) (h : 144 ≤ s.sp.toNat) : (S0 s).toNat % 16 = 0 := by
  rw [S0_toNat h]; omega

theorem enter_keep (s : State) : Ssz.ARM64.ssz_verify_merkle_proof.Keep s.mem (s0 s).mem := by
  intro p
  rw [(enter_regs s 144).2.2.2.2.2]
  exact ⟨fun h => enter_canRead _ _ _ _ _ h, enter_canWrite _ _ _ _ _⟩

theorem m0_eq (s : State) :
    (s0 s).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 144)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 144).2.2.2.2.2

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem reg0 (A : Adm o0 t v sc x3 R W e m) : rT e.state = BitVec.ofNat 64 t := A.argRegs 0 (by simp)
theorem reg1 (A : Adm o0 t v sc x3 R W e m) : rV e.state = BitVec.ofNat 64 v := A.argRegs 1 (by simp)
theorem reg2 (A : Adm o0 t v sc x3 R W e m) : rS e.state = BitVec.ofNat 64 sc := A.argRegs 2 (by simp)
theorem reg3 (A : Adm o0 t v sc x3 R W e m) : rX e.state = BitVec.ofNat 64 x3 := A.argRegs 3 (by simp)

theorem fit (A : Adm o0 t v sc x3 R W e m) : t < 2 ^ 64 ∧ v < 2 ^ 64 ∧ sc < 2 ^ 64 ∧ x3 < 2 ^ 64 :=
  ⟨A.argFit _ (by simp), A.argFit _ (by simp), A.argFit _ (by simp), A.argFit _ (by simp)⟩

theorem room (A : Adm o0 t v sc x3 R W e m) : 144 ≤ e.state.sp.toNat ∧ 1872 ≤ e.state.sp.toNat :=
  ⟨by have := A.stackRoom; omega, A.stackRoom⟩

theorem stack_iff (A : Adm o0 t v sc x3 R W e m) (p : BitVec 64) :
    stack e p ↔ e.state.sp.toNat - 1872 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [A.stackBytes]

theorem frame_within (A : Adm o0 t v sc x3 R W e m) {c k : Nat} (hck : c + k ≤ 144) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) k p) : stack e p := by
  have r := room A
  have hsp := e.state.sp.isLt
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 144 + c := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Within at h
  rw [BitVec.toNat_sub, ha] at h
  rw [stack_iff A]
  have := p.isLt
  constructor <;> (by_contra hc; rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega) <;> omega

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (A : Adm o0 t v sc x3 R W e m) {p : BitVec 64} (h : R p ∨ W p) : ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := A.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the frame is the contract memory. -/
theorem m0_byte (A : Adm o0 t v sc x3 R W e m) {p : BitVec 64} (h : ¬stack e p) :
    (s0 e.state).mem.read8 p = m p := by
  rw [m0_eq, enter_outside, A.memory]
  intro hw
  have hw' : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by
    rw [BitVec.add_zero, S0_eq]
    have e1 : e.state.sp + (0 - BitVec.ofNat 64 144) = e.state.sp - BitVec.ofNat 64 144 := by bv_omega
    rw [← e1]; exact hw
  exact h (frame_within A (by omega) hw')

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (A : Adm o0 t v sc x3 R W e m) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → R p ∨ W p) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = BitVec.ofNat 64 (Ssz.Layout.u64At m N) := by
  have : (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = e.state.mem.read64 (BitVec.ofNat 64 N) := by
    apply read64_congr
    intro i hi
    rw [m0_byte A (notStack A (h _ (within_offset_nat hN hi))), A.memory]
  rw [this]; exact read64_u64At m _ A.memory N

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (A : Adm o0 t v sc x3 R W e m) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → R p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (h _ (within_offset_nat hN hi)))
  · rw [within_nat_iff hN] at hp; exact hV p hp

/-- The stack distance of every own instruction after ENTER. -/
theorem S0_dist (A : Adm o0 t v sc x3 R W e m) : (e.state.sp - S0 e.state).toNat ≤ 1872 := by
  rw [S0_eq]
  have r := room A
  have : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
  omega

end

end Ssz.ARM64.ssz_serialize_size
