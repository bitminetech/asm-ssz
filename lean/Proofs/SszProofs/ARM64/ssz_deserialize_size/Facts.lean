import SszProofs.ARM64.ssz_deserialize_size.HAdm
import SszProofs.ARM64.MerkleRecGood
import SszProofs.ARM64.MerkleRecLeave
import SszProofs.ARM64.Bridge
import SszReference.Contract.ssz_deserialize_size

/-!
`ssz_deserialize_size` on ARM64: its machine and entry facts.

The machine is the shared ARM64 machine at text offset 7248.
Frame: ENTER 64, 160 bytes; the slot at SP + 96 (32 bytes), the cursor at SP + 128
(16 bytes). Stack grant: `deserializeStack .arm64` = 4384.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize

set_option maxRecDepth 100000

/-- The argument registers X0 to X3. -/
def argList (a : Args) : List Nat := [a.type, a.serialized, a.scratch, a.size]

/-- The machine of `ssz_deserialize_size`: the shared ARM64 machine at text offset 7248. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 7248 argList

/-- The shared admissible entry with the contract's stack bound 4384. -/
abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible 7248 (argList a) 4384 (readable m a) (writable m a) e m

abbrev s0 (s : State) : State := enterState s 160
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The entry registers. -/
abbrev rT (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rB (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rS (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rZ (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 160).2.2.2.2.1 j h

theorem S0_eq (s : State) : S0 s = s.sp - BitVec.ofNat 64 160 := by
  show (enterState s 160).sp = _
  rw [(enter_regs s 160).1]; bv_omega

theorem S0_eq' (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 160) := (enter_regs s 160).1

theorem S0_toNat {s : State} (h : 160 ≤ s.sp.toNat) : (S0 s).toNat = s.sp.toNat - 160 := by
  rw [S0_eq]; exact sp_sub_toNat h

theorem S0_aligned {s : State} (al : s.sp.toNat % 16 = 0) (h : 160 ≤ s.sp.toNat) : (S0 s).toNat % 16 = 0 := by
  rw [S0_toNat h]; omega

/-- ENTER keeps readable bytes readable and writability. -/
theorem enter_keep (s : State) : Ssz.ARM64.ssz_verify_merkle_proof.Keep s.mem (s0 s).mem := by
  intro p
  rw [(enter_regs s 160).2.2.2.2.2]
  exact ⟨fun h => enter_canRead _ _ _ _ _ h, enter_canWrite _ _ _ _ _⟩

theorem m0_eq (s : State) :
    (s0 s).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 160)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 160).2.2.2.2.2

section
variable {e : Env} {m : Bytes} {a : Args}

theorem adm_of (h : machine.admissible e m a) : Adm e m a := h

theorem reg0 (A : Adm e m a) : rT e.state = BitVec.ofNat 64 a.type := A.argRegs 0 (by simp [argList])
theorem reg1 (A : Adm e m a) : rB e.state = BitVec.ofNat 64 a.serialized := A.argRegs 1 (by simp [argList])
theorem reg2 (A : Adm e m a) : rS e.state = BitVec.ofNat 64 a.scratch := A.argRegs 2 (by simp [argList])
theorem reg3 (A : Adm e m a) : rZ e.state = BitVec.ofNat 64 a.size := A.argRegs 3 (by simp [argList])

theorem fit (A : Adm e m a) : a.type < 2 ^ 64 ∧ a.serialized < 2 ^ 64 ∧ a.scratch < 2 ^ 64 ∧ a.size < 2 ^ 64 :=
  ⟨A.argFit _ (by simp [argList]), A.argFit _ (by simp [argList]), A.argFit _ (by simp [argList]),
    A.argFit _ (by simp [argList])⟩

theorem room (A : Adm e m a) : 160 ≤ e.state.sp.toNat ∧ 4384 ≤ e.state.sp.toNat :=
  ⟨by have := A.stackRoom; omega, A.stackRoom⟩

theorem stack_iff (A : Adm e m a) (p : BitVec 64) :
    stack e p ↔ e.state.sp.toNat - 4384 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [A.stackBytes]

theorem frame_within (A : Adm e m a) {c k : Nat} (hck : c + k ≤ 160) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) k p) : stack e p := by
  have r := room A
  have hsp := e.state.sp.isLt
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 160 + c := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Within at h
  rw [BitVec.toNat_sub, ha] at h
  rw [stack_iff A]
  have := p.isLt
  constructor <;> (by_contra hc; rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega) <;> omega

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (A : Adm e m a) {p : BitVec 64} (h : readable m a p ∨ writable m a p) : ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := A.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the frame is the contract memory. -/
theorem m0_byte (A : Adm e m a) {p : BitVec 64} (h : ¬stack e p) : (s0 e.state).mem.read8 p = m p := by
  rw [m0_eq, enter_outside, A.memory]
  intro hw
  have hw' : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by
    rw [BitVec.add_zero, S0_eq]
    have e1 : e.state.sp + (0 - BitVec.ofNat 64 160) = e.state.sp - BitVec.ofNat 64 160 := by bv_omega
    rw [← e1]; exact hw
  exact h (frame_within A (by omega) hw')

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → readable m a p ∨ writable m a p) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = BitVec.ofNat 64 (Ssz.Layout.u64At m N) := by
  have : (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = e.state.mem.read64 (BitVec.ofNat 64 N) := by
    apply read64_congr
    intro i hi
    rw [m0_byte A (notStack A (h _ (within_offset_nat hN hi))), A.memory]
  rw [this]; exact read64_u64At m _ A.memory N

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → readable m a p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (h _ (within_offset_nat hN hi)))
  · rw [within_nat_iff hN] at hp; exact hV p hp

/-- The stack distance of every own instruction after ENTER. -/
theorem S0_dist (A : Adm e m a) : (e.state.sp - S0 e.state).toNat ≤ 4384 := by
  rw [S0_eq]
  have r := room A
  have : (e.state.sp - (e.state.sp - BitVec.ofNat 64 160)).toNat = 160 := by bv_omega
  omega

end

end Ssz.ARM64.ssz_deserialize_size
