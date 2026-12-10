import SszProofs.ARM64.ssz_level_root.Pre
import SszProofs.ARM64.MerkleRecBridge
import SszProofs.ARM64.Bridge

/-!
Entry facts of `ssz_level_root` under the cumulative stack bound: the argument
registers, the stack grant (at least the frame and either callee's bound), the
frame's addresses, and the bytes the loads read.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000

abbrev Bnd (m : Bytes) (a : LevelRoot.Args) : Nat := tR (rootLv m a)

/-- The admissible entry of the induction's `ssz_level_root`. -/
abbrev Adm (e : Env) (m : Bytes) (a : LevelRoot.Args) : Prop :=
  Admissible 1216 (rootArgs a) (Bnd m a) (LevelRoot.readable m a) (LevelRoot.writable m a) e m

theorem adm_of {e : Env} {m : Bytes} {a : LevelRoot.Args} (h : rootM.admissible e m a) : Adm e m a := h

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem reg0 (A : Adm e m a) : rC e.state = BitVec.ofNat 64 a.ctx := A.argRegs 0 (by simp [rootArgs])
theorem reg1 (A : Adm e m a) : rL e.state = BitVec.ofNat 64 a.level := A.argRegs 1 (by simp [rootArgs])
theorem reg2 (A : Adm e m a) : rK e.state = BitVec.ofNat 64 a.work := A.argRegs 2 (by simp [rootArgs])
theorem reg3 (A : Adm e m a) : rO e.state = BitVec.ofNat 64 a.out := A.argRegs 3 (by simp [rootArgs])

theorem fit (A : Adm e m a) : a.ctx < 2 ^ 64 ∧ a.level < 2 ^ 64 ∧ a.work < 2 ^ 64 ∧ a.out < 2 ^ 64 :=
  ⟨A.argFit _ (by simp [rootArgs]), A.argFit _ (by simp [rootArgs]), A.argFit _ (by simp [rootArgs]),
    A.argFit _ (by simp [rootArgs])⟩

/-- The grant holds the frame and the deepest callee. -/
theorem bound (he : LevelRoot.entry m a) :
    144 + tS (rootLv m a) ≤ Bnd m a ∧ 144 + 512 ≤ Bnd m a ∧
      144 + tP (rootLv m a) ≤ Bnd m a ∧ 144 + afStack .arm64 ≤ Bnd m a := by
  have h := (root_stackT he).1
  exact ⟨stackT_root_sub h, stackT_root_hash h, stackT_root_prog h, stackT_root_active h⟩

theorem room (he : LevelRoot.entry m a) (A : Adm e m a) : 144 ≤ e.state.sp.toNat ∧ Bnd m a ≤ e.state.sp.toNat := by
  have := (bound he).2.1
  have r := A.stackRoom
  exact ⟨by omega, r⟩

theorem S0_eq (s : State) : S0 s = s.sp - BitVec.ofNat 64 144 := by
  show (enterState s 144).sp = _
  rw [(enter_regs s 144).1]; bv_omega

theorem S0_toNat {s : State} (h : 144 ≤ s.sp.toNat) : (S0 s).toNat = s.sp.toNat - 144 := by
  rw [S0_eq]; exact sp_sub_toNat h

theorem S0_aligned {s : State} (al : s.sp.toNat % 16 = 0) (h : 144 ≤ s.sp.toNat) : (S0 s).toNat % 16 = 0 := by
  rw [S0_toNat h]; omega

theorem stack_iff (A : Adm e m a) (p : BitVec 64) :
    stack e p ↔ e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [A.stackBytes]

/-- A byte at `S0 + c` with `c < 144`. -/
theorem frame_toNat {s : State} (h : 144 ≤ s.sp.toNat) {c : Nat} (hc : c < 144) :
    (S0 s + BitVec.ofNat 64 c).toNat = s.sp.toNat - 144 + c := by
  rw [BitVec.toNat_add, S0_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem frame_stack (he : LevelRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h1 : (S0 e.state).toNat ≤ p.toNat) (h2 : p.toNat < e.state.sp.toNat) : stack e p := by
  rw [stack_iff A]
  have := room he A
  rw [S0_toNat this.1] at h1
  have := (bound he).2.1
  omega

/-- ENTER keeps readable bytes readable and writability. -/
theorem enter_keep (s : State) : Ssz.ARM64.ssz_verify_merkle_proof.Keep s.mem (s0 s).mem := by
  intro p
  rw [(enter_regs s 144).2.2.2.2.2]
  exact ⟨fun h => enter_canRead _ _ _ _ _ h, enter_canWrite _ _ _ _ _⟩

theorem m0_eq (s : State) :
    (s0 s).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 144)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 144).2.2.2.2.2

theorem frame_within (he : LevelRoot.entry m a) (A : Adm e m a) {c k : Nat} (hck : c + k ≤ 144) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) k p) : stack e p := by
  have r := room he A
  have hsp := e.state.sp.isLt
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 144 + c := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Within at h
  rw [BitVec.toNat_sub, ha] at h
  rw [stack_iff A]
  have := p.isLt
  have := (bound he).2.1
  constructor <;> (by_contra hc; rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega) <;> omega

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (A : Adm e m a) {p : BitVec 64} (h : LevelRoot.readable m a p ∨ LevelRoot.writable m a p) :
    ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := A.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the frame is the contract memory. -/
theorem m0_byte (he : LevelRoot.entry m a) (A : Adm e m a) {p : BitVec 64} (h : ¬stack e p) :
    (s0 e.state).mem.read8 p = m p := by
  rw [m0_eq, enter_outside, A.memory]
  intro hw
  have hw' : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by
    rw [BitVec.add_zero, S0_eq]
    have e1 : e.state.sp + (0 - BitVec.ofNat 64 144) = e.state.sp - BitVec.ofNat 64 144 := by bv_omega
    rw [← e1]; exact hw
  exact h (frame_within he A (by omega) hw')

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (he : LevelRoot.entry m a) (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → LevelRoot.readable m a p ∨ LevelRoot.writable m a p) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = BitVec.ofNat 64 (Ssz.Layout.u64At m N) := by
  have : (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = e.state.mem.read64 (BitVec.ofNat 64 N) := by
    apply read64_congr
    intro i hi
    rw [m0_byte he A (notStack A (h _ (within_offset_nat hN hi))), A.memory]
  rw [this]; exact read64_u64At m _ A.memory N

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → LevelRoot.readable m a p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (h _ (within_offset_nat hN hi)))
  · rw [within_nat_iff hN] at hp; exact hV p hp

end

end Ssz.ARM64.ssz_level_root
