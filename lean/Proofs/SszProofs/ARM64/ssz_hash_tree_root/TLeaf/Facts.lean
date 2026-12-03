import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Base
import SszProofs.ARM64.MerkleRecDefs
import SszProofs.ARM64.MerkleRecBridge
import SszProofs.ARM64.MerkleRecGood
import SszProofs.ARM64.MerkleRecLeave
import SszProofs.ARM64.Bridge

/-!
Entry facts of `ssz_level_leaf` (text 5536, ENTER 0: a 96-byte frame, the frame
record only) under the cumulative stack bound `leafStack`: the argument registers,
the stack grant, the frame's addresses, the bytes the loads read.

`Wl s Wc B`: the bytes a stretch after ENTER may change: the caller's writable bytes
`Wc` and the stack below the frame (`B` bytes granted below the entry SP).
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000

abbrev Bnd (m : Bytes) (a : LevelLeaf.Args) : Nat := leafT (leafLv m a)

/-- The admissible entry of the induction's `ssz_level_leaf`. -/
abbrev Adm (e : Env) (m : Bytes) (a : LevelLeaf.Args) : Prop :=
  Admissible 5536 (leafArgs a) (Bnd m a) (LevelLeaf.readable m a) (LevelLeaf.writable m a) e m

abbrev Wall (e : Env) (m : Bytes) (a : LevelLeaf.Args) : BitVec 64 → Prop :=
  Wl e.state (LevelLeaf.writable m a) (Bnd m a)

theorem adm_of {e : Env} {m : Bytes} {a : LevelLeaf.Args} (h : leafMT.admissible e m a) : Adm e m a := h

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem reg0 (A : Adm e m a) : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := A.argRegs 0 (by simp [leafArgs])
theorem reg1 (A : Adm e m a) : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level := A.argRegs 1 (by simp [leafArgs])
theorem reg2 (A : Adm e m a) : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.index := A.argRegs 2 (by simp [leafArgs])
theorem reg3 (A : Adm e m a) : e.state.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work := A.argRegs 3 (by simp [leafArgs])
theorem reg4 (A : Adm e m a) : e.state.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a.out := A.argRegs 4 (by simp [leafArgs])

theorem fit (A : Adm e m a) :
    a.ctx < 2 ^ 64 ∧ a.level < 2 ^ 64 ∧ a.index < 2 ^ 64 ∧ a.work < 2 ^ 64 ∧ a.out < 2 ^ 64 :=
  ⟨A.argFit _ (by simp [leafArgs]), A.argFit _ (by simp [leafArgs]), A.argFit _ (by simp [leafArgs]),
    A.argFit _ (by simp [leafArgs]), A.argFit _ (by simp [leafArgs])⟩

theorem lv_pos (he : LevelLeaf.entry m a) : 1 ≤ leafLv m a := (leafT_stack he).1

/-- The grant holds the frame and the child level call. -/
theorem bound (he : LevelLeaf.entry m a) : 96 + 128 ≤ Bnd m a ∧ 96 ≤ Bnd m a := by
  have h := lv_pos he
  have h1 := stackT_leaf_child  h
  have h2 := stackT_leaf_own  h
  exact ⟨h1, h2⟩

theorem room (he : LevelLeaf.entry m a) (A : Adm e m a) : 96 ≤ e.state.sp.toNat ∧ Bnd m a ≤ e.state.sp.toNat := by
  have := (bound he).2
  have r := A.stackRoom
  exact ⟨by omega, r⟩

theorem S0_toNat {s : State} (h : 96 ≤ s.sp.toNat) : (S0 s).toNat = s.sp.toNat - 96 := by
  rw [S0_eq]; exact sp_sub_toNat h

theorem S0_aligned {s : State} (al : s.sp.toNat % 16 = 0) (h : 96 ≤ s.sp.toNat) : (S0 s).toNat % 16 = 0 := by
  rw [S0_toNat h]; omega

theorem stack_iff (A : Adm e m a) (p : BitVec 64) :
    stack e p ↔ e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [A.stackBytes]

theorem S0_dist (he : LevelLeaf.entry m a) (A : Adm e m a) : (e.state.sp - S0 e.state).toNat ≤ Bnd m a := by
  rw [S0_eq]
  have h : (e.state.sp - (e.state.sp - BitVec.ofNat 64 96)).toNat = 96 := by
    have := (room he A).1; bv_omega
  rw [h]; exact (bound he).2

theorem frame_within (he : LevelLeaf.entry m a) (A : Adm e m a) {c k : Nat} (hck : c + k ≤ 96) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) k p) : stack e p := by
  have r := room he A
  have hsp := e.state.sp.isLt
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 96 + c := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Within at h
  rw [BitVec.toNat_sub, ha] at h
  rw [stack_iff A]
  have := p.isLt
  have := (bound he).2
  constructor <;> (by_contra hc; rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega) <;> omega

theorem frame_byte (he : LevelLeaf.entry m a) (A : Adm e m a) {k : Nat} (hk : k < 96) :
    stack e (e.state.sp + (0 - BitVec.ofNat 64 96) + BitVec.ofNat 64 k) := by
  rw [← S0_eq']
  apply frame_within he A (c := k) (k := 1) (by omega)
  unfold Within; simp

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (A : Adm e m a) {p : BitVec 64} (h : LevelLeaf.readable m a p ∨ LevelLeaf.writable m a p) :
    ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := A.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the stack is the contract memory. -/
theorem m0_byte (he : LevelLeaf.entry m a) (A : Adm e m a) {p : BitVec 64} (h : ¬stack e p) :
    (s0 e.state).mem.read8 p = m p := by
  rw [m0_eq, enter_outside, A.memory]
  intro hw
  have hw' : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by
    rw [BitVec.add_zero, S0_eq']; exact hw
  exact h (frame_within he A (by omega) hw')

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (he : LevelLeaf.entry m a) (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → LevelLeaf.readable m a p ∨ LevelLeaf.writable m a p) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = BitVec.ofNat 64 (Ssz.Layout.u64At m N) := by
  have : (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = e.state.mem.read64 (BitVec.ofNat 64 N) := by
    apply read64_congr
    intro i hi
    rw [m0_byte he A (notStack A (h _ (within_offset_nat hN hi))), A.memory]
  rw [this]; exact read64_u64At m _ A.memory N

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → LevelLeaf.readable m a p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (h _ (within_offset_nat hN hi)))
  · rw [within_nat_iff hN] at hp; exact hV p hp

/-- The frame record is not in `Wl`. -/
theorem frame_notW (he : LevelLeaf.entry m a) (A : Adm e m a) {Wc : BitVec 64 → Prop}
    (hWc : ∀ p, Wc p → ¬stack e p) (B : Nat) :
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 96)) 96 p → ¬Wl e.state Wc B p := by
  intro p hp hw
  have r := room he A
  have e1 : e.state.sp + (0 - BitVec.ofNat 64 96) = S0 e.state + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero, S0_eq']
  rw [e1] at hp
  have hs := frame_within he A (c := 0) (k := 96) (by omega) hp
  have hsN : (S0 e.state).toNat ≤ p.toNat := by
    unfold Within at hp
    rw [BitVec.add_zero] at hp
    have := S0_toNat r.1
    have := p.isLt
    rw [BitVec.toNat_sub] at hp
    by_contra h
    rw [Nat.mod_eq_of_lt (by omega)] at hp; omega
  rcases hw with hw | ⟨_, h2⟩
  · exact hWc p hw hs
  · omega

end

end Ssz.ARM64.ssz_level_leaf.T
