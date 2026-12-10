import SszProofs.ARM64.ssz_progressive_root.Code
import SszProofs.ARM64.MerkleRecStep5
import SszProofs.ARM64.MerkleRecCall
import SszProofs.ARM64.MerkleRecDefs
import SszProofs.ARM64.MerkleRecBridge
import SszProofs.ARM64.MerkleRecGood
import SszProofs.ARM64.MerkleRecLeave
import SszProofs.ARM64.Bridge

/-!
The frame of `ssz_progressive_root` (ENTER 48: a 144-byte frame, the frame record and
the locals at SP + 96 to SP + 144) and its entry facts under the cumulative stack
bound `progStack`.

`Ws s Wc B`: the bytes a stretch after ENTER may change: the caller's writable bytes
`Wc`, the stack below the frame (`B` bytes granted below the entry SP) and the locals.

`Ctx.trans`: a stretch's `Ctx` from a later start state composes with the `Ctx` that
reaches that state.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000

abbrev s0 (s : State) : State := enterState s 144
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The bytes a stretch may change, besides the frame record. -/
def Ws (s : State) (Wc : BitVec 64 → Prop) (B : Nat) (p : BitVec 64) : Prop :=
  Wc p ∨ (s.sp.toNat - B ≤ p.toNat ∧ p.toNat < (S0 s).toNat) ∨ Within (S0 s + 96#64) 48 p

abbrev Bnd (m : Bytes) (a : ProgressiveRoot.Args) : Nat := tP (progLv m a)

/-- The admissible entry of the induction's `ssz_progressive_root`. -/
abbrev Adm (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) : Prop :=
  Admissible 1920 (progArgs a) (Bnd m a) (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) e m

abbrev Wall (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) : BitVec 64 → Prop :=
  Ws e.state (ProgressiveRoot.writable m a) (Bnd m a)

theorem adm_of {e : Env} {m : Bytes} {a : ProgressiveRoot.Args} (h : progM.admissible e m a) : Adm e m a := h

theorem Ctx.trans {base sha : BitVec 64} {s s1 t : State} {F F' : Nat → Bool} {W : BitVec 64 → Prop}
    (c1 : Ctx base sha s F W s1) (c2 : Ctx base sha s1 F' W t) (hF : ∀ n, F n = true → F' n = true) :
    Ctx base sha s F W t :=
  ⟨c2.linked, c2.running, c2.sp.trans c1.sp, fun j hj => (c2.regs j (hF _ hj)).trans (c1.regs j hj),
    c1.keep.trans c2.keep, fun p hp => (c2.same p hp).trans (c1.same p hp)⟩

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 144).2.2.2.2.1 j h

theorem S0_eq' (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 144) := (enter_regs s 144).1

theorem S0_eq (s : State) : S0 s = s.sp - BitVec.ofNat 64 144 := by
  rw [S0_eq']; bv_omega

theorem m0_eq (s : State) :
    (s0 s).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 144)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 144).2.2.2.2.2

theorem enter_keep (s : State) : Ssz.ARM64.ssz_verify_merkle_proof.Keep s.mem (s0 s).mem := by
  intro p
  rw [m0_eq]
  exact ⟨fun h => enter_canRead _ _ _ _ _ h, enter_canWrite _ _ _ _ _⟩

theorem S0_toNat {s : State} (h : 144 ≤ s.sp.toNat) : (S0 s).toNat = s.sp.toNat - 144 := by
  rw [S0_eq]; exact sp_sub_toNat h

theorem S0_aligned {s : State} (al : s.sp.toNat % 16 = 0) (h : 144 ≤ s.sp.toNat) : (S0 s).toNat % 16 = 0 := by
  rw [S0_toNat h]; omega

/-- A byte at `S0 + c` with `c < 144`. -/
theorem frame_toNat {s : State} (h : 144 ≤ s.sp.toNat) {c : Nat} (hc : c < 144) :
    (S0 s + BitVec.ofNat 64 c).toNat = s.sp.toNat - 144 + c := by
  rw [BitVec.toNat_add, S0_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem reg0 (A : Adm e m a) : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := A.argRegs 0 (by simp [progArgs])
theorem reg1 (A : Adm e m a) : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level := A.argRegs 1 (by simp [progArgs])
theorem reg2 (A : Adm e m a) : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.range := A.argRegs 2 (by simp [progArgs])
theorem reg3 (A : Adm e m a) : e.state.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work := A.argRegs 3 (by simp [progArgs])
theorem reg4 (A : Adm e m a) : e.state.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a.out := A.argRegs 4 (by simp [progArgs])

theorem fit (A : Adm e m a) :
    a.ctx < 2 ^ 64 ∧ a.level < 2 ^ 64 ∧ a.range < 2 ^ 64 ∧ a.work < 2 ^ 64 ∧ a.out < 2 ^ 64 :=
  ⟨A.argFit _ (by simp [progArgs]), A.argFit _ (by simp [progArgs]), A.argFit _ (by simp [progArgs]),
    A.argFit _ (by simp [progArgs]), A.argFit _ (by simp [progArgs])⟩

theorem lv_pos (he : ProgressiveRoot.entry m a) : 1 ≤ progLv m a := (prog_stackT he).1

/-- The grant holds the frame and the deeper of the two callees. -/
theorem bound (he : ProgressiveRoot.entry m a) :
    144 + tS (progLv m a) ≤ Bnd m a ∧ 144 + 512 ≤ Bnd m a := by
  have h := lv_pos he
  exact ⟨stackT_prog_sub h, stackT_prog_hash h⟩

theorem room (he : ProgressiveRoot.entry m a) (A : Adm e m a) : 144 ≤ e.state.sp.toNat ∧ Bnd m a ≤ e.state.sp.toNat := by
  have := (bound he).2
  have r := A.stackRoom
  exact ⟨by omega, r⟩

theorem stack_iff (A : Adm e m a) (p : BitVec 64) :
    stack e p ↔ e.state.sp.toNat - Bnd m a ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [A.stackBytes]

theorem S0_dist (he : ProgressiveRoot.entry m a) (A : Adm e m a) : (e.state.sp - S0 e.state).toNat ≤ Bnd m a := by
  rw [S0_eq]
  have h : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by
    have := (room he A).1; bv_omega
  rw [h]; have := (bound he).2; omega

theorem frame_within (he : ProgressiveRoot.entry m a) (A : Adm e m a) {c k : Nat} (hck : c + k ≤ 144) {p : BitVec 64}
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
  have := (bound he).2
  constructor <;> (by_contra hc; rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega) <;> omega

theorem frame_byte (he : ProgressiveRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k < 144) :
    stack e (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) := by
  rw [← S0_eq']
  apply frame_within he A (c := k) (k := 1) (by omega)
  unfold Within; simp

/-- Bytes of the contract are not stack bytes. -/
theorem notStack (A : Adm e m a) {p : BitVec 64} (h : ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p) :
    ¬stack e p := by
  intro hs
  obtain ⟨_, hr, hw⟩ := A.stackApart p hs
  rcases h with h | h
  · exact hr h
  · exact hw h

/-- The memory after ENTER outside the stack is the contract memory. -/
theorem m0_byte (he : ProgressiveRoot.entry m a) (A : Adm e m a) {p : BitVec 64} (h : ¬stack e p) :
    (s0 e.state).mem.read8 p = m p := by
  rw [m0_eq, enter_outside, A.memory]
  intro hw
  have hw' : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by
    rw [BitVec.add_zero, S0_eq']; exact hw
  exact h (frame_within he A (by omega) hw')

/-- A load of 8 contract bytes after ENTER. -/
theorem rd0 (he : ProgressiveRoot.entry m a) (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p) :
    (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = BitVec.ofNat 64 (Ssz.Layout.u64At m N) := by
  have : (s0 e.state).mem.read64 (BitVec.ofNat 64 N) = e.state.mem.read64 (BitVec.ofNat 64 N) := by
    apply read64_congr
    intro i hi
    rw [m0_byte he A (notStack A (h _ (within_offset_nat hN hi))), A.memory]
  rw [this]; exact read64_u64At m _ A.memory N

/-- `RdOk` after ENTER of 8 readable contract bytes outside a set `V`. -/
theorem rdok0 (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → ProgressiveRoot.readable m a p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.readPerm _ (h _ (within_offset_nat hN hi)))
  · rw [within_nat_iff hN] at hp; exact hV p hp

/-- The frame record is not in `Ws`. -/
theorem frame_notW (he : ProgressiveRoot.entry m a) (A : Adm e m a) {Wc : BitVec 64 → Prop}
    (hWc : ∀ p, Wc p → ¬stack e p) (B : Nat) :
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬Ws e.state Wc B p := by
  intro p hp hw
  have r := room he A
  have e1 : e.state.sp + (0 - BitVec.ofNat 64 144) = S0 e.state + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero, S0_eq']
  rw [e1] at hp
  have hs := frame_within he A (c := 0) (k := 96) (by omega) hp
  have hsN : (S0 e.state).toNat ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat + 96 := by
    unfold Within at hp
    rw [BitVec.add_zero] at hp
    have := S0_toNat r.1
    have := p.isLt
    rw [BitVec.toNat_sub] at hp
    by_cases h : (S0 e.state).toNat ≤ p.toNat
    · rw [show 2 ^ 64 - (S0 e.state).toNat + p.toNat = (p.toNat - (S0 e.state).toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hp
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hp; omega
  rcases hw with hw | ⟨_, h2⟩ | hw
  · exact hWc p hw hs
  · omega
  · unfold Within at hw
    have hS := S0_toNat r.1
    have h96 : (S0 e.state + 96#64).toNat = (S0 e.state).toNat + 96 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, h96] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    omega

/-- A local (SP + 96 to SP + 144) is a frame byte. -/
theorem local_stack (he : ProgressiveRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h : Within (S0 e.state + 96#64) 48 p) : stack e p :=
  frame_within he A (c := 96) (k := 48) (by omega) h

theorem local_within {S p : BitVec 64} {c : Nat} (hc : 96 ≤ c) (hc' : c + 8 ≤ 144)
    (h : Within (S + BitVec.ofNat 64 c) 8 p) : Within (S + 96#64) 48 p := by
  unfold Within at *
  have e : p - (S + 96#64) = (p - (S + BitVec.ofNat 64 c)) + BitVec.ofNat 64 (c - 96) := by
    have : BitVec.ofNat 64 c = 96#64 + BitVec.ofNat 64 (c - 96) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c - 96 < 2 ^ 64)]
  omega

/-- A contract byte is not in the stack parts of `Ws`. -/
theorem ws_contract (he : ProgressiveRoot.entry m a) (A : Adm e m a) {p : BitVec 64}
    (h : ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p) (hw : Wall e m a p) :
    ProgressiveRoot.writable m a p := by
  have ns := notStack A h
  rcases hw with hw | ⟨h1, h2⟩ | hw
  · exact hw
  · exact absurd (by rw [stack_iff A]; have := S0_toNat (room he A).1; omega) ns
  · exact absurd (local_stack he A hw) ns

end

end Ssz.ARM64.ssz_progressive_root
