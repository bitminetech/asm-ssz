import SszProofs.ARM64.ssz_child_level.Callee

/-!
The callee's contract entry at the BL from `Frame.calleeFrame`, and its
`Admissible` facts for the callee environment (the state after the BL, no stack
grant): `callee_adm`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields Descriptor
  descriptorAt SlotRef slotAt)
open Ssz.Reference (walkFrom valueLevel childLevel childGap)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The callee's arguments. -/
def bArgs (m : Crypto.Baseline.Memory) (a : Args) (s : State) : Ssz.Contract.ValueLevel.Args :=
  Frame.calleeArgs a ((D m a).nodeAddr (Ref.cs m a).1) (slotOf s)

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem slot_at (he : entry m a) (adm : Adm e m a) (hg : childGap (D m a) (L m a) (idx m a) = false) : slotAt (mcOf e.state) (slotOf e.state) = (Ref.cs m a).2 := by
  obtain ⟨vp, vb, vf, -⟩ := slot_vals he adm hg
  obtain ⟨rp, rb, rf⟩ := slot_read e.state
  obtain ⟨lp, lb, lf⟩ := cs_lt he hg
  have u : ∀ c, u64At (mcOf e.state) (slotOf e.state + c) = ((memBl e.state).read64 (S0 e.state + 96#64 +
      BitVec.ofNat 64 c)).toNat := by
    intro c
    rw [u64At_read64 (mcOf e.state) (memBl e.state) (fun _ => rfl), BitVec.ofNat_add, slotOf_eq adm]
  have e8 : S0 e.state + 96#64 + BitVec.ofNat 64 8 = S0 e.state + 104#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : S0 e.state + 96#64 + BitVec.ofNat 64 16 = S0 e.state + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h0 := u 0
  rw [BitVec.add_zero, Nat.add_zero, rp, vp, toNat_ofNat_lt lp] at h0
  have h8 := u 8
  rw [e8, rb, vb, toNat_ofNat_lt lb] at h8
  have h16 := u 16
  rw [e16, rf, vf, toNat_ofNat_lt lf] at h16
  unfold slotAt Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  rw [h0, h8, h16]

/-- What `Frame.calleeFrame` gives at the BL. -/
theorem callee_frame (he : entry m a) (adm : Adm e m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    Ssz.Contract.ValueLevel.entry (mcOf e.state) (bArgs m a e.state) ∧
      valueLevel (Ssz.Contract.ValueLevel.D (mcOf e.state) (bArgs m a e.state)) (mcOf e.state)
          (Ssz.Contract.ValueLevel.nodeIndex (mcOf e.state) (bArgs m a e.state))
          (Ssz.Contract.ValueLevel.slotRef (mcOf e.state) (bArgs m a e.state)) =
        (childLevel (D m a) m (L m a) (idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable (mcOf e.state) (bArgs m a e.state) p →
        readable m a p ∨ Ssz.Layout.Within (slotOf e.state) 32 p := by
  have hsf := slot_fit adm
  refine Frame.calleeFrame m (mcOf e.state) a (slotOf e.state) (fun p => stack e p ∨ walkBytes a.level p) he hg
    ?_ ?_ ?_ ?_ hsf (slot_at he adm hg)
  · intro p hc
    rcases hc with hs | hw
    · have hn := adm.stackApart p hs
      refine ⟨fun h => hn.2.1 (Or.inl h), fun h => hn.2.1 (Or.inr (Or.inr (Or.inr h))),
        fun h => hn.2.2 (Or.inl h)⟩
    · have hl : Ssz.Layout.Within a.level 96 p := by
        simp only [Ssz.Contract.L0.walkBytes, Ssz.Layout.Within] at hw ⊢; omega
      refine ⟨fun h => shared_notWalk he h hw, fun h => he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p h hl,
        fun h => Ssz.ARM64.ssz_value_level.apart_within he.2.2.2.2.2.2.2.2.2.2.1 hl h⟩
  · intro p hc
    exact memBl_byte he adm (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
  · intro p hp
    left
    have hp' : Ssz.Layout.Within (S0 e.state).toNat 128 p := by
      unfold slotOf Ssz.Layout.Within at *; omega
    have hS := S0_toNat adm
    have r := room adm
    unfold stack Ssz.Layout.Within at *
    rw [adm.stackBytes]; omega
  · unfold slotOf; have := S0_aligned adm; omega

end

end Ssz.ARM64.ssz_child_level

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The callee's environment: the state after the BL, no stack grant. -/
def calleeE (e : Env) (u : State) : Env := ⟨callState u blOff, e.base, e.sha, 0⟩

/-- The state at the BL. -/
structure AtCall (e : Env) (u : State) : Prop where
  ctx : Ssz.ARM64.ssz_value_level.Ctx e.base e.sha (s0 e.state) F18 (W e.state) u
  pc : u.pc = e.base + BitVec.ofNat 64 924
  mem : u.mem = memBl e.state
  x0 : u.readReg64 (.gpr 0#5) = cC e.state
  x1 : u.readReg64 (.gpr 1#5) = argA e.state
  x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64
  x3 : u.readReg64 (.gpr 3#5) = cH e.state

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem cs_mem (u : State) : (callState u blOff).mem = u.mem := by
  simp only [callState, setPC_mem, mem_writeReg64]

theorem u_canRead (adm : Adm e m a) {u : State} (at_ : AtCall e u) {p : BitVec 64}
    (h : e.state.mem.canRead p 1 = true) : u.mem.canRead p 1 = true := by
  apply (at_.ctx.keep p).1
  have := enter_canRead e.state.mem (e.state.sp + (0 - BitVec.ofNat 64 128)) (fun n => e.state.readReg64 (x n)) p 1 h
  rw [← m0_eq] at this; exact this

theorem u_canWrite (adm : Adm e m a) {u : State} (at_ : AtCall e u) (p : BitVec 64) :
    u.mem.canWrite p 1 = e.state.mem.canWrite p 1 := by
  rw [(at_.ctx.keep p).2]
  have := enter_canWrite e.state.mem (e.state.sp + (0 - BitVec.ofNat 64 128)) (fun n => e.state.readReg64 (x n)) p 1
  rw [← m0_eq] at this; exact this

theorem callee_adm (he : entry m a) (adm : Adm e m a) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false) {u : State} (at_ : AtCall e u) :
    Ssz.ARM64.ssz_value_level.Adm (calleeE e u) (mcOf e.state) (bArgs m a e.state) := by
  obtain ⟨-, -, hread⟩ := callee_frame he adm hg
  obtain ⟨-, -, -, vA⟩ := slot_vals he adm hg
  have hsf := slot_fit adm
  have slotStack : ∀ p, Ssz.Layout.Within (slotOf e.state) 32 p → stack e p := by
    intro p hp
    have hS := S0_toNat adm
    have r := room adm
    unfold stack Ssz.Layout.Within slotOf at *
    rw [adm.stackBytes]; omega
  refine
    { linked := by rw [calleeE, cs_mem]; exact at_.ctx.linked
      placed := adm.placed
      running := by simp only [calleeE, callState, setPC_status, status_writeReg64]; exact at_.ctx.running
      pc := by simp only [calleeE, callState, setPC_pc]; rw [at_.pc, BitVec.add_assoc]; rfl
      memory := fun p => by simp only [calleeE]; rw [cs_mem, at_.mem]; rfl
      argRegs := ?_, argFit := ?_
      spAligned := by
        simp only [calleeE, callState, setPC_sp]; rw [sp_writeReg64_gpr, at_.ctx.sp]; exact S0_aligned adm
      stackBytes := rfl, stackRoom := Nat.zero_le _
      stackApart := fun p hp => by unfold stack at hp; simp only [calleeE] at hp; omega
      dataApart := ?_
      stackPerm := fun p hp => by unfold stack at hp; simp only [calleeE] at hp; omega
      readPerm := ?_, writePerm := ?_ }
  · intro i hi
    simp only [Ssz.ARM64.ssz_value_level.argList, List.length_cons, List.length_nil] at hi
    simp only [calleeE]
    interval_cases i
    · rw [x, callState_reg _ _ _ (by decide), at_.x0, cC_eq adm]; rfl
    · rw [x, callState_reg _ _ _ (by decide), at_.x1, vA]; rfl
    · rw [x, callState_reg _ _ _ (by decide), at_.x2, ← slotOf_eq adm]; rfl
    · rw [x, callState_reg _ _ _ (by decide), at_.x3, cH_eq adm]; rfl
  · intro v hv
    simp only [Ssz.ARM64.ssz_value_level.argList, bArgs, Frame.calleeArgs, List.mem_cons, List.mem_nil_iff,
      or_false] at hv
    have hc : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
    have := Ref.nodeAddr_lt he hg
    have := child_fit he
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · intro p hp
    exact adm.dataApart p (Or.inl hp)
  · intro p hp
    simp only [calleeE]; rw [cs_mem]
    rcases hread p hp with h | h
    · exact u_canRead adm at_ (adm.readPerm p h)
    · exact u_canRead adm at_ (adm.stackPerm p (slotStack p h)).1
  · intro p hp
    simp only [calleeE]; rw [cs_mem]
    have hw : writable m a p := Or.inl hp
    exact ⟨u_canRead adm at_ (adm.writePerm p hw).1, by rw [u_canWrite adm at_]; exact (adm.writePerm p hw).2⟩

end

end Ssz.ARM64.ssz_child_level
