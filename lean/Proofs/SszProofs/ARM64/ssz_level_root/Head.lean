import SszProofs.ARM64.ssz_level_root.Mix2

/-!
`ssz_level_root` from its entry to the branch on the depth (1292): ENTER 48 and the
prologue, under the entry facts.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem rd_mono {s : State} {W W' : BitVec 64 → Prop} {a : BitVec 64} (h : RdOk s W a) (hW : ∀ p, W' p → W p) :
    RdOk s W' a := ⟨h.1, fun p hp hw => h.2 p hp (hW p hw)⟩

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

theorem S0_eq' (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 144) := (enter_regs s 144).1

/-- A byte of the frame. -/
theorem frame_byte (he : LevelRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k < 144) :
    stack e (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) := by
  rw [← S0_eq']
  apply frame_within he A (c := k) (k := 1) (by omega)
  unfold Within; simp

theorem w96_of (he : LevelRoot.entry m a) (A : Adm e m a) :
    ∀ i, i < 16 → (s0 e.state).mem.canWrite (S0 e.state + 96#64 + BitVec.ofNat 64 i) 1 = true := by
  intro i hi
  rw [m0_eq, enter_canWrite, S0_eq', BitVec.add_assoc, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
    ← BitVec.ofNat_add]
  exact (A.stackPerm _ (frame_byte he A (by omega))).2

theorem head (he : LevelRoot.entry m a) (A : Adm e m a) :
    ∃ u, Seg e.base e.sha ret e.state u (enterTrace e.base 1216 e.state.sp 144 ++ preTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u ∧ PreOut e.base e.state u := by
  have r := room he A
  have ready : EnterReady e.base e.sha 1216 144 e.state :=
    ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, r.1,
      fun k hk => (A.stackPerm _ (frame_byte he A (by omega))).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs e.state 144
  have pc0 : (s0 e.state).pc = e.base + BitVec.ofNat 64 1244 := by
    rw [pc7, A.pc]; simp only [pc_next]
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) (s0 e.state) := Ctx.start l7 st7
  have w96 := w96_of he A
  have okD : RdOk (s0 e.state) (Wr e.state (fun _ => False) 0) (rL e.state + 40#64) := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, rL_add A]
    exact rd_mono (level_rd he A (k := 40) (by omega)) (fun p hp => by
      rcases hp with h | h | h
      · exact h.elim
      · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
      · exact Or.inr (Or.inr h))
  obtain ⟨u, sg, cu, po⟩ := pre (ret := ret) c0 pc0 (S0_aligned A.spAligned r.1) w96 okD
  exact ⟨u, (enter_seg enter_code ready).trans sg, cu, po⟩

end

end Ssz.ARM64.ssz_level_root
