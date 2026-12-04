import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.SetupA

/-!
`ssz_subtree_root` when `lo < count`, from 6040 to the leaf loop (6088): the frontier
X27 := work + 8, `h` X28, the leaf work stored at SP + 112, its size word written when
the level is not packed, X26 := 0.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem holds_of_read {M : Arm64.Memory} {A v : Nat} (h : M.read64 (BitVec.ofNat 64 A) = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 64) : HoldsU64 (fun p => M.read8 p) A v := by
  refine ⟨hv, ?_⟩
  rw [read64_u64At (fun p => M.read8 p) M (fun _ => rfl) A] at h
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _), toNat_ofNat_lt hv] at this

theorem add_imm {x : Nat} {k : Nat} (imm : BitVec 12) (h : imm.zeroExtend 64 = BitVec.ofNat 64 k) :
    BitVec.ofNat 64 x + imm.zeroExtend 64 = BitVec.ofNat 64 (x + k) := by
  rw [h, ← BitVec.ofNat_add]

/-- The state at the leaf loop with `k = 0`. -/
structure SOut (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (t : State) : Prop where
  pc : t.pc = e.base + BitVec.ofNat 64 6088
  x19 : t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.level
  x21 : t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (lo m a)
  x22 : t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a)
  x23 : t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.work
  x24 : t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out
  x25 : t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (mm m a)
  x26 : t.readReg64 (.gpr 26#5) = 0#64
  x27 : t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8)
  x28 : t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (hN m a)
  l112 : t.mem.read64 (S0 e.state + 112#64) = BitVec.ofNat 64 (lw m a)
  lwz : (SubtreeRoot.L m a).mode ≠ modePacked → HoldsU64 (fun p => t.mem.read8 p) (lw m a) (lws m a)
  out : ∀ p, ¬Within (S0 e.state + 96#64) 32 p →
    ((SubtreeRoot.L m a).mode ≠ modePacked → ¬Ssz.Layout.Within (lw m a) 8 p) →
    t.mem.read8 p = (s0 e.state).mem.read8 p

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem lws_ge (he : SubtreeRoot.entry m a) (hz : lo m a < cnt m a) (hm : (SubtreeRoot.L m a).mode ≠ modePacked) :
    8 + levelSize ≤ lws m a := by
  have h1 := Ssz.Proofs.Reference.ChildShape.child_work m a.desc a.node a.slot _ (lo m a) he.1.1 he.2.1 hm hz
  have h2 := (nums he).2.2.2.2.2.2
  have : 8 + levelSize ≤ leafWorkNeed (SubtreeRoot.D m a) a.node := by unfold SubtreeRoot.D; omega
  omega

theorem lw_writable (he : SubtreeRoot.entry m a) (hz : lo m a < cnt m a) (hm : (SubtreeRoot.L m a).mode ≠ modePacked) :
    ∀ p, Ssz.Layout.Within (lw m a) 8 p → SubtreeRoot.writable m a p := by
  intro p hp
  have h := lws_ge he hz hm
  obtain ⟨_, _, hh, hl, hs, _, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  refine Or.inr (Or.inl ?_)
  unfold Ssz.Layout.Within at hp ⊢; unfold levelSize at h; omega

theorem frame_wr (he : SubtreeRoot.entry m a) (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {c : Nat}
    (hc : c + 8 ≤ 128) : M.canWrite (S0 e.state + BitVec.ofNat 64 c) 8 = true := by
  apply caller_write_of_bytes
  intro i hi
  rw [add_lit]
  exact perm_st_wr A k (frame_within he A (c := c + i) (k := 1) (by omega) (by unfold Within; simp))

theorem frame_rd (he : SubtreeRoot.entry m a) (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {c : Nat}
    (hc : c + 8 ≤ 128) : M.canRead (S0 e.state + BitVec.ofNat 64 c) 8 = true := by
  apply caller_read_of_bytes
  intro i hi
  rw [add_lit]
  exact perm_st_rd A k (frame_within he A (c := c + i) (k := 1) (by omega) (by unfold Within; simp))

/-- The state at the `cbz` on `level.mode` (6064). -/
structure BOut (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (u f : State) : Prop where
  pc : f.pc = e.base + BitVec.ofNat 64 6064
  mem : f.mem = u.mem.write64 (S0 e.state + 112#64) (BitVec.ofNat 64 (lw m a))
  sp : f.sp = S0 e.state
  x10 : f.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (lw m a)
  x13 : f.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (SubtreeRoot.L m a).mode
  x25 : f.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (mm m a)
  x27 : f.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8)
  x28 : f.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (hN m a)
  regs : ∀ j : BitVec 5, j ≠ 27#5 → j ≠ 28#5 → j ≠ 10#5 → j ≠ 25#5 → j ≠ 13#5 →
    f.readReg64 (.gpr j) = u.readReg64 (.gpr j)

/-- The events from 6040 to the `cbz`. -/
def bTr (base S : BitVec 64) (L : BitVec 64) : List Event :=
  [pev base 6040 S, pev base 6044 S, pev base 6048 S, pev base 6052 S, aev base 6056 S true (S + 112#64),
   aev base 6060 S false (L + 0#64)]

theorem setup_b (he : SubtreeRoot.entry m a) (A : Adm e m a) {u t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) t) (ho : HeadOut e.base e.state u) (ao : AOut e m a u t) :
    ∃ f, Seg e.base e.sha (e.state.readReg64 (x 30)) t f (bTr e.base (S0 e.state) (rL e.state)) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) f ∧ BOut e m a u f := by
  have r := room he A
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have rg : ∀ j : BitVec 5, j ≠ 25#5 → j ≠ 10#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j) := ao.regs
  obtain ⟨u1, s1, c1, r1⟩ := step_addi (ret := e.state.readReg64 (x 30)) c ao.pc (by decide) i6040 (by decide)
    (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := e.state.readReg64 (x 30)) c1 r1.pc (by decide) i6044 (by decide)
    (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i6048 (by decide)
    (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i6052 (by decide)
    (by decide)
  have t23 : t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.work := by
    rw [rg _ (by decide) (by decide), ho.x23]; exact reg3 A
  have t22 : t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a) := by
    rw [rg _ (by decide) (by decide), ho.x22, dp_val he A]
  have a1 : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8) := by
    rw [r1.val, t23, add_imm (k := 8) _ (by decide)]
  have a1' : u1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a) := by rw [r1.other _ (by decide), t22]
  have a2 : u2.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (dp m a + 1) := by
    rw [r2.val, a1', add_imm (k := 1) _ (by decide)]
  have a2' : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8) := by rw [r2.other _ (by decide), a1]
  have a3 : u3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (hN m a) := by
    rw [r3.val, a2', a2, add_shl5, hhN]
  have x10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (lw m a) := by
    rw [r4.val, a3, add_imm (k := 32) _ (by decide), hlw]
  have x27 : u4.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8) := by
    rw [r4.other _ (by decide), r3.other _ (by decide), a2']
  have x28 : u4.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (hN m a) := by rw [r4.other _ (by decide), a3]
  have g4 : ∀ j : BitVec 5, j ≠ 27#5 → j ≠ 28#5 → j ≠ 10#5 → j ≠ 25#5 →
      u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h27 h28 h10 h25
    rw [r4.other _ h10, r3.other _ h28, r2.other _ h28, r1.other _ h27, rg _ h25 h10]
  -- 6056: str x10, [sp, #112]
  have sp4 : u4.sp = S0 e.state := c4.sp
  have k4 : Keep e.state.mem u4.mem := (enter_keep _).trans c4.keep
  obtain ⟨u5, s5, c5, p5, m5, o5, sp5⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i6056
    (by rw [sp4]; exact S0_aligned A.spAligned r.1)
    (by rw [sp4]; exact frame_wr he A k4 (c := 112) (by omega))
    (fun p hp => by rw [sp4] at hp; exact Or.inr (Or.inr (local_within (c := 112) (by omega) (by omega) hp)))
  rw [sp4] at s5 m5
  -- 6060: ldr x13, [x20]
  have x20 : u5.readReg64 (.gpr 20#5) = rL e.state := by
    rw [o5, g4 _ (by decide) (by decide) (by decide) (by decide), ho.x20]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := e.state.readReg64 (x 30)) c5 p5 (by decide) i6060 (by decide)
    (by decide) x20 (level_rd0 he A (k := 0) (by omega))
  refine ⟨u6, ?_, c6, ⟨r6.pc, ?_, c6.sp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    simp only [bTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r6.mem, m5, x10, r4.mem, r3.mem, r2.mem, r1.mem, ao.mem]
  · rw [r6.other _ (by decide), o5, x10]
  · rw [r6.val, mode_val he A]
  · rw [r6.other _ (by decide), o5, r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide), ao.x25]
  · rw [r6.other _ (by decide), o5, x27]
  · rw [r6.other _ (by decide), o5, x28]
  · intro j h27 h28 h10 h25 h13
    rw [r6.other _ h13, o5, g4 _ h27 h28 h10 h25]

end

end Ssz.ARM64.ssz_subtree_root.T
