import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.LeafCall

/-!
The leaf loop of `ssz_subtree_root`, first part of a turn: from the loop head (6088,
`LSt`) with `k < m` through the arguments (6096 to 6120) and the leaf call (6124) to the
merge loop head (6132, `MSt` with `j = 0`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The leaves of the subtree. -/
abbrev leafF (m : Bytes) (a : SubtreeRoot.Args) : Nat → ByteArray :=
  leafRoot (SubtreeRoot.D m a) m (valueFuel (SubtreeRoot.D m a)) (SubtreeRoot.L m a)

/-- The fixed registers of the loops. -/
structure Regs (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (t : State) : Prop where
  x19 : t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.level
  x21 : t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (lo m a)
  x22 : t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a)
  x24 : t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out
  x25 : t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (mm m a)
  x27 : t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (a.work + 8)
  x28 : t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (hN m a)

theorem regs_of {e : Env} {m : Bytes} {a : SubtreeRoot.Args} {s1 t : State} {W : BitVec 64 → Prop}
    (so : SOut e m a s1) (c : Ctx e.base e.sha s1 FL W t) : Regs e m a t :=
  ⟨(c.regs 19#5 rfl).trans so.x19, (c.regs 20#5 rfl).trans so.x20, (c.regs 21#5 rfl).trans so.x21,
    (c.regs 22#5 rfl).trans so.x22, (c.regs 24#5 rfl).trans so.x24, (c.regs 25#5 rfl).trans so.x25,
    (c.regs 27#5 rfl).trans so.x27, (c.regs 28#5 rfl).trans so.x28⟩

/-- The leaf loop head. -/
structure LSt (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (s1 t : State) (k : Nat) (Fr : Frontier)
    (hv : ByteArray) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 6088
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k
  inv : Inv e m a t Fr
  h : rootAt (fun p => t.mem.read8 p) (hN m a) = hv

/-- The merge loop head. -/
structure MSt (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (s1 t : State) (k j : Nat) (Fr : Frontier)
    (hc : ByteArray) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 6132
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k
  j : t.mem.read64 (S0 e.state + 120#64) = BitVec.ofNat 64 j
  inv : Inv e m a t Fr
  h : rootAt (fun p => t.mem.read8 p) (hN m a) = hc

/-- The events of 6088 to 6120. -/
def preTr (base S : BitVec 64) : List Event :=
  [pev base 6088 S, pev base 6092 S, pev base 6096 S, aev base 6100 S true (S + 96#64), pev base 6104 S,
   pev base 6108 S, pev base 6112 S, aev base 6116 S false (S + 112#64), pev base 6120 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem good_preTr (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (preTr e.base (S0 e.state)) := by
  have d := S0_dist he A
  apply good_of_own
  intro ev hev
  simp only [preTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_frame he A (c := 96) (by omega)
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_frame he A (c := 112) (by omega)
  · exact ownOk_pev d

theorem turn_a (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) (ih : IHLeaf m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k : Nat} {Fr : Frontier} {hv : ByteArray} (L : LSt e m a s1 t k Fr hv) (hk : k < mm m a) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧ MSt e m a s1 u k 0 Fr (leafF m a (lo m a + k)) ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧
      evs.length ≤ 11 + leafSteps cst K (subLv m a) := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have R := regs_of so L.ctx
  have mmL : mm m a < 2 ^ 64 := by
    have h1 := Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_le (cnt m a) (lo m a) (dp m a)
    have h2 := cnt_lt m a
    show subtreeLeaves (cnt m a) (lo m a) (dp m a) < 2 ^ 64
    omega
  have hlk : lo m a + k < cnt m a := Ssz.Proofs.Reference.MerkleWalkBounds.subtree_index_lt _ _ _ _ hk
  have cntL := cnt_lt m a
  have tsp : t.sp = S0 e.state := L.ctx.sp.trans hs1
  -- 6088, 6092
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) L.ctx L.pc (by decide) i6088
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i6092
    (by rw [r1.pstate, L.x26, R.x25, cs_ofNat (by omega) mmL]; simpa using hk)
  -- 6096: x10 := lo + k
  obtain ⟨u3, s3, c3, r3⟩ := step_addr (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i6096 (by decide)
    (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (lo m a + k) := by
    rw [r3.val, j2.regs, j2.regs, r1.regs, r1.regs, R.x21, L.x26, ← BitVec.ofNat_add]
  -- 6100: str x10, [sp, #96]
  have k3 : Keep e.state.mem u3.mem := (enter_keep _).trans (Ctx.trans c1 c3 fl18).keep
  have sp3 : u3.sp = S0 e.state := c3.sp.trans hs1
  obtain ⟨u4, s4, c4, p4, m4, o4, sp4⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i6100
    (by rw [sp3]; exact S0_aligned A.spAligned r.1)
    (by rw [sp3]; exact frame_wr he A k3 (c := 96) (by omega))
    (fun p hp => by rw [sp3] at hp; exact Or.inr (Or.inr (local_within (c := 96) (by omega) (by omega) hp)))
  rw [sp3, x10] at m4
  rw [sp3] at s4
  have m3 : u3.mem = t.mem := by rw [r3.mem, j2.mem, r1.mem]
  rw [m3] at m4
  have I4 : Inv e m a u4 Fr := inv_local he A hz L.inv (c := 96) (Or.inl rfl) m4
  -- 6104 .. 6120
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 p4 (by decide) i6104 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i6108 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_addi (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i6112 (by decide) (by decide)
  have sp7 : u7.sp = S0 e.state := c7.sp.trans hs1
  have m7 : u7.mem = u4.mem := by rw [r7.mem, r6.mem, r5.mem]
  obtain ⟨u8, s8, c8, r8⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i6116 (by decide)
    (by decide) (by rw [sp7]; exact S0_aligned A.spAligned r.1)
    (by rw [sp7]; exact frame_rd he A ((enter_keep _).trans (Ctx.trans c1 c7 fl18).keep) (c := 112) (by omega))
  rw [sp7, m7, I4.l112] at r8
  rw [sp7] at s8
  obtain ⟨u9, s9, c9, r9⟩ := step_mov (ret := e.state.readReg64 (x 30)) c8 r8.pc (by decide) i6120 (by decide) (by decide)
  have m9 : u9.mem = u4.mem := by rw [r9.mem, r8.mem, m7]
  have R9 := regs_of so c9
  have I9 : Inv e m a u9 Fr := inv_of_same he I4 (fun p _ => by rw [m9]) (by
    have w := I4.walk; rw [← m9] at w; exact w) (fun h => by have w := I4.lwz h; rw [← m9] at w; exact w)
  have hx : u9.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 (lo m a + k) := by
    rw [m9, m4, read64_write64_same]
  -- the leaf call
  obtain ⟨g, evs, sg, lo'⟩ := leaf_call (ret := e.state.readReg64 (x 30)) he A ih c1 c9 r9.pc hk
    (by rw [r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide),
      r5.val]; exact (regs_of so c4).x19)
    (by rw [r9.other _ (by decide), r8.other _ (by decide), r7.other _ (by decide), r6.val]; exact (regs_of so c5).x20)
    (by rw [r9.other _ (by decide), r8.other _ (by decide), r7.val]
        show u6.sp + _ = _
        rw [c6.sp.trans hs1, show ((0x060#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 96#64 by decide])
    (by rw [r9.other _ (by decide), r8.val])
    (by rw [r9.val]; exact (regs_of so c8).x28)
    hx I9
  -- 6128: str xzr, [sp, #120]
  have spg : g.sp = S0 e.state := lo'.ctx.sp.trans hs1
  have kg : Keep e.state.mem g.mem := (enter_keep _).trans (Ctx.trans c1 lo'.ctx fl18).keep
  obtain ⟨u, s10, c10, p10, m10, o10, sp10⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) lo'.ctx lo'.pc
    (by decide) i6128 (by rw [spg]; exact S0_aligned A.spAligned r.1)
    (by rw [spg]; exact frame_wr he A kg (c := 120) (by omega))
    (fun p hp => by rw [spg] at hp; exact Or.inr (Or.inr (local_within (c := 120) (by omega) (by omega) hp)))
  rw [spg, show g.readReg64 .xzr = 0#64 from rfl] at m10
  rw [spg] at s10
  have x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k := by
    rw [o10, lo'.regs 26#5 (Or.inr ⟨by decide, by decide⟩), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), o4, r3.other _ (by decide), j2.regs,
      r1.regs, L.x26]
  refine ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
    (sg.trans s10))))))))), ⟨c10, p10, x26, by rw [m10, read64_write64_same],
    inv_local he A hz lo'.inv (c := 120) (Or.inr (Or.inr rfl)) m10, ?_⟩, ?_, ?_⟩
  · show _ = leafRoot (SubtreeRoot.D m a) m (valueFuel (SubtreeRoot.D m a)) (SubtreeRoot.L m a) (lo m a + k)
    rw [← lo'.res]
    apply rootAt_congr
    intro i hi
    show u.mem.read8 _ = g.mem.read8 _
    rw [m10, read8_write64_out]
    intro hw
    obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
    have hsz : sz m a = workSize m a.work := rfl
    have hb : Ssz.Layout.Within a.work (sz m a) (addr (hN m a + i)) := by
      unfold Ssz.Layout.Within addr; rw [hlw] at hlws; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact notStack A (Or.inr (Or.inr (Or.inl hb))) (frame_within he A (c := 120) (k := 8) (by omega) hw)
  · rw [hs1] at *
    have g1 := good_preTr he A
    have g2 := lo'.good
    have g3 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [aev e.base 6128 (S0 e.state) true (S0 e.state + 120#64)] :=
      good_of_own fun ev hev => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev
        exact ownOk_frame he A (c := 120) (by omega)
    have := g1.append (g2.append g3)
    simpa only [preTr, List.cons_append, List.nil_append, List.append_assoc] using this
  · have := lo'.steps
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end

end Ssz.ARM64.ssz_subtree_root.T
