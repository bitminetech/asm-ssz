import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Turn1

/-!
The merge loop of `ssz_subtree_root` (label 21, 6132 to 6176): while bit `j` of `k` is
1, `h` := hash(frontier[j], h) and `j` += 1 (`merge_turn`); the exit to 6180
(`merge_end`); the whole loop against `mergeRun` (`merge_loop`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem bit_ofNat {k j : Nat} (hj : j < 64) : (BitVec.ofNat 64 k >>> j).getLsbD 0 = k.testBit j := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.add_zero]
  simp [hj]

theorem shr_ofNat {k j : Nat} (hj : j < 64) :
    BitVec.ofNat 64 k >>> ((BitVec.ofNat 64 j).toNat % 64) = BitVec.ofNat 64 k >>> j := by
  rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hj]

/-- The merge loop's exit state (6180). -/
structure MEnd (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (s1 t : State) (k j : Nat) (Fr : Frontier)
    (hc : ByteArray) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 6180
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k
  j : t.mem.read64 (S0 e.state + 120#64) = BitVec.ofNat 64 j
  inv : Inv e m a t Fr
  h : rootAt (fun p => t.mem.read8 p) (hN m a) = hc

/-- The own events of one merge turn besides the call. -/
def mergeTr1 (base S : BitVec 64) : List Event :=
  [aev base 6132 S false (S + 120#64), pev base 6136 S, pev base 6140 S, pev base 6144 S, pev base 6148 S,
   pev base 6152 S, pev base 6156 S]

def mergeTr2 (base S : BitVec 64) : List Event :=
  [aev base 6164 S false (S + 120#64), pev base 6168 S, aev base 6172 S true (S + 120#64), pev base 6176 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem good_merge1 (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (mergeTr1 e.base (S0 e.state)) := by
  have d := S0_dist he A
  apply good_of_own
  intro ev hev
  simp only [mergeTr1, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_frame he A (c := 120) (by omega)
  all_goals exact ownOk_pev d

theorem good_merge2 (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (mergeTr2 e.base (S0 e.state)) := by
  have d := S0_dist he A
  apply good_of_own
  intro ev hev
  simp only [mergeTr2, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl
  · exact ownOk_frame he A (c := 120) (by omega)
  · exact ownOk_pev d
  · exact ownOk_frame he A (c := 120) (by omega)
  · exact ownOk_pev d

/-- A bit `j` of a leaf number `k < m` is below the depth. -/
theorem bit_le (he : SubtreeRoot.entry m a) {k j : Nat} (hk : k < mm m a) (hb : 2 ^ j ≤ k + 1) (hj : j < 64) :
    j ≤ dp m a := by
  by_cases h : 64 ≤ dp m a
  · omega
  · have hm : mm m a ≤ 2 ^ dp m a := by
      show subtreeLeaves (cnt m a) (lo m a) (dp m a) ≤ _
      unfold subtreeLeaves; rw [if_pos (by omega)]; exact Nat.min_le_right _ _
    by_contra hc
    have : 2 ^ (dp m a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at this
    omega

theorem merge_turn (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k j : Nat} {Fr : Frontier} {hc : ByteArray} (M : MSt e m a s1 t k j Fr hc)
    (hj : j < 64) (hjd : j ≤ dp m a) (hb : k.testBit j = true) (hk : k < 2 ^ 64) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧ MSt e m a s1 u k (j + 1) Fr (hashPair (Fr j) hc) ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6305 := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have spOf : ∀ {u : State} {W : BitVec 64 → Prop}, Ctx e.base e.sha s1 FL W u → u.sp = S0 e.state :=
    fun c => c.sp.trans hs1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  -- 6132: ldr x10, [sp, #120]
  obtain ⟨u1, s1', c1', r1⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) M.ctx M.pc (by decide) i6132 (by decide)
    (by decide) (by rw [spOf M.ctx]; exact al) (by rw [spOf M.ctx]; exact frame_rd he A (kOf M.ctx) (c := 120) (by omega))
  rw [spOf M.ctx, M.j] at r1
  rw [spOf M.ctx] at s1'
  -- 6136: lsr x11, x26, x10; 6140: tbz
  obtain ⟨u2, s2, c2, r2⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i6136 (by decide)
    (by decide)
  rw [r1.val, r1.other _ (by decide), M.x26, shr_ofNat hj] at r2
  obtain ⟨u3, s3, c3, j3⟩ := step_tbz_next (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i6140
    (by rw [r2.val, bit_ofNat hj, hb])
  -- 6144 .. 6156: the arguments
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 j3.pc (by decide) i6144 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i6148 (by decide)
    (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i6152 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_mov (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i6156 (by decide) (by decide)
  have m7 : u7.mem = t.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, j3.mem, r2.mem, r1.mem]
  have I7 : Inv e m a u7 Fr := inv_of_same he M.inv (fun p _ => by rw [m7])
    (by have w := M.inv.walk; rw [← m7] at w; exact w) (fun h => by have w := M.inv.lwz h; rw [← m7] at w; exact w)
  have x1 : u7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (slot a j) := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.val, r4.other _ (by decide), r4.other _ (by decide),
      j3.regs, j3.regs, r2.other _ (by decide), r2.other _ (by decide), r1.val, (regs_of so c1').x27, add_shl5]
    show _ = BitVec.ofNat 64 (subtreeSlotAt a.work j)
    unfold subtreeSlotAt; congr 1
  have x0 : u7.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]; exact (regs_of so c3).x19
  have x2 : u7.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (hN m a) := by
    rw [r7.other _ (by decide), r6.val]; exact (regs_of so c5).x28
  have x3 : u7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (hN m a) := by
    rw [r7.val]; exact (regs_of so c6).x28
  obtain ⟨g, evs, sg, HO⟩ := hash_call (ret := e.state.readReg64 (x 30)) he A hz c1 c7 r7.pc (by decide) i6160
    (by rw [r7.pc]; bv_omega) (L := slot a j) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl)) x0 x1 x2 x3 I7
  -- 6164: ldr x10, [sp, #120]
  obtain ⟨u8, s8, c8, r8⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) HO.ctx HO.pc (by decide) i6164
    (by decide) (by decide) (by rw [spOf HO.ctx]; exact al)
    (by rw [spOf HO.ctx]; exact frame_rd he A (kOf HO.ctx) (c := 120) (by omega))
  have v8 : g.mem.read64 (S0 e.state + 120#64) = BitVec.ofNat 64 j := by
    rw [← M.j, ← m7]
    exact read64_congr fun i hi => HO.loc _ (local_within (c := 120) (by omega) (by omega)
      (within_offset _ i 8 hi (by omega)))
  rw [spOf HO.ctx, v8] at r8
  rw [spOf HO.ctx] at s8
  -- 6168: add x10, x10, #1; 6172: str x10, [sp, #120]; 6176: b 21b
  obtain ⟨u9, s9, c9, r9⟩ := step_addi (ret := e.state.readReg64 (x 30)) c8 r8.pc (by decide) i6168 (by decide)
    (by decide)
  rw [r8.val, add_imm (k := 1) _ (by decide)] at r9
  obtain ⟨u10, s10, c10, p10, m10, o10, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c9 r9.pc (by decide) i6172
    (by rw [spOf c9]; exact al) (by rw [spOf c9]; exact frame_wr he A (kOf c9) (c := 120) (by omega))
    (fun p hp => by rw [spOf c9] at hp; exact Or.inr (Or.inr (local_within (c := 120) (by omega) (by omega) hp)))
  rw [spOf c9, r9.val, r9.mem, r8.mem] at m10
  rw [spOf c9] at s10
  obtain ⟨u, s11, c11, j11⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 6132) c10 p10 (by decide) i6176
    (by decide)
  have mu : u.mem = g.mem.write64 (S0 e.state + 120#64) (BitVec.ofNat 64 (j + 1)) := by rw [j11.mem, m10]
  refine ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (sg.trans (s8.trans
    (s9.trans (s10.trans s11)))))))))), ⟨c11, j11.pc, ?_, by rw [mu, read64_write64_same],
    inv_local he A hz HO.inv (c := 120) (Or.inr (Or.inr rfl)) mu, ?_⟩, ?_, ?_⟩
  · rw [j11.regs, o10, r9.other _ (by decide), r8.other _ (by decide), HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩),
      r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), j3.regs,
      r2.other _ (by decide), r1.other _ (by decide), M.x26]
  · rw [← I7.fr j hjd, ← M.h]
    have hm7 : rootAt (fun p => u7.mem.read8 p) (hN m a) = rootAt (fun p => t.mem.read8 p) (hN m a) := by
      rw [m7]
    rw [← hm7, ← HO.res]
    apply rootAt_congr
    intro i hi
    show u.mem.read8 _ = g.mem.read8 _
    rw [mu, read8_write64_out]
    intro hw
    obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
    have hsz : sz m a = workSize m a.work := rfl
    have hb : Ssz.Layout.Within a.work (sz m a) (addr (hN m a + i)) := by
      unfold Ssz.Layout.Within addr; rw [hlw] at hlws; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact notStack A (Or.inr (Or.inr (Or.inl hb))) (frame_within he A (c := 120) (k := 8) (by omega) hw)
  · rw [hs1] at *
    have := (good_merge1 he A).append (HO.good.append (good_merge2 he A))
    simpa only [mergeTr1, mergeTr2, List.cons_append, List.nil_append, List.append_assoc] using this
  · have := HO.steps
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end

end Ssz.ARM64.ssz_subtree_root.T
