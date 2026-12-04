import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.ZeroPath

/-!
`ssz_subtree_root` when `lo ≥ count`: from the `b.lo` (5980) to the return, with the
guarantees and the result (`zero_path`). Also the permission facts of a state whose
memory keeps the entry's permissions.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem perm_rd (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {p : BitVec 64}
    (h : SubtreeRoot.readable m a p ∨ SubtreeRoot.writable m a p) : M.canRead p 1 = true := by
  rcases h with h | h
  · exact (k p).1 (A.readPerm p h)
  · exact (k p).1 (A.writePerm p h).1

theorem perm_wr (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {p : BitVec 64}
    (h : SubtreeRoot.writable m a p) : M.canWrite p 1 = true := by
  rw [(k p).2]; exact (A.writePerm p h).2

theorem perm_st_rd (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {p : BitVec 64}
    (h : stack e p) : M.canRead p 1 = true := (k p).1 (A.stackPerm p h).1

theorem perm_st_wr (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {p : BitVec 64}
    (h : stack e p) : M.canWrite p 1 = true := by
  rw [(k p).2]; exact (A.stackPerm p h).2

theorem w0_wall (B : Nat) (Wc : BitVec 64 → Prop) {s : State} {p : BitVec 64} (h : W0 s p) : Ws s Wc B p := by
  rcases h with h | h | h
  · exact h.elim
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
  · exact Or.inr (Or.inr h)

/-- The run when `lo ≥ count`, from the `b.lo`. -/
theorem zero_path (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : cnt m a ≤ lo m a) {u : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ fin evs, Walk e.base e.sha (e.state.readReg64 (x 30)) u fin evs ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 16 ∧
      Returned e fin ∧ fin.readReg64 (x 0) = 0#64 ∧ SubtreeRoot.result m a Status.OK (fun p => fin.mem.read8 p) ∧
      ∀ p, ¬SubtreeRoot.writable m a p → ¬stack e p → fin.mem.read8 p = m p := by
  have r := room he A
  have hd := dp_le he
  obtain ⟨_, hW, hhN, hlw, hlws, _, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have sz72 : 72 ≤ workSize m a.work ∧ a.work + workSize m a.work < 2 ^ 64 := by
    rw [← hsz]; rw [hlw, hhN] at hlws; omega
  have zF := zero_fits he
  have cF := ctx_fits he
  have ft := fit A
  have kU : Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  -- 5980: b.lo falls through
  have fails : ConditionHolds .CC u.pstate = false := by
    rw [ho.pstate, lo_val he A, cnt_val he A, cc_ofNat (lo_lt m a) (cnt_lt m a)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]; exact hz
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c ho.pc (by decide) i5980 fails
  -- 5984: x10 := ctx.zero
  have okZ : RdOk (s0 e.state) (W0 e.state) (rC e.state + 40#64) := by
    rw [show rC e.state + 40#64 = rC e.state + BitVec.ofNat 64 40 from rfl, rC_add A 40]
    exact rdok_w0 he A (by omega) (ctx_rd he (k := 40) (by omega))
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i5984 (by decide)
    (by decide) (by rw [j1.regs, ho.x19]) okZ
  rw [zero_val he A] at r2
  -- 5988: x10 += depth << 5
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i5988 (by decide)
    (by decide) (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a) := by
    rw [r3.val, r2.val, r2.other _ (by decide), j1.regs, ho.x22, dp_val he A, add_shl5]
  have x24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := by
    rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs, ho.x24]; exact reg4 A
  have m3 : u3.mem = (s0 e.state).mem := by rw [r3.mem, r2.mem, j1.mem, ho.mem]
  have k3 : Keep e.state.mem u3.mem := (enter_keep _).trans c3.keep
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have srcR : ∀ p, Ssz.Layout.Within (ctxZero m a.ctx + 32 * dp m a) 32 p → SubtreeRoot.readable m a p :=
    zero_rd he hd
  -- COPY32 out <- zero[depth]
  obtain ⟨u4, s4, c4, p4, m4, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
    (c3.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h)) r3.pc
    (by decide) (by decide) (by decide) (by decide) i5992 i5996 i6000 i6004 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) x10 x24
    (fun k hk => perm_rd A k3 (Or.inl (srcR _ (within_offset_nat (by omega) hk))))
    (fun k hk => perm_wr A k3 (Or.inl (within_offset_nat oF hk)))
    (fun p hp => Or.inl (Or.inl ((within_nat_iff oF p).mp hp)))
  -- 6008: b 90f
  obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 6376) c4 p4 (by decide) i6008 (by decide)
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A c5 j5.pc
  have fmem : fin.mem = copyMem (s0 e.state).mem (BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a))
      (BitVec.ofNat 64 a.out) := by rw [finMem, j5.mem, m4, m3]
  -- bytes outside `out`
  have outside : ∀ p, ¬Ssz.Layout.Within a.out 32 p → ¬stack e p → fin.mem.read8 p = m p := by
    intro p ho hs
    rw [fmem, copy_out _ oF ho, m0_byte he A hs]
  refine ⟨fin, _, s1.walk (s2.walk (s3.walk (s4.walk (s5.walk wT)))), ?_, ?_, rt, x0, ?_, ?_⟩
  · have d := S0_dist he A
    have c40 : rC e.state + 40#64 = BitVec.ofNat 64 (a.ctx + 40) := rC_add A 40
    have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [pev e.base 5980 (S0 e.state), aev e.base 5984 (S0 e.state) false (rC e.state + 40#64),
          pev e.base 5988 (S0 e.state)] := by
      apply good_of_own
      intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact ownOk_pev d
      · exact ownOk_rd he A (N := a.ctx + 40) c40 (by omega) (ctx_rd he (k := 40) (by omega))
      · exact ownOk_pev d
    have gc : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        (copyTr e.base 5992 (S0 e.state) (BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a)) (BitVec.ofNat 64 a.out)) :=
      good_copy d (fun p hp => Or.inr (Or.inr (Or.inl (srcR p ((within_nat_iff (by omega) p).mp hp)))))
        (fun p hp => Or.inr (Or.inr (Or.inl ((within_nat_iff oF p).mp hp))))
    have g5 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [pev e.base 6008 (S0 e.state)] := good_of_own fun ev hev => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev; exact ownOk_pev d
    have := g1.append (gc.append (g5.append (good_tail he A)))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
  · simp only [List.length_append, List.length_cons, List.length_nil, copyTr, tailTr_length]
    omega
  · refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a _ _ (fun _ => default) default).mpr
      ⟨rfl, ?_, ?_, ?_⟩
    · have hsw : subtreeWalk (leafRoot (SubtreeRoot.D m a) m (valueFuel (SubtreeRoot.D m a)) (SubtreeRoot.L m a))
          (SubtreeRoot.L m a).count (SubtreeRoot.lo m a) (SubtreeRoot.depth m a) (fun _ => default) default =
          EthLib.Serialization.Ssz.zeroSubtree (dp m a) := by
        unfold subtreeWalk; rw [if_pos hz]
      rw [hsw, ← zero_rootAt he _ hd, fmem]
      have ap : Ssz.Layout.Apart a.out 32 (ctxZero m a.ctx + 32 * dp m a) 32 := by
        have h17 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have := h17.2.2.2
        unfold Ssz.Layout.Apart at this ⊢; omega
      rw [rootAt_copy _ (by omega) oF ap]
      apply rootAt_congr
      intro i hi
      have hw : Ssz.Layout.Within (ctxZero m a.ctx + 32 * dp m a) 32 (addr (ctxZero m a.ctx + 32 * dp m a + i)) := by
        unfold Ssz.Layout.Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact m0_byte he A (notStack A (Or.inl (srcR _ hw)))
    · have hl : levelAt (fun p => fin.mem.read8 p) a.level = levelAt m a.level := by
        apply levelAt_same
        intro i hi
        have hp : Ssz.Layout.Within a.level levelSize (addr (a.level + i)) := by
          have := level_fit he
          unfold Ssz.Layout.Within addr levelSize; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        exact outside _ (level_notOut he hp) (notStack A (Or.inl (Or.inr (Or.inl hp))))
      rw [hl]; exact he.2.1.2
    · show u64At _ _ = u64At _ _
      apply u64At_same
      intro i hi
      have hp : Ssz.Layout.Within a.work (sz m a) (addr (a.work + i)) := by
        unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have h11 := he.2.2.2.2.2.2.2.2.2.2.1
      refine outside _ (fun ho => ?_) (notStack A (Or.inr (Or.inr (Or.inl hp))))
      unfold Ssz.Layout.Apart at h11; unfold Ssz.Layout.Within at hp ho; omega
  · intro p hw hs
    exact outside p (fun ho => hw (Or.inl ho)) hs

end

end Ssz.ARM64.ssz_subtree_root.T
