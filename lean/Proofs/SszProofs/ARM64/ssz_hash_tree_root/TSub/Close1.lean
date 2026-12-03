import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Loop

/-!
The closing loop of `ssz_subtree_root` (label 41): its state (`CSt` at 6220, `pending`
in the local at SP + 104), the exit of the leaf loop into it (`close_start`), and the
reads of `ctx.zero` and of the zero roots from a loop state.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The closing loop head. -/
structure CSt (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (s1 t : State) (j : Nat) (pend : Bool)
    (hc : ByteArray) (Fr : Frontier) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 6220
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j
  pw : t.mem.read64 (S0 e.state + 104#64) = if pend then 1#64 else 0#64
  inv : Inv e m a t Fr
  h : rootAt (fun p => t.mem.read8 p) (hN m a) = hc

def closeStartTr (base S : BitVec 64) : List Event :=
  [pev base 6088 S, pev base 6092 S, aev base 6212 S true (S + 104#64), pev base 6216 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The `Ctx` and zero table bytes are not writable. -/
theorem shared_notW (he : SubtreeRoot.entry m a) {p : Address}
    (hp : Ssz.Layout.Within a.ctx 64 p ∨ Ssz.Layout.Within (ctxZero m a.ctx) (65 * 32) p) :
    ¬SubtreeRoot.writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, h17, h18, _, _, _, e1, _, e3, _⟩ := he
  obtain ⟨_, w2, _, w4⟩ := h16
  obtain ⟨_, o2, _, o4⟩ := h17
  obtain ⟨_, l2, _, l4⟩ := h18
  unfold Ssz.Layout.Apart at w2 w4 o2 o4 l2 l4 e1 e3
  unfold levelSize at l2 l4
  intro hw
  rcases hw with hw | hw | hw | hw <;>
    (try unfold walkBytes at hw) <;> (try unfold shaInput at hw) <;> unfold Ssz.Layout.Within at hw <;>
    rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp <;> omega

/-- A loop state keeps every readable byte that is not writable. -/
theorem kept_rd (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) {p : Address}
    (hr : SubtreeRoot.readable m a p) (hw : ¬SubtreeRoot.writable m a p) : t.mem.read8 p = m p :=
  kept_of_ctx he A c p hr hw

theorem zero_mem (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) {j : Nat} (hj : j ≤ 64) :
    rootAt (fun p => t.mem.read8 p) (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j := by
  rw [← zero_rootAt he j hj]
  have zF := zero_fits he
  apply rootAt_congr
  intro i hi
  have hb : Ssz.Layout.Within (ctxZero m a.ctx) (65 * 32) (addr (ctxZero m a.ctx + 32 * j + i)) := by
    unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  exact kept_rd he A c (Or.inl (Or.inr (Or.inr (Or.inr hb)))) (shared_notW he (Or.inr hb))

theorem zero_ptr (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) :
    t.mem.canRead (BitVec.ofNat 64 a.ctx + 40#64) 8 = true ∧
      t.mem.read64 (BitVec.ofNat 64 a.ctx + 40#64) = BitVec.ofNat 64 (ctxZero m a.ctx) := by
  have cF := ctx_fits he
  have e40 : BitVec.ofNat 64 a.ctx + 40#64 = BitVec.ofNat 64 (a.ctx + 40) := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
  have hb : ∀ p, Ssz.Layout.Within (a.ctx + 40) 8 p → Ssz.Layout.Within a.ctx 64 p := fun p hp => by
    unfold Ssz.Layout.Within at hp ⊢; omega
  rw [e40]
  refine ⟨?_, ?_⟩
  · apply caller_read_of_bytes
    intro i hi
    exact perm_rd A ((enter_keep _).trans c.keep) (Or.inl (Or.inl (Or.inr (Or.inl
      (hb _ (within_offset_nat (by omega) hi))))))
  · have : t.mem.read64 (BitVec.ofNat 64 (a.ctx + 40)) = e.state.mem.read64 (BitVec.ofNat 64 (a.ctx + 40)) := by
      apply read64_congr
      intro i hi
      have hp := hb _ (within_offset_nat (n := 8) (by omega) hi)
      rw [kept_rd he A c (Or.inl (Or.inr (Or.inl hp))) (shared_notW he (Or.inl hp)), A.memory]
    rw [this]; exact read64_u64At m _ A.memory _

theorem close_start (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {Fr : Frontier} {hv : ByteArray} (L : LSt e m a s1 t (mm m a) Fr hv) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeStartTr e.base (S0 e.state)) ∧
      CSt e m a s1 u 0 false hv Fr := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have mmL : mm m a < 2 ^ 64 := by
    have h1 := Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_le (cnt m a) (lo m a) (dp m a)
    have h2 := cnt_lt m a
    show subtreeLeaves (cnt m a) (lo m a) (dp m a) < 2 ^ 64
    omega
  have R := regs_of so L.ctx
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) L.ctx L.pc (by decide) i6088
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 6212) c1' r1.pc (by decide)
    i6092 (by decide) (by rw [r1.pstate, L.x26, R.x25, cs_ofNat mmL mmL]; simp)
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, p3, m3, o3, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i6212
    (by rw [sp2]; exact al)
    (by rw [sp2]; exact frame_wr he A ((enter_keep _).trans (Ctx.trans c1 c2 fl18).keep) (c := 104) (by omega))
    (fun p hp => by rw [sp2] at hp; exact Or.inr (Or.inr (local_within (c := 104) (by omega) (by omega) hp)))
  rw [sp2, show u2.readReg64 .xzr = 0#64 from rfl, j2.mem, r1.mem] at m3
  rw [sp2] at s3
  obtain ⟨u, s4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 p3 (by decide) i6216 (by decide)
    (by decide)
  have mu : u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 104) 0#64 := by rw [r4.mem, m3]
  refine ⟨u, ?_, ⟨c4, r4.pc, by rw [r4.val]; rfl, ?_, inv_local he A hz L.inv (c := 104) (Or.inr (Or.inl rfl)) mu, ?_⟩⟩
  · have h := s1'.trans (s2.trans (s3.trans s4))
    rw [hs1] at h
    simpa only [closeStartTr, List.cons_append, List.nil_append] using h
  · rw [mu, read64_write64_same]; rfl
  · rw [← L.h]
    apply rootAt_congr
    intro i hi
    show u.mem.read8 _ = t.mem.read8 _
    rw [mu, read8_write64_out]
    intro hw
    obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
    have hsz : sz m a = workSize m a.work := rfl
    have hb : Ssz.Layout.Within a.work (sz m a) (addr (hN m a + i)) := by
      unfold Ssz.Layout.Within addr; rw [hlw] at hlws; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact notStack A (Or.inr (Or.inr (Or.inl hb))) (frame_within he A (c := 104) (k := 8) (by omega) hw)

theorem good_closeStart (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (closeStartTr e.base (S0 e.state)) := by
  have d := S0_dist he A
  apply good_of_own
  intro ev hev
  simp only [closeStartTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_frame he A (c := 104) (by omega)
  · exact ownOk_pev d

end

end Ssz.ARM64.ssz_subtree_root.T
