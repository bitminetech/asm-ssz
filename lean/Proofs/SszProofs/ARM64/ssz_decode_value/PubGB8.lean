import SszProofs.ARM64.ssz_decode_value.PubGB7

/-!
Public trace, group B, one run: the head of a `BitList` part (label 33, 5800 to 5860) and the zero scan
(label 34) with their events.

- `zscan_ev`: the zero scan from index `i` to the first non-zero byte `i₀` (or the end), ending in a refusal.
- `bits_head_ev`: a refusal, the state at the zero scan (5840), or the state at the delimiter (5860).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_z flags_c)
open Ssz.Layout (u64At byteAt)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt step_part)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `k` zero bytes scanned from the index `i`. -/
def zEv (base sp : BitVec 64) (P : Nat) : Nat → Nat → List Event
  | _, 0 => []
  | i, k + 1 => [pev base 5840 sp, pev base 5844 sp, bev base 5848 sp false (BitVec.ofNat 64 (P + i)) 1,
      pev base 5852 sp] ++ zEv base sp P (i + 1) k

/-- The zero scan from the index `i` to the first non-zero byte `i₀` (or to the end `S`), with the refusal. -/
def zscanEv (base sp : BitVec 64) (P S i i₀ : Nat) : List Event :=
  zEv base sp P i (i₀ - i) ++
    (if i₀ = S then [pev base 5840 sp, pev base 5844 sp, pev base 7144 sp, pev base 7148 sp]
    else [pev base 5840 sp, pev base 5844 sp, bev base 5848 sp false (BitVec.ofNat 64 (P + i₀)) 1,
      pev base 5852 sp, pev base 5856 sp, pev base 7152 sp, pev base 7156 sp])

/-- 5800 to 5816. -/
def bhEv1 (base sp : BitVec 64) (ctx cursor : Nat) : List Event :=
  [aev base 5800 sp false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 0),
    aev base 5804 sp false (BitVec.ofNat 64 ctx + BitVec.ofNat 64 24), pev base 5808 sp, pev base 5812 sp,
    pev base 5816 sp]

/-- 5820, 5824. -/
def bhEv2 (base sp : BitVec 64) : List Event := [pev base 5820 sp, pev base 5824 sp]

/-- 5828, 5832. -/
def bhEv3 (base sp : BitVec 64) (x : Nat) : List Event :=
  [bev base 5828 sp false (BitVec.ofNat 64 x) 1, pev base 5832 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem zscan_ev (he : entry m a) (A : Adm e m a) {P S i₀ c : Nat} (hP : pos m a ≤ P)
    (hPS : P + S ≤ endAddr m a) (hi₀ : i₀ ≤ S)
    (hz0 : ∀ k, k < i₀ → (byteAt m (P + k)).toNat = 0) (hnz : i₀ < S → (byteAt m (P + i₀)).toNat ≠ 0)
    (hw : wv m a = .error c) (hc : c = if i₀ = S then Ssz.Status.NO_DELIMITER else Ssz.Status.TRAILING_ZEROS) :
    ∀ n (u₀ u : State) (evs₀ L : List Event) (i : Nat), n = i₀ - i → i ≤ i₀ → Acc e m a u₀ evs₀ u L →
      u.pc = e.base + BitVec.ofNat 64 5840 →
      u.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P + i) → u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (P + S) →
      ErrOut e m a u₀ evs₀ (L ++ zscanEv e.base (T0 e).sp P S i i₀) c := by
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  intro n
  induction n with
  | zero =>
    intro u₀ u evs₀ L i hn hi core pc x15 x12
    have hii : i₀ = i := by omega
    rw [hii] at hz0 hnz hc ⊢
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i5840
    have core1 := core.ext s1 c1 (good_pev1 A 5840) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
    by_cases hS : i = S
    · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 7144) c1 f1.pc (by decide) i5844 (by decide)
        (by rw [f1.pstate, hs_iff', x15, x12, hS]; simp)
      have core2 := core1.ext s2 c2 (good_pev1 A 5844) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
      rw [if_pos hS] at hc
      exact (done_err_ev A core2 j2.pc (c := c) (by rw [hc]; show (7144, 13) ∈ refusals; simp [refusals]) hw).of_eq
        (by simp [zscanEv, zEv, hS])
    · have hiS : i < S := by omega
      obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i5844
        (by rw [f1.pstate, hs_iff', x15, x12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; simp; omega)
      have core2 := core1.ext s2 c2 (good_pev1 A 5844) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
      have x15' : u2.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P + i) := by rw [j2.regs, f1.regs]; exact x15
      obtain ⟨rd, vq, gq⟩ := byte_rd he A c2 (x := P + i) (by omega) (by omega) 5848
      obtain ⟨u3, s3, c3, m3, r3⟩ := step_ldrb_post (ret := ret e) c2 j2.pc (by decide) i5848 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by rw [x15']; exact rd)
      rw [x15'] at s3 r3
      have core3 := core2.ext s3 c3 gq (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [m3])
      have bv : (u3.readReg .W32 (.gpr 16#5)).toNat = (byteAt m (P + i)).toNat := by
        apply w32_val u3 16#5 (by have := (byteAt m (P + i)).toNat_lt; omega) r3.val1
        rw [vq]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := (m (BitVec.ofNat 64 (P + i))).isLt; omega)
      have hb0 : ¬ (byteAt m (P + i)).toNat = 0 := hnz hiS
      obtain ⟨u4, s4, c4, j4⟩ := step_cbzw_next (ret := ret e) c3 r3.pc (by decide) i5852
        ((toNat_ne0 bv).mpr hb0)
      have core4 := core3.ext s4 c4 (good_pev1 A 5852) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret e) (d := 7152) c4 j4.pc (by decide) i5856 (by decide)
      have core5 := core4.ext s5 c5 (good_pev1 A 5856) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      rw [if_neg hS] at hc
      exact (done_err_ev A core5 j5.pc (c := c) (by rw [hc]; show (7152, 14) ∈ refusals; simp [refusals]) hw).of_eq
        (by simp [zscanEv, zEv, hS])
  | succ n ih =>
    intro u₀ u evs₀ L i hn hi core pc x15 x12
    have hiS : i < S := by omega
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i5840
    have core1 := core.ext s1 c1 (good_pev1 A 5840) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i5844
      (by rw [f1.pstate, hs_iff', x15, x12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; simp; omega)
    have core2 := core1.ext s2 c2 (good_pev1 A 5844) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have x15' : u2.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P + i) := by rw [j2.regs, f1.regs]; exact x15
    obtain ⟨rd, vq, gq⟩ := byte_rd he A c2 (x := P + i) (by omega) (by omega) 5848
    obtain ⟨u3, s3, c3, m3, r3⟩ := step_ldrb_post (ret := ret e) c2 j2.pc (by decide) i5848 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [x15']; exact rd)
    rw [x15'] at s3 r3
    have core3 := core2.ext s3 c3 gq (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [m3])
    have bv : (u3.readReg .W32 (.gpr 16#5)).toNat = (byteAt m (P + i)).toNat := by
      apply w32_val u3 16#5 (by have := (byteAt m (P + i)).toNat_lt; omega) r3.val1
      rw [vq]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (m (BitVec.ofNat 64 (P + i))).isLt; omega)
    have hb0 : (byteAt m (P + i)).toNat = 0 := hz0 i (by omega)
    obtain ⟨u4, s4, c4, j4⟩ := step_cbzw_taken (ret := ret e) (d := 5840) c3 r3.pc (by decide) i5852 (by decide)
      (by apply BitVec.eq_of_toNat_eq; rw [bv, hb0]; rfl)
    have core4 := core3.ext s4 c4 (good_pev1 A 5852) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    have := ih u₀ u4 evs₀ _ (i + 1) (by omega) (by omega) core4 j4.pc
      (by rw [j4.regs, r3.val2]; exact (ofNat_add (P + i) 1).trans (by rw [Nat.add_assoc]))
      (by rw [j4.regs, r3.other _ (by decide) (by decide), j2.regs, f1.regs]; exact x12)
    refine this.of_eq ?_
    have hst : zscanEv e.base (T0 e).sp P S i i₀ =
        [pev e.base 5840 (T0 e).sp, pev e.base 5844 (T0 e).sp,
          bev e.base 5848 (T0 e).sp false (BitVec.ofNat 64 (P + i)) 1, pev e.base 5852 (T0 e).sp] ++
        zscanEv e.base (T0 e).sp P S (i + 1) i₀ := by
      unfold zscanEv
      rw [show i₀ - i = (i₀ - (i + 1)) + 1 by omega, zEv]
      simp
    rw [hst]
    simp

theorem bits_head_ev (he : entry m a) (A : Adm e m a) (bl : BaseLe)
    {u₀ u : State} {evs₀ L : List Event} {r b : Nat} {stp : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 5800)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList) (pr : PartRegs m a u r b) (cur : CurAt m a u stp) :
    (endAddr m a - stp.pos < scope m a ∧
      ErrOut e m a u₀ evs₀ (L ++ bhEv1 e.base (T0 e).sp a.ctx a.cursor ++
        [pev e.base 7104 (T0 e).sp, pev e.base 7108 (T0 e).sp]) 5) ∨
    (¬ endAddr m a - stp.pos < scope m a ∧ scope m a = 0 ∧
      ErrOut e m a u₀ evs₀ (L ++ bhEv1 e.base (T0 e).sp a.ctx a.cursor ++ bhEv2 e.base (T0 e).sp ++
        [pev e.base 7136 (T0 e).sp, pev e.base 7140 (T0 e).sp]) 12) ∨
    (¬ endAddr m a - stp.pos < scope m a ∧ scope m a ≠ 0 ∧ (byteAt m (stp.pos + scope m a - 1)).toNat = 0 ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ bhEv1 e.base (T0 e).sp a.ctx a.cursor ++ bhEv2 e.base (T0 e).sp ++
        bhEv3 e.base (T0 e).sp (stp.pos + scope m a - 1) ++ [pev e.base 5836 (T0 e).sp]) ∧
        v.pc = e.base + BitVec.ofNat 64 5840 ∧
        v.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (stp.pos + 0) ∧
        v.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a)) ∨
    (¬ endAddr m a - stp.pos < scope m a ∧ scope m a ≠ 0 ∧ (byteAt m (stp.pos + scope m a - 1)).toNat ≠ 0 ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ bhEv1 e.base (T0 e).sp a.ctx a.cursor ++ bhEv2 e.base (T0 e).sp ++
        bhEv3 e.base (T0 e).sp (stp.pos + scope m a - 1)) ∧
        v.pc = e.base + BitVec.ofNat 64 5860 ∧ PartRegs m a v r b ∧ CurAt m a v stp ∧
        v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos ∧
        v.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) ∧
        v.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat) := by
  obtain ⟨hsw, hsp, hs0, _⟩ := part_facts he bl hp
  have sclt := scope_lt he hs0
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hw0 := bits_part hp hk
  have wvq := wv_eq m a
  -- 5800: cursor.pos
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i5800 (by decide) (by decide)
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by rw [r1.val]; exact cur_pos_val cur
  have core1 := core.ext s1 c1 (good_cur he A (c := 0) (by omega) 5800 false)
    (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  -- 5804: ctx.end
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hE : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have okE := rdok he A (x := a.ctx + 24) (by omega) hE
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) hE
  have gE := good_rd A (x := a.ctx + 24) (by omega) hE 5804
  rw [← ofNat_add] at okE vE gE
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i5804 rfl (by decide)
    (by rw [r1.other _ (by decide)]; exact core.x19) okE
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r2.val, vE]; rfl
  have core2 := core1.ext s2 c2 gE
    (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  -- 5808: bytes left, ctx.end - pos
  obtain ⟨u3, s3, c3, r3⟩ := step_subr (ret := ret e) c2 r2.pc (by decide) i5808 rfl (by decide)
  have v12' : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (endAddr m a - stp.pos) := by
    rw [r3.val, v13, r2.other 11#5 (by decide), v11, ofNat_sub64 (by omega) (by omega)]
  have core3 := core2.ext s3 c3 (good_pev1 A 5808)
    (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  -- 5812, 5816: TRUNCATED
  obtain ⟨u4, s4, c4, f4⟩ := step_cmp (ret := ret e) c3 r3.pc (by decide) i5812
  have core4 := core3.ext s4 c4 (good_pev1 A 5812) (fun j _ => f4.regs j) (fun p _ => by rw [f4.mem])
  have x25_3 : u3.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [r3.other 25#5 (by decide), r2.other 25#5 (by decide), r1.other 25#5 (by decide)]; exact pr.x25
  have lo4 : ConditionHolds .CC u4.pstate = decide (endAddr m a - stp.pos < scope m a) := by
    rw [f4.pstate, cc_iff', v12', x25_3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show endAddr m a - stp.pos < 2 ^ 64 by omega), Nat.mod_eq_of_lt sclt]
  have hsp' : stp.pos = pos m a := hsp
  by_cases htr : endAddr m a - stp.pos < scope m a
  · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 7104) c4 f4.pc (by decide) i5816 (by decide)
      (by rw [lo4]; simp [htr])
    have core5 := core4.ext s5 c5 (good_pev1 A 5816) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
    refine Or.inl ⟨htr, (done_err_ev A core5 j5.pc (c := 5) (by simp [refusals]) ?_).of_eq
      (by simp [bhEv1])⟩
    rw [wvq, hw0]; unfold decBitList
    rw [if_pos ((Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ (by omega)).mpr htr)]; rfl
  have htr' : ¬ endAddr m a < stp.pos + scope m a :=
    (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ (by omega)).not.mpr htr
  obtain ⟨ub, sb, cb, jb⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i5816 (by rw [lo4]; simp [htr])
  have coreb := core4.ext sb cb (good_pev1 A 5816) (fun j _ => jb.regs j) (fun p _ => by rw [jb.mem])
  -- 5820: pos + scope
  obtain ⟨u5, s5, c5, r5⟩ := step_addr (ret := ret e) cb jb.pc (by decide) i5820 (by decide) (by decide)
  have x11_b : ub.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by
    rw [jb.regs, f4.regs, r3.other 11#5 (by decide), r2.other 11#5 (by decide)]; exact v11
  have x25_b : ub.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [jb.regs, f4.regs]; exact x25_3
  have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r5.val, x11_b, x25_b, ofNat_add]
  have core5 := coreb.ext s5 c5 (good_pev1 A 5820)
    (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  have k5 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h11 h12 h13 => by
      rw [r5.other j h12, jb.regs, f4.regs, r3.other j h12, r2.other j h13, r1.other j h11]
  have m5 : u5.mem = u.mem := by rw [r5.mem, jb.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  -- 5824: EMPTY_ENCODING
  by_cases h0 : scope m a = 0
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (ret := ret e) (d := 7136) c5 r5.pc (by decide) i5824 (by decide)
      (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25, h0])
    have core6 := core5.ext s6 c6 (good_pev1 A 5824) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
    refine Or.inr (Or.inl ⟨htr, h0, (done_err_ev A core6 j6.pc (c := 12) (by simp [refusals]) ?_).of_eq
      (by simp [bhEv1, bhEv2])⟩)
    rw [wvq, hw0]; unfold decBitList; rw [if_neg htr', if_pos h0]; rfl
  obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret e) c5 r5.pc (by decide) i5824
    (by rw [k5 _ (by decide) (by decide) (by decide), pr.x25]; exact (toNat_ne0 (BitVec.toNat_ofNat _ _)).mpr
          (by rw [Nat.mod_eq_of_lt (by omega)]; exact h0))
  have core6 := core5.ext s6 c6 (good_pev1 A 5824) (fun j _ => j6.regs j) (fun p _ => by rw [j6.mem])
  -- 5828: the last byte
  have x12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [j6.regs]; exact v12
  have eA : BitVec.ofNat 64 (stp.pos + scope m a) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (stp.pos + scope m a - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  obtain ⟨rdq, vq, gq⟩ := byte_rd he A c6 (x := stp.pos + scope m a - 1) (by omega) (by omega) 5828
  obtain ⟨u7, s7, c7, r7⟩ := step_ldurb (ret := ret e) c6 j6.pc (by decide) i5828 (by decide) (by decide)
    (by rw [x12, eA]; exact rdq)
  rw [x12, eA] at s7 r7
  have core7 := core6.ext s7 c7 gq (fun j hj => r7.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r7.mem])
  have v14 : u7.readReg64 (.gpr 14#5) =
      BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat := by
    rw [r7.val, vq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have blt := (byteAt m (stp.pos + scope m a - 1)).toNat_lt
  have bv : (u7.readReg .W32 (.gpr 14#5)).toNat = (byteAt m (stp.pos + scope m a - 1)).toNat :=
    w32_val u7 14#5 (by omega) v14 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have k7 : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h11 h12 h13 h14 => by rw [r7.other _ h14, j6.regs, k5 _ h11 h12 h13]
  have x11 : u7.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos := by
    rw [r7.other _ (by decide), j6.regs, r5.other 11#5 (by decide)]; exact x11_b
  have x12' : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) := by
    rw [r7.other _ (by decide)]; exact x12
  have m7 : u7.mem = u.mem := by rw [r7.mem, j6.mem, m5]
  -- 5832: the delimiter byte
  by_cases hl0 : (byteAt m (stp.pos + scope m a - 1)).toNat = 0
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_next (ret := ret e) c7 r7.pc (by decide) i5832
      (by apply BitVec.eq_of_toNat_eq; rw [bv, hl0]; rfl)
    have core8 := core7.ext s8 c8 (good_pev1 A 5832) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    obtain ⟨u9, s9, c9, r9⟩ := step_mov (ret := ret e) c8 j8.pc (by decide) i5836 (by decide) (by decide)
    have core9 := core8.ext s9 c9 (good_pev1 A 5836)
      (fun j hj => r9.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r9.mem])
    exact Or.inr (Or.inr (Or.inl ⟨htr, h0, hl0, u9, core9.of_eq (by simp [bhEv1, bhEv2, bhEv3]), r9.pc,
      by rw [r9.val, j8.regs, x11, Nat.add_zero], by rw [r9.other _ (by decide), j8.regs, x12']⟩))
  · obtain ⟨u8, s8, c8, j8⟩ := step_cbnz_taken (ret := ret e) (d := 5860) c7 r7.pc (by decide) i5832 (by decide)
      ((toNat_ne0 bv).mpr hl0)
    have core8 := core7.ext s8 c8 (good_pev1 A 5832) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    exact Or.inr (Or.inr (Or.inr ⟨htr, h0, hl0, u8, core8.of_eq (by simp [bhEv1, bhEv2, bhEv3]), j8.pc,
      ⟨by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x22,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x23,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x24,
        by rw [j8.regs, k7 _ (by decide) (by decide) (by decide) (by decide)]; exact pr.x25⟩,
      cur.mem_eq (by rw [j8.mem, m7]), by rw [j8.regs]; exact x11, by rw [j8.regs]; exact x12',
      by rw [j8.regs]; exact v14⟩))


end

end Ssz.ARM64.ssz_decode_value.Pub
