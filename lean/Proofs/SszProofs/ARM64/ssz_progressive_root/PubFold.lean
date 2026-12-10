import SszProofs.ARM64.ssz_progressive_root.PubIter

/-!
The second loop of `ssz_progressive_root` in both runs (`fold_loop_two`): the turns of
`iter_two`, the test `cmp x22, x25` and the step down, whose events are functions of the base and SP.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

/-- The test stops the loop. -/
theorem after_stop {s1 g : State}
    (so : SOut e m a s1) {lo' d' : Nat} {acc : ByteArray} (F : FS e m a s1 g 2088 lo' d' acc)
    (hdle : d' ≤ dp m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) g u (itC e.base (S0 e.state)) ∧
      FS e m a s1 u 2124 lo' d' acc ∧ u.mem = g.mem := by
  have R := regs_of so F.ctx
  have hd0 := dpv_lt m a
  have hd' : d' < 2 ^ 64 := by omega
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) F.ctx F.pc (by decide) i2088
  rw [F.x22, R.x25] at r1
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2124) c1' r1.pc (by decide)
    i2092 (by decide) (by
      rw [r1.pstate, ls_ofNat hd' hd0]; simpa using hdle)
  have hmem : u2.mem = g.mem := by rw [j2.mem, r1.mem]
  refine ⟨u2, ?_, ⟨c2, j2.pc, c2.sp.trans so.sp, ?_, ?_, ⟨by rw [hmem]; exact F.inv.walk, by rw [hmem]; exact F.inv.wsz⟩,
    by rw [hmem]; exact F.out⟩, hmem⟩
  · have h := s1'.trans s2
    rw [so.sp] at h
    simpa only [itC, List.singleton_append, List.cons_append, Nat.reduceAdd, List.nil_append] using h
  · rw [j2.regs, r1.regs, F.x21]
  · rw [j2.regs, r1.regs, F.x22]

/-- The test continues the loop one level down. -/
theorem after_go {s1 g : State} (so : SOut e m a s1) {j : Nat} {acc : ByteArray}
    (F : FS e m a s1 g 2088 (spineLo (j + 1)) (2 * (j + 1)) acc) (hdgt : ¬(2 * (j + 1) ≤ dp m a)) (hj : j + 1 ≤ 32) (hlt : spineLo (j + 1) < cnt m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) g u (itC e.base (S0 e.state) ++ itD e.base (S0 e.state)) ∧
      FS e m a s1 u 2036 (spineLo j) (2 * j) acc ∧ u.mem = g.mem := by
  have R := regs_of so F.ctx
  have hd0 := dpv_lt m a
  have hsl := spineLo_succ j
  have hc := cnt_lt m a
  have h4 : 0 < 4 ^ j := Nat.pow_pos (by omega)
  have hd64 : 2 * (j + 1) < 2 ^ 64 := by
    have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    omega
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) F.ctx F.pc (by decide) i2088
  rw [F.x22, R.x25] at r1
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i2092
    (by rw [r1.pstate, ls_ofNat hd64 hd0]; simpa using hdgt)
  obtain ⟨u3, s3, c3, r3⟩ := step_subi (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i2096 (by decide)
    (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i2100 (by decide)
    (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_lslv (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i2104 (by decide)
    (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_subr (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i2108 (by decide)
    (by decide)
  obtain ⟨u7, s7, c7, j7⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 2036) c6 r6.pc (by decide) i2112
    (by decide)
  have x22n : u3.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (2 * j) := by
    rw [r3.val, j2.regs, r1.regs, F.x22, e2, sub_ofNat hd64 (by omega), show 2 * (j + 1) - 2 = 2 * j by omega]
  have x9n : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 ^ j) := by
    rw [r5.val, r4.val, r4.other _ (by decide), x22n, toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega : 2 * j < 64), one_shl (by omega), ← two_pow_two_mul]
  have x21n : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (spineLo j) := by
    rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), j2.regs, r1.regs, F.x21,
      x9n, sub_ofNat (by omega) (by omega)]
    congr 1
    omega
  have hmem7 : u7.mem = g.mem := by
    rw [j7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, r1.mem]
  refine ⟨u7, ?_, ⟨c7, j7.pc, c7.sp.trans so.sp, by rw [j7.regs, x21n], by
    rw [j7.regs, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), x22n],
    ⟨by rw [hmem7]; exact F.inv.walk, by rw [hmem7]; exact F.inv.wsz⟩, by rw [hmem7]; exact F.out⟩, hmem7⟩
  · have h := s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
    rw [so.sp] at h
    simpa only [itC, itD, List.singleton_append, List.cons_append, Nat.reduceAdd, List.nil_append,
      List.append_assoc] using h

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : ProgressiveRoot.Args}

theorem fold_loop_two (P : P2 e₁ e₂ m₁ m₂ a)
    (ihP : ∀ m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree <
        measure4 (ProgressiveRoot.D m₁ a) a.node .progressive → PubS m' a')
    {s1₁ s1₂ : State}
    (c1₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) s1₁)
    (c1₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) s1₂)
    (so₁ : SOut e₁ m₁ a s1₁) (so₂ : SOut e₂ m₂ a s1₂) {k : Nat} (hk : dp m₁ a = 2 * k) :
    ∀ n mm lo' d' acc₁ acc₂ t₁ t₂, mm - k = n → k ≤ mm → mm ≤ 32 → d' = 2 * mm → lo' = spineLo mm →
      lo' < cnt m₁ a → FS e₁ m₁ a s1₁ t₁ 2036 lo' d' acc₁ → FS e₂ m₂ a s1₂ t₂ 2036 lo' d' acc₂ →
      LvE a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p) →
      ∃ (u₁ u₂ : State) (evs₁ evs₂ : List Event) (b₁ b₂ : ByteArray),
        Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ u₁ evs₁ ∧
        Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ u₂ evs₂ ∧
        FS e₁ m₁ a s1₁ u₁ 2124 (spineLo k) (2 * k) b₁ ∧ FS e₂ m₂ a s1₂ u₂ 2124 (spineLo k) (2 * k) b₂ ∧
        SameEv e₁.sha evs₁ evs₂ ∧ LvE a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) := by
  intro n
  induction n with
  | zero =>
    intro mm lo' d' acc₁ acc₂ t₁ t₂ hn hkm hm32 hd hlo hlt S₁ S₂ lv
    have hmk : mm = k := by omega
    subst hmk
    obtain ⟨g₁, g₂, evs₁, evs₂, sg₁, sg₂, F₁, F₂, se, lvG⟩ :=
      iter_two P ihP c1₁ c1₂ so₁ so₂ S₁ S₂ ⟨mm, hm32, hd, hlo⟩ hlt lv
    have hdle₁ : d' ≤ dp m₁ a := by omega
    have hdle₂ : d' ≤ dp m₂ a := by rw [P.dp]; exact hdle₁
    obtain ⟨u₁, st₁, G₁, hm₁⟩ := after_stop so₁ F₁ hdle₁
    obtain ⟨u₂, st₂, G₂, hm₂⟩ := after_stop so₂ F₂ hdle₂
    subst hd hlo
    refine ⟨u₁, u₂, _, _, _, _, sg₁.trans st₁, sg₂.trans st₂, G₁, G₂, SameEv.append se (SameEv.of_eq ?_), ?_⟩
    · simp only [itC]; rw [P.S0, P.hb]
    · rw [hm₁, hm₂]; exact lvG
  | succ n ihn =>
    intro mm lo' d' acc₁ acc₂ t₁ t₂ hn hkm hm32 hd hlo hlt S₁ S₂ lv
    obtain ⟨j, rfl⟩ : ∃ j, mm = j + 1 := ⟨mm - 1, by omega⟩
    subst hd hlo
    have hsl := spineLo_succ j
    have h4 : 0 < 4 ^ j := Nat.pow_pos (by omega)
    have hlt'' : spineLo j < cnt m₁ a := by omega
    obtain ⟨g₁, g₂, evs₁, evs₂, sg₁, sg₂, F₁, F₂, se, lvG⟩ :=
      iter_two P ihP c1₁ c1₂ so₁ so₂ S₁ S₂ ⟨j + 1, hm32, rfl, rfl⟩ hlt lv
    have hdgt₁ : ¬(2 * (j + 1) ≤ dp m₁ a) := by omega
    have hdgt₂ : ¬(2 * (j + 1) ≤ dp m₂ a) := by rw [P.dp]; exact hdgt₁
    obtain ⟨u₁, st₁, G₁, hm₁⟩ := after_go so₁ F₁ hdgt₁ hm32 hlt
    obtain ⟨u₂, st₂, G₂, hm₂⟩ := after_go so₂ F₂ hdgt₂ hm32 (by rw [P.cnt]; exact hlt)
    obtain ⟨w₁, w₂, evsR₁, evsR₂, b₁, b₂, sgR₁, sgR₂, FR₁, FR₂, seR, lvR⟩ :=
      ihn j (spineLo j) (2 * j) _ _ u₁ u₂ (by omega) (by omega) (by omega) rfl rfl hlt'' G₁ G₂
        (by rw [hm₁, hm₂]; exact lvG)
    refine ⟨w₁, w₂, _, _, b₁, b₂, sg₁.trans (st₁.trans sgR₁), sg₂.trans (st₂.trans sgR₂), FR₁, FR₂,
      SameEv.append se (SameEv.append (SameEv.of_eq ?_) seR), lvR⟩
    simp only [itC, itD]; rw [P.S0, P.hb]

end

end Ssz.ARM64.ssz_progressive_root
