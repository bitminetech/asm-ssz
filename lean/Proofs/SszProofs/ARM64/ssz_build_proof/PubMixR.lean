import SszProofs.ARM64.ssz_build_proof.PubCallS3
import SszProofs.ARM64.ssz_build_proof.PubMixL
import SszProofs.ARM64.ssz_build_proof.MixR

/-!
`ssz_build_proof` public trace: the right mixin turn (2828 to 2876) with exact events
(`mix_right_x`, up to the BL, a copy of the first part of `mix_right`), the final B (`mixB_x`) and
the pair `Pr.mixRight`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of the right mixin turn up to the pass word test. -/
def mr0Tr (base : BitVec 64) (s : State) : List Event :=
  [pev base 2828 (S0 s), aev base 2832 (S0 s) false (S0 s + 0x98#64), pev base 2836 (S0 s)]

/-- The own events of the right mixin turn in pass 1 up to the BL. -/
def mr1Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  mr0Tr base s ++ [aev base 2840 (S0 s) true (S0 s + 0x80#64),
    aev base 2844 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 40),
    aev base 2848 (S0 s) true (S0 s + 0x88#64), pev base 2852 (S0 s), pev base 2856 (S0 s), pev base 2860 (S0 s),
    pev base 2864 (S0 s), pev base 2868 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The right mixin turn up to the call: the exact events and the state at the BL. -/
theorem mix_right_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 2828) :
    (dN m a - used - 1 ≠ 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g [pev e.base 2828 (S0 e.state)] ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 3212) ∨
      (dN m a - used - 1 = 0 ∧
        ((P = 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g (mr0Tr e.base e.state) ∧
            (∀ acc', Cr e m a P lv w i s (used + 1) acc' g) ∧ g.pc = e.base + BitVec.ofNat 64 3128 ∧ g.mem = t0.mem) ∨
          (P = 1 ∧ ∃ g, Seg e.base e.sha (ret e) u g (mr1Tr e.base e.state lv) ∧
            AtS e m a lv w i s used acc 0 (refL m a i s).depth t0 g ∧ g.pc = e.base + BitVec.ofNat 64 2872))) := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  have ud := h.ult
  have dl := dN_lt h0
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  by_cases ht : dN m a - used - 1 = 0
  swap
  · obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_taken (ret := ret e) (d := 3212) h.ctx pc (by decide) i2828 (by decide)
      (by rw [h.x9]; exact fun q => ht ((ofNat_eq0 (by omega)).mp q))
    exact Or.inl ⟨ht, u1, s1, c1, j1.pc⟩
  refine Or.inr ⟨ht, ?_⟩
  obtain ⟨u1, s1, c1, j1⟩ := hstep_cbnz_next (ret := ret e) h.ctx pc (by decide) i2828
    (by rw [h.x9, ht])
  have mx1 := h.step c1 (fun j _ => j1.regs j) j1.mem
  have hsp1 : u1.sp = S0 e.state := c1.sp
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ldr_sp (ret := ret e) c1 j1.pc (by decide) i2832 (by decide) (by decide)
    (by rw [hsp1]; exact al0 A) (by rw [hsp1]; exact (fperm A c1 (k := 152) (by omega)).1)
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 P := by
    rw [r2.val, hsp1, mx1.mem]; exact c0.pass
  rw [hsp1] at s2
  have mx2 := mx1.step c2 (fun j hj => r2.other j (mxne (by decide) (by decide) (by decide) j hj)) r2.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_taken (ret := ret e) (d := 3128) c2 r2.pc (by decide) i2836 (by decide)
      (by rw [v13])
    exact Or.inl ⟨rfl, u3, s1.trans (s2.trans s3), fun acc' => (mx2.step c3 (fun j _ => j3.regs j) j3.mem).cr0 he acc', j3.pc,
      (mx2.step c3 (fun j _ => j3.regs j) j3.mem).mem⟩
  obtain ⟨u3, s3, c3, j3⟩ := hstep_cbz_next (ret := ret e) c2 r2.pc (by decide) i2836 (by rw [v13]; decide)
  have mx3 := mx2.step c3 (fun j _ => j3.regs j) j3.mem
  have hsp3 : u3.sp = S0 e.state := c3.sp
  -- range lo := 0
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := hstep_str_sp (ret := ret e) c3 j3.pc (by decide) i2840
    (by rw [hsp3]; exact al0 A) (by rw [hsp3]; exact (fperm A c3 (k := 128) (by omega)).2)
    (by rw [hsp3]; exact fwall A (k := 128) (by omega) (by omega))
  rw [hsp3, xzr0] at m4
  rw [hsp3] at s4
  have x20 : u4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [g4, mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  have prot4 : ∀ p, Prot e m a 1 lv w used p → u4.mem.read8 p = t0.mem.read8 p := fun p hp => by
    rw [m4, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 128) (by omega) (by omega) hp), mx3.mem]
  -- the depth
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ldr (ret := ret e) c4 pc4 (by decide) i2844 (by decide) (by decide)
    (by rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
        exact (perm8 A c4 (scr_hi he (N := lv + 40) (by omega) (by omega))).1)
  have v14 : u5.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r5.val, x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, lv_read,
      u64At_same (m := fun p => t0.mem.read8 p) (sameBytes_of_agree (fun p hp => prot4 p (Or.inr (Or.inl (by
        unfold Ssz.Layout.Within at hp ⊢; omega)))) (by omega)), (lv_fields c0.st).2.2.1]
  rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at s5
  have hsp5 : u5.sp = S0 e.state := c5.sp
  -- range depth := depth
  obtain ⟨u6, s6, c6, pc6, m6, g6, sp6⟩ := hstep_str_sp (ret := ret e) c5 r5.pc (by decide) i2848
    (by rw [hsp5]; exact al0 A) (by rw [hsp5]; exact (fperm A c5 (k := 136) (by omega)).2)
    (by rw [hsp5]; exact fwall A (k := 136) (by omega) (by omega))
  rw [hsp5, v14] at m6
  rw [hsp5] at s6
  have prot6 : ∀ p, Prot e m a 1 lv w used p → u6.mem.read8 p = t0.mem.read8 p := fun p hp => by
    rw [m6, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp), r5.mem]
    exact prot4 p hp
  -- the arguments
  obtain ⟨u7, s7, c7, r7⟩ := hstep_mov (ret := ret e) c6 pc6 (by decide) i2852 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_mov (ret := ret e) c7 r7.pc (by decide) i2856 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_addi (ret := ret e) c8 r8.pc (by decide) i2860 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := hstep_mov (ret := ret e) c9 r9.pc (by decide) i2864 (by decide) (by decide)
  obtain ⟨u11, s11, c11, r11⟩ := hstep_mov (ret := ret e) c10 r10.pc (by decide) i2868 (by decide) (by decide)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  -- registers at the BL, from `u5`
  have rg11 : ∀ j : BitVec 5, 19 ≤ j.toNat → u11.readReg64 (.gpr j) = u5.readReg64 (.gpr j) := fun j h1 => by
    rw [r11.other j (ne _ (by decide) j h1), r10.other j (ne _ (by decide) j h1), r9.other j (ne _ (by decide) j h1),
      r8.other j (ne _ (by decide) j h1), r7.other j (ne _ (by decide) j h1), g6]
  have rg5 : ∀ j : BitVec 5, (j = 12#5 ∨ 19 ≤ j.toNat) → u5.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := by
    intro j hj
    rw [r5.other j (by rintro rfl; rcases hj with q | q <;> revert q <;> decide), g4]
  have mem11 : u11.mem = u6.mem := by rw [r11.mem, r10.mem, r9.mem, r8.mem, r7.mem]
  have hsp11 : u11.sp = S0 e.state := c11.sp
  have at11 : AtS e m a lv w i s used acc 0 (refL m a i s).depth t0 u11 := {
    cr := c0
    ctx := c11
    rg := fun j h1 h2 h3 => by rw [rg11 j h1, rg5 j (Or.inr h1), mx3.rg j h1 h2 h3]
    x27 := by rw [rg11 27#5 (by decide), rg5 27#5 (Or.inr (by decide)), mx3.x27]
    x0 := by
      rw [r11.other 0#5 (by decide), r10.other 0#5 (by decide), r9.other 0#5 (by decide), r8.other 0#5 (by decide),
        r7.val, g6, rg5 19#5 (Or.inr (by decide)), mx3.rg 19#5 (by decide) (by decide) (by decide), c0.x19]
    x1 := by
      rw [r11.other 1#5 (by decide), r10.other 1#5 (by decide), r9.other 1#5 (by decide), r8.val,
        r7.other 20#5 (by decide), g6, rg5 20#5 (Or.inr (by decide)), mx3.rg 20#5 (by decide) (by decide) (by decide),
        c0.x20]
    x2 := by
      rw [r11.other 2#5 (by decide), r10.other 2#5 (by decide), r9.val,
        show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
      show u8.sp + _ = _
      rw [c8.sp]
    x3 := by
      rw [r11.other 3#5 (by decide), r10.val, r9.other 28#5 (by decide), r8.other 28#5 (by decide),
        r7.other 28#5 (by decide), g6, rg5 28#5 (Or.inr (by decide)), mx3.rg 28#5 (by decide) (by decide) (by decide),
        c0.x28]
    x4 := by
      rw [r11.val, r10.other 12#5 (by decide), r9.other 12#5 (by decide), r8.other 12#5 (by decide),
        r7.other 12#5 (by decide), g6, rg5 12#5 (Or.inl rfl), mx3.x12]
    mem := fun p hp => by rw [mem11]; exact prot6 p hp
    loW := by
      rw [mem11, m6, read64_write64_sep _ _ _ _ (by
        have e1 := S0_add A (k := 136) (by omega)
        have e2 := S0_add A (k := 128) (by omega)
        apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;>
          (have := e.state.sp.isLt; omega)), r5.mem, m4]
      show (u3.mem.write64 (S0 e.state + 0x80#64) 0#64).read64 (S0 e.state + BitVec.ofNat 64 128) = _
      exact read64_write64_same _ _ _
    dpW := by rw [mem11, m6]; exact read64_write64_same _ _ _
    lof := by decide
    dpLe := le_refl _
    loAl := Nat.zero_mod _
    ult := ud }
  have t6 : Seg e.base e.sha (ret e) u u6 [pev e.base 2828 (S0 e.state), aev e.base 2832 (S0 e.state) false (S0 e.state + 0x98#64),
      pev e.base 2836 (S0 e.state), aev e.base 2840 (S0 e.state) true (S0 e.state + 0x80#64),
      aev e.base 2844 (S0 e.state) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 40),
      aev e.base 2848 (S0 e.state) true (S0 e.state + 0x88#64)] :=
    s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have t11 : Seg e.base e.sha (ret e) u6 u11 [pev e.base 2852 (S0 e.state), pev e.base 2856 (S0 e.state), pev e.base 2860 (S0 e.state),
    pev e.base 2864 (S0 e.state), pev e.base 2868 (S0 e.state)] :=
    s7.trans (s8.trans (s9.trans (s10.trans s11)))
  exact Or.inr ⟨rfl, u11, t6.trans t11, at11, r11.pc⟩

/-- The final B of the right mixin turn. -/
theorem mixB_x (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {g : State} (c : Cr e m a P lv w i s used acc g)
    (pc : g.pc = e.base + BitVec.ofNat 64 2876) :
    ∃ g2, Seg e.base e.sha (ret e) g g2 [pev e.base 2876 (S0 e.state)] ∧ Cr e m a P lv w i s used acc g2 ∧
      g2.pc = e.base + BitVec.ofNat 64 3128 ∧ g2.mem = g.mem := by
  obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 3128) c.ctx pc (by decide) i2876 (by decide)
  exact ⟨g2, sg2, Cr.jump he A c cg2 jg2, jg2.pc, jg2.mem⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The right mixin turn of both runs. -/
theorem Pr.mixRight (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : Mx e₁ m₁ a P lv w i s used acc₁ t₁ u₁) (h₂ : Mx e₂ m₂ a P lv w i s used acc₂ t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 2828) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 2828)
    (lv₀ : LvAll lv t₁ t₂) :
    (dN m₁ a - used - 1 ≠ 0 ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧
        Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 3212 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 3212) ∨
      (dN m₁ a - used - 1 = 0 ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [sibRoot m₁ a i s 0 (refL m₁ a i s).depth]) g₁ ∧
        Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [sibRoot m₁ a i s 0 (refL m₁ a i s).depth]) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 3128 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 3128 ∧ LvAll lv g₁ g₂) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have L0 : mr0Tr e₂.base e₂.state = mr0Tr e₁.base e₁.state := by unfold mr0Tr; rw [V.base, V.S0]
  have L1 : mr1Tr e₂.base e₂.state lv = mr1Tr e₁.base e₁.state lv := by
    unfold mr1Tr; rw [L0, V.base, V.S0]
  have res₁ := mix_right_x pr.he₁ pr.A₁ big₁ h0 h₁ pc₁
  have res₂ := mix_right_x pr.he₂ pr.A₂ big₂ h0₂ h₂ pc₂
  rw [dd] at res₂
  rcases res₁ with ⟨hne₁, g₁, q₁, c₁, p₁⟩ | ⟨ht₁, r₁⟩
  · rcases res₂ with ⟨hne₂, g₂, q₂, c₂, p₂⟩ | ⟨ht₂, r₂⟩
    · have L : [pev e₂.base 2828 (S0 e₂.state)] = [pev e₁.base 2828 (S0 e₁.state)] := by rw [V.base, V.S0]
      rw [L] at q₂
      exact Or.inl ⟨hne₁, g₁, g₂, Two.of_eq q₁ q₂, c₁, c₂, p₁, p₂⟩
    · exact absurd ht₂ hne₁
  · rcases res₂ with ⟨hne₂, g₂, q₂, c₂, p₂⟩ | ⟨ht₂, r₂⟩
    · exact absurd ht₁ hne₂
    refine Or.inr ⟨ht₁, ?_⟩
    rcases r₁ with ⟨hP₁, g₁, q₁, c₁, p₁, m₁'⟩ | ⟨hP₁, g₁, q₁, at₁, p₁⟩ <;>
      rcases r₂ with ⟨hP₂, g₂, q₂, c₂, p₂, m₂'⟩ | ⟨hP₂, g₂, q₂, at₂, p₂⟩
    · subst hP₁
      rw [L0] at q₂
      refine ⟨g₁, g₂, Two.of_eq q₁ q₂, c₁ _, c₂ _, p₁, p₂, fun k hk => ?_⟩
      rw [m₁', m₂']
      exact lv₀ k hk
    · omega
    · omega
    · subst hP₁
      rw [L1] at q₂
      rw [refL_two SA] at at₂
      obtain ⟨f₁, f₂, tw, C₁, C₂, fp₁, fp₂, lvf, -, -⟩ := Pr.callSub pr big₁ big₂ (j := 2872) (by decide) i2872 (by decide)
        SA at₁ at₂ p₁ p₂ lv₀
      obtain ⟨k₁, s₁, D₁, d₁, e₁'⟩ := mixB_x pr.he₁ pr.A₁ C₁ fp₁
      obtain ⟨k₂, s₂, D₂, d₂, e₂'⟩ := mixB_x pr.he₂ pr.A₂ C₂ fp₂
      have L2 : [pev e₂.base 2876 (S0 e₂.state)] = [pev e₁.base 2876 (S0 e₁.state)] := by rw [V.base, V.S0]
      rw [L2] at s₂
      refine ⟨k₁, k₂, (Two.of_eq q₁ q₂).trans (tw.trans (Two.of_eq s₁ s₂)), D₁, D₂, d₁, d₂, fun k hk => ?_⟩
      rw [e₁', e₂']
      exact lvf k hk

end

end Ssz.ARM64.ssz_build_proof
