import SszProofs.ARM64.ssz_build_proof.PubTreeG
import SszProofs.ARM64.ssz_build_proof.SpineHead

/-!
`ssz_build_proof` public trace: the head of a spine turn (label 41, 4132 to 4172) with exact events
(`spine_head_x`, a copy of `spine_head`) and its pair `Pr.spineHead`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- No bits left. -/
def sh0Tr (base : BitVec 64) (s : State) : List Event := [pev base 4132 (S0 s), pev base 4136 (S0 s)]

/-- The count test. -/
def sh1Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  sh0Tr base s ++ [aev base 4140 (S0 s) false (S0 s + BitVec.ofNat 64 192),
    aev base 4144 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 8), pev base 4148 (S0 s), pev base 4152 (S0 s)]

/-- The bit test. -/
def sh2Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  sh1Tr base s lv ++ [pev base 4156 (S0 s), pev base 4160 (S0 s), pev base 4164 (S0 s),
    aev base 4168 (S0 s) false (S0 s + BitVec.ofNat 64 200), pev base 4172 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The head of a spine turn with exact events. -/
theorem spine_head_x (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : State} (h : SpIn e m a P lv w i s used acc lw lo d u) :
    (used = dN m a ∧ ∃ g, Seg e.base e.sha (ret e) u g (sh0Tr e.base e.state) ∧ Cr e m a P lv w i s used acc g ∧
        g.pc = e.base + BitVec.ofNat 64 4364) ∨
      (used < dN m a ∧ (refL m a i s).count ≤ lw ∧ ∃ g, Seg e.base e.sha (ret e) u g (sh1Tr e.base e.state lv) ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 4472) ∨
      (used < dN m a ∧ lw < (refL m a i s).count ∧ ∃ g, Seg e.base e.sha (ret e) u g (sh2Tr e.base e.state lv) ∧
        SpM e m a P lv w i s used acc lw lo d u g ∧
        ((Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1 ∧ g.pc = e.base + BitVec.ofNat 64 4272) ∨
          (Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 0 ∧ g.pc = e.base + BitVec.ofNat 64 4176)) ∧
        LvSame lv u g) := by
  have c := h.cr
  have dl := dN_lt h0
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have lo64 : lw < 2 ^ 64 := h.lf
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  -- X9 := D - used
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx h.pc (by decide) i4132 (by decide) (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  by_cases hz : used = dN m a
  · left
    obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4364) c1 r1.pc (by decide) i4136 (by decide)
      (by rw [v9, hz, Nat.sub_self])
    exact ⟨hz, u2, s1.trans s2, Cr.jump he A cr1 c2 j2, j2.pc⟩
  right
  have hlt : used < dN m a := by omega
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i4136
    (by rw [v9]; intro q; exact hz (by have := (ofNat_eq0 (by omega)).mp q; omega))
  have cr2 := Cr.jump he A cr1 c2 j2
  -- lo and the count
  obtain ⟨u3, p3, c3, r3⟩ := fload_x A c2 (k := 192) (by decide) i4140 rfl (by decide) (by decide) j2.pc (by omega)
  have m3 : u3.mem = u.mem := by rw [r3.mem, j2.mem, r1.mem]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by
    rw [r3.val, j2.mem, r1.mem, h.wLo]
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  have x20 : u3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr3.x20
  obtain ⟨pr8, okr8⟩ := lv_perm he A cr3 (k := 8) (by omega)
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ldr (ret := ret e) c3 r3.pc (by decide) i4144 (by decide) (by decide)
    (by rw [x20, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]; exact pr8)
  rw [x20, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] at s4 r4
  have cr4 := Cr.regOut he A cr3 c4 r4 (by decide)
  have v11 : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (refL m a i s).count := by
    rw [r4.val, lv_read, (lv_fields cr3.st).2.1]
  have clt : (refL m a i s).count < 2 ^ 64 := by
    rw [← (lv_fields cr3.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v10' : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by rw [r4.other 10#5 (by decide), v10]
  obtain ⟨u5, s5, c5, f5⟩ := hstep_cmp (ret := ret e) c4 r4.pc (by decide) i4148
  have cr5 := Cr.flag he A cr4 c5 f5
  by_cases hc : (refL m a i s).count ≤ lw
  · obtain ⟨u6, s6, c6, j6⟩ := hstep_bcond_taken (ret := ret e) (d := 4472) c5 f5.pc (by decide) i4152 (by decide)
      (by rw [f5.pstate, v10', v11, cs_iff _ _ lo64 clt]; exact decide_eq_true hc)
    exact Or.inl ⟨hlt, hc, u6, ((s1.trans s2).trans (p3.trans (s4.trans s5))).trans s6, c6, j6.pc⟩
  right
  have hlc : lw < (refL m a i s).count := by omega
  obtain ⟨u6, s6, c6, j6⟩ := hstep_bcond_next (ret := ret e) c5 f5.pc (by decide) i4152
    (by rw [f5.pstate, v10', v11, cs_iff _ _ lo64 clt]; exact decide_eq_false hc)
  have cr6 := Cr.jump he A cr5 c6 j6
  have m6 : u6.mem = u.mem := by rw [j6.mem, f5.mem, r4.mem, m3]
  -- the bit
  obtain ⟨u7, s7, c7, r7⟩ := hstep_subi (ret := ret e) c6 j6.pc (by decide) i4156 (by decide) (by decide)
  have v9a : u7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r7.val, j6.regs, f5.regs, r4.other 9#5 (by decide), r3.other 9#5 (by decide), j2.regs, v9,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u8, s8, c8, r8⟩ := hstep_lsrv (ret := ret e) c7 r7.pc (by decide) i4160 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_addi (ret := ret e) c8 r8.pc (by decide) i4164 (by decide) (by decide)
  have v27 : u9.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r9.val, r8.other 27#5 (by decide), r7.other 27#5 (by decide), j6.regs, f5.regs, r4.other 27#5 (by decide),
      r3.other 27#5 (by decide), j2.regs, r1.other 27#5 (by decide), c.x27,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have v12 : u9.readReg64 (.gpr 12#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r9.other 12#5 (by decide), r8.val, r7.other 24#5 (by decide), j6.regs, f5.regs, r4.other 24#5 (by decide),
      r3.other 24#5 (by decide), j2.regs, r1.other 24#5 (by decide), c.x24, v9a]
  have v10'' : u9.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by
    rw [r9.other 10#5 (by decide), r8.other 10#5 (by decide), r7.other 10#5 (by decide), j6.regs, f5.regs, v10']
  obtain ⟨u10, p10, c10, r10⟩ := fload_x A c9 (k := 200) (by decide) i4168 rfl (by decide) (by decide) r9.pc (by omega)
  have m9 : u9.mem = u.mem := by rw [r9.mem, r8.mem, r7.mem, m6]
  have v13 : u10.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by
    rw [r10.val, r9.mem, r8.mem, r7.mem, j6.mem, f5.mem, r4.mem, r3.mem, j2.mem, r1.mem, h.wD]
  have v10c : u10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lw := by rw [r10.other 10#5 (by decide), v10'']
  have v12c : u10.readReg64 (.gpr 12#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r10.other 12#5 (by decide), v12]
  have v27c : u10.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by rw [r10.other 27#5 (by decide), v27]
  have keep10 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2 h3
    rw [r10.other j (ne _ (by decide) j h1), r9.other j h3, r8.other j (ne _ (by decide) j h1),
      r7.other j (ne _ (by decide) j h1), j6.regs, f5.regs, r4.other j (ne _ (by decide) j h1),
      r3.other j (ne _ (by decide) j h1), j2.regs, r1.other j (ne _ (by decide) j h1)]
  have m10 : u10.mem = u.mem := by rw [r10.mem, m9]
  have sp : SpM e m a P lv w i s used acc lw lo d u u10 := ⟨c, c10, keep10, v27c, v10c, v13, m10, hlt, h.hd, h.lf, h.df, h.rel⟩
  have hb := idxBit_lt (index m a) (dN m a - used - 1)
  by_cases hbit : Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1
  · obtain ⟨u11, s11, c11, j11⟩ := hstep_tbnz_taken (ret := ret e) (d := 4272) c10 r10.pc (by decide) i4172 (by decide)
      (by rw [v12c]; exact (bit_idx he A (by omega)).mpr hbit)
    exact ⟨hlt, hlc, u11, ((((((s1.trans s2).trans (p3.trans (s4.trans s5))).trans s6).trans s7).trans (s8.trans s9)).trans p10).trans s11,
      sp.step c11 (fun j _ => j11.regs j) j11.mem, Or.inl ⟨hbit, j11.pc⟩, LvSame.of_mem (by rw [j11.mem, m10])⟩
  · obtain ⟨u11, s11, c11, j11⟩ := hstep_tbnz_next (ret := ret e) c10 r10.pc (by decide) i4172
      (by
        rw [v12c]
        cases q : (gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64)).getLsbD 0
        · rfl
        · exact absurd ((bit_idx he A (by omega)).mp q) hbit)
    exact ⟨hlt, hlc, u11, ((((((s1.trans s2).trans (p3.trans (s4.trans s5))).trans s6).trans s7).trans (s8.trans s9)).trans p10).trans s11,
      sp.step c11 (fun j _ => j11.regs j) j11.mem, Or.inr ⟨by omega, j11.pc⟩, LvSame.of_mem (by rw [j11.mem, m10])⟩


end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The head of a spine turn of both runs. -/
theorem Pr.spineHead (pr : Pr e₁ e₂ m₁ m₂ a) (h0 : index m₁ a ≠ 0)
    {P lv w i used lw lo d : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : SpIn e₁ m₁ a P lv w i s used acc₁ lw lo d u₁) (h₂ : SpIn e₂ m₂ a P lv w i s used acc₂ lw lo d u₂)
    (lv₀ : LvAll lv u₁ u₂) :
    (used = dN m₁ a ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ Cr e₁ m₁ a P lv w i s used acc₁ g₁ ∧
        Cr e₂ m₂ a P lv w i s used acc₂ g₂ ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4364 ∧
        g₂.pc = e₂.base + BitVec.ofNat 64 4364) ∨
      (used < dN m₁ a ∧ (refL m₁ a i s).count ≤ lw ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧ Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4472 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4472) ∨
      (used < dN m₁ a ∧ lw < (refL m₁ a i s).count ∧ ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
        SpM e₁ m₁ a P lv w i s used acc₁ lw lo d u₁ g₁ ∧ SpM e₂ m₂ a P lv w i s used acc₂ lw lo d u₂ g₂ ∧
        ((Ssz.Reference.idxBit (index m₁ a) (dN m₁ a - used - 1) = 1 ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4272 ∧
            g₂.pc = e₂.base + BitVec.ofNat 64 4272) ∨
          (Ssz.Reference.idxBit (index m₁ a) (dN m₁ a - used - 1) = 0 ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4176 ∧
            g₂.pc = e₂.base + BitVec.ofNat 64 4176)) ∧ LvAll lv g₁ g₂) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hr := refL_two SA
  have dd := dN_same pr
  have ii := index_same pr.he₁ pr.ag
  have L0 : sh0Tr e₂.base e₂.state = sh0Tr e₁.base e₁.state := by unfold sh0Tr; rw [V.base, V.S0]
  have L1 : sh1Tr e₂.base e₂.state lv = sh1Tr e₁.base e₁.state lv := by unfold sh1Tr; rw [L0, V.base, V.S0]
  have L2 : sh2Tr e₂.base e₂.state lv = sh2Tr e₁.base e₁.state lv := by unfold sh2Tr; rw [L1, V.base, V.S0]
  have hc : (refL m₂ a i s).count = (refL m₁ a i s).count := by rw [hr]
  rcases spine_head_x pr.he₁ pr.A₁ h0 h₁ with ⟨hu₁, g₁, q₁, C₁, p₁⟩ | ⟨hl₁, hc₁, g₁, q₁, C₁, p₁⟩ |
      ⟨hl₁, hc₁, g₁, q₁, M₁, b₁, l₁⟩ <;>
    rcases spine_head_x pr.he₂ pr.A₂ h0₂ h₂ with ⟨hu₂, g₂, q₂, C₂, p₂⟩ | ⟨hl₂, hc₂, g₂, q₂, C₂, p₂⟩ |
      ⟨hl₂, hc₂, g₂, q₂, M₂, b₂, l₂⟩
  · rw [L0] at q₂
    exact Or.inl ⟨hu₁, g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂⟩
  · omega
  · omega
  · omega
  · rw [L1] at q₂
    exact Or.inr (Or.inl ⟨hl₁, hc₁, g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂⟩)
  · omega
  · omega
  · omega
  · rw [L2] at q₂
    rw [ii, dd] at b₂
    refine Or.inr (Or.inr ⟨hl₁, hc₁, g₁, g₂, Two.of_eq q₁ q₂, M₁, M₂, ?_, lv₀.step l₁ l₂⟩)
    rcases b₁ with ⟨x₁, y₁⟩ | ⟨x₁, y₁⟩ <;> rcases b₂ with ⟨x₂, y₂⟩ | ⟨x₂, y₂⟩
    · exact Or.inl ⟨x₁, y₁, y₂⟩
    · omega
    · omega
    · exact Or.inr ⟨x₁, y₁, y₂⟩

end

end Ssz.ARM64.ssz_build_proof
