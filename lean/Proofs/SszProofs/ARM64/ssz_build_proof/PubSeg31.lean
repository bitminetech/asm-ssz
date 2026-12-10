import SszProofs.ARM64.ssz_build_proof.PubRun
import SszProofs.ARM64.ssz_build_proof.L31

/-!
`ssz_build_proof` public trace: label 31 with exact events (`seg31_x`, a copy of `seg31`) and
its pair `Pr.seg31`.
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

/-- Label 31, `t` = 0: the subtraction and the taken branch to label 70. -/
def s31a (base : BitVec 64) (s : State) : List Event := [pev base 3636 (S0 s), pev base 3640 (S0 s)]

/-- Label 31, `t` ≠ 0: also the load of the level's `mixin` and its branch. -/
def s31b (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  [pev base 3636 (S0 s), pev base 3640 (S0 s), aev base 3644 (S0 s) false (BitVec.ofNat 64 lv + 48#64),
   pev base 3648 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 31: `t` = 0 ends the pass; else the mixin turn or the tree. -/
theorem seg31_x (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t : State} (h : At31 e m a P lv w i s used acc t) :
    (used = dN m a ∧ ∃ u, Seg e.base e.sha (ret e) t u (s31a e.base e.state) ∧ Cr e m a P lv w i s used acc u ∧
        u.pc = e.base + BitVec.ofNat 64 4364 ∧ u.mem = t.mem) ∨
      (used < dN m a ∧ (refL m a i s).mixin = 0 ∧ ∃ u, Seg e.base e.sha (ret e) t u (s31b e.base e.state lv) ∧
        Cr e m a P lv w i s used acc u ∧ u.pc = e.base + BitVec.ofNat 64 3808 ∧ u.mem = t.mem) ∨
      (used < dN m a ∧ (refL m a i s).mixin ≠ 0 ∧ ∃ u, Seg e.base e.sha (ret e) t u (s31b e.base e.state lv) ∧
        Cr e m a P lv w i s used acc u ∧
        u.pc = e.base + BitVec.ofNat 64 3652 ∧ u.mem = t.mem ∧ u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) ∧
        u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin) := by
  have c := h.cr
  have dl := dN_lt h0
  have ul := c.usedLe
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx h.pc (by decide) i3636 (by decide) (by decide)
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have x9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  by_cases hu : used = dN m a
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4364) c1 r1.pc (by decide) i3640 (by decide)
      (by rw [x9, hu, Nat.sub_self])
    exact Or.inl ⟨hu, u2, s1.trans s2, Cr.jump he A cr1 c2 j2, j2.pc, j2.mem.trans r1.mem⟩
  have hlt : used < dN m a := by omega
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i3640
    (by rw [x9]; exact fun h => absurd ((ofNat_eq0 (by omega)).mp h) (by omega))
  have cr2 := Cr.jump he A cr1 c2 j2
  have x20 : u2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr2.x20
  obtain ⟨pr, okr⟩ := lv_perm he A cr2 (k := 48) (by omega)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2 j2.pc (by decide) i3644 (by decide) (by decide)
    (by rw [x20, ofNat_add64]; exact pr)
  rw [x20, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl] at s3 r3
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin := by
    rw [r3.val, lv_read, (lv_fields cr2.st).2.2.2.1]
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields cr2.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  by_cases hm : (refL m a i s).mixin = 0
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_cbz_taken (ret := ret e) (d := 3808) c3 r3.pc (by decide) i3648 (by decide)
      (by rw [x10, hm])
    exact Or.inr (Or.inl ⟨hlt, hm, u4, s1.trans (s2.trans (s3.trans s4)), Cr.jump he A cr3 c4 j4, j4.pc, by rw [j4.mem, r3.mem, j2.mem, r1.mem]⟩)
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_cbz_next (ret := ret e) c3 r3.pc (by decide) i3648
      (by rw [x10]; exact fun h => hm ((ofNat_eq0 ml).mp h))
    refine Or.inr (Or.inr ⟨hlt, hm, u4, s1.trans (s2.trans (s3.trans s4)), Cr.jump he A cr3 c4 j4, j4.pc, by rw [j4.mem, r3.mem, j2.mem, r1.mem], ?_⟩)
    exact ⟨by rw [j4.regs, r3.other 9#5 (by decide), j2.regs, x9], by rw [j4.regs, x10]⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem refL_two {i : Nat} {s : SlotRef} (SA : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s) :
    refL m₂ a i s = refL m₁ a i s :=
  Ssz.Proofs.Reference.Frame.valueLevel_frame SA

/-- Label 31 of both runs. -/
theorem Pr.seg31 (pr : Pr e₁ e₂ m₁ m₂ a) (h0 : index m₁ a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ : State} (SA : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : At31 e₁ m₁ a P lv w i s used acc₁ t₁) (h₂ : At31 e₂ m₂ a P lv w i s used acc₂ t₂) (lv₀ : LvAll lv t₁ t₂) :
    (used = dN m₁ a ∧ ∃ u₁ u₂, Two e₁ e₂ t₁ u₁ t₂ u₂ ∧ Cr e₁ m₁ a P lv w i s used acc₁ u₁ ∧
        Cr e₂ m₂ a P lv w i s used acc₂ u₂ ∧ u₁.pc = e₁.base + BitVec.ofNat 64 4364 ∧
        u₂.pc = e₂.base + BitVec.ofNat 64 4364) ∨
      (used < dN m₁ a ∧ (refL m₁ a i s).mixin = 0 ∧ ∃ u₁ u₂, Two e₁ e₂ t₁ u₁ t₂ u₂ ∧
        Cr e₁ m₁ a P lv w i s used acc₁ u₁ ∧ Cr e₂ m₂ a P lv w i s used acc₂ u₂ ∧
        u₁.pc = e₁.base + BitVec.ofNat 64 3808 ∧ u₂.pc = e₂.base + BitVec.ofNat 64 3808 ∧ LvAll lv u₁ u₂) ∨
      (used < dN m₁ a ∧ (refL m₁ a i s).mixin ≠ 0 ∧ ∃ u₁ u₂, Two e₁ e₂ t₁ u₁ t₂ u₂ ∧
        Cr e₁ m₁ a P lv w i s used acc₁ u₁ ∧ Cr e₂ m₂ a P lv w i s used acc₂ u₂ ∧
        u₁.pc = e₁.base + BitVec.ofNat 64 3652 ∧ u₂.pc = e₂.base + BitVec.ofNat 64 3652 ∧
        u₁.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m₁ a - used) ∧
        u₂.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m₁ a - used) ∧
        u₁.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m₁ a i s).mixin ∧
        u₂.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m₁ a i s).mixin ∧ LvAll lv u₁ u₂) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have rr := refL_two SA
  have La : s31a e₂.base e₂.state = s31a e₁.base e₁.state := by unfold s31a; rw [V.base, V.S0]
  have Lb : s31b e₂.base e₂.state lv = s31b e₁.base e₁.state lv := by unfold s31b; rw [V.base, V.S0]
  rcases seg31_x pr.he₁ pr.A₁ h0 h₁ with ⟨hu, u₁, q₁, c₁, p₁, m₁'⟩ | ⟨hlt, hm, u₁, q₁, c₁, p₁, m₁'⟩ |
      ⟨hlt, hm, u₁, q₁, c₁, p₁, m₁', x₁, y₁⟩
  · rcases seg31_x pr.he₂ pr.A₂ h0₂ h₂ with ⟨hu', u₂, q₂, c₂, p₂, m₂'⟩ | ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂'⟩ |
        ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂', x₂, y₂⟩
    · rw [La] at q₂
      exact Or.inl ⟨hu, u₁, u₂, Two.of_eq q₁ q₂, c₁, c₂, p₁, p₂⟩
    · exfalso; omega
    · exfalso; omega
  · rcases seg31_x pr.he₂ pr.A₂ h0₂ h₂ with ⟨hu', u₂, q₂, c₂, p₂, m₂'⟩ | ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂'⟩ |
        ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂', x₂, y₂⟩
    · exfalso; omega
    · rw [Lb] at q₂
      exact Or.inr (Or.inl ⟨hlt, hm, u₁, u₂, Two.of_eq q₁ q₂, c₁, c₂, p₁, p₂, fun k hk => by rw [m₁', m₂']; exact lv₀ k hk⟩)
    · exfalso; apply hm'; rw [rr]; exact hm
  · rcases seg31_x pr.he₂ pr.A₂ h0₂ h₂ with ⟨hu', u₂, q₂, c₂, p₂, m₂'⟩ | ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂'⟩ |
        ⟨hlt', hm', u₂, q₂, c₂, p₂, m₂', x₂, y₂⟩
    · exfalso; omega
    · exfalso; apply hm; rw [← rr]; exact hm'
    · rw [Lb] at q₂
      rw [dd] at x₂
      rw [refL_two SA] at y₂
      exact Or.inr (Or.inr ⟨hlt, hm, u₁, u₂, Two.of_eq q₁ q₂, c₁, c₂, p₁, p₂, x₁, x₂, y₁, y₂, fun k hk => by rw [m₁', m₂']; exact lv₀ k hk⟩)

end

end Ssz.ARM64.ssz_build_proof
