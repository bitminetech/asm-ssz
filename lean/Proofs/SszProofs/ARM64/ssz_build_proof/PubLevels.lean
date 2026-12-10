import SszProofs.ARM64.ssz_build_proof.PubRun
import SszProofs.ARM64.ssz_build_proof.PubSpine
import SszProofs.ARM64.ssz_build_proof.PubSeg31
import SszProofs.ARM64.ssz_build_proof.PubMixL2
import SszProofs.ARM64.ssz_build_proof.PubMixR2

/-!
`ssz_build_proof` public trace: the data part of a level (`data_head_x`, `Pr.data`), the level
loop of both runs (`Pr.levels`) and `publicTrace`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Contract.L0 Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The head of the data part of a spine level. -/
def dsTr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  [aev base 3808 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 40), pev base 3812 (S0 s), pev base 3816 (S0 s),
    aev base 4124 (S0 s) true (S0 s + BitVec.ofNat 64 192), aev base 4128 (S0 s) true (S0 s + BitVec.ofNat 64 200)]

/-- The head of the data part of a tree level. -/
def dtTr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  [aev base 3808 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 40), pev base 3812 (S0 s), pev base 3816 (S0 s),
    aev base 3820 (S0 s) true (S0 s + BitVec.ofNat 64 184), aev base 3824 (S0 s) true (S0 s + BitVec.ofNat 64 192)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The head of the data part of a level (label 35) with exact events. -/
theorem data_head_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 3808) :
    ((refL m a i s).depth = Ssz.Layout.depthSpine ∧ ∃ g, Seg e.base e.sha (ret e) u g (dsTr e.base e.state lv) ∧
      SpIn e m a P lv w i s used acc 0 0 0 g ∧ LvSame lv u g) ∨
    ((refL m a i s).depth ≠ Ssz.Layout.depthSpine ∧ ∃ g, Seg e.base e.sha (ret e) u g (dtTr e.base e.state lv) ∧
      Cr e m a P lv w i s used acc g ∧ g.pc = e.base + BitVec.ofNat 64 3828 ∧
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 (refL m a i s).depth ∧
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 0 ∧ LvSame lv u g) := by
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := c.x20
  obtain ⟨pr, okr⟩ := lv_perm he A c (k := 40) (by omega)
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr (ret := ret e) c.ctx pc (by decide) i3808 (by decide) (by decide)
    (by rw [x20, ofNat_add64]; exact pr)
  rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at s1 r1
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r1.val, lv_read, (lv_fields c.st).2.2.1]
  have dlt : (refL m a i s).depth < 2 ^ 64 := by
    rw [← (lv_fields c.st).2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u2, s2, c2, f2⟩ := hstep_cmpi (ret := ret e) c1 r1.pc (by decide) i3812
  have cr2 := Cr.flag he A cr1 c2 f2
  have m2 : u2.mem = u.mem := by rw [f2.mem, r1.mem]
  by_cases hdep : (refL m a i s).depth = Ssz.Layout.depthSpine
  · left
    refine ⟨hdep, ?_⟩
    obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_taken (ret := ret e) (d := 4124) c2 f2.pc (by decide) i3816 (by decide)
      (by rw [f2.pstate, v10, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
        eq_iff _ _ dlt (by decide)]; exact decide_eq_true hdep)
    have cr3 := Cr.jump he A cr2 c3 j3
    obtain ⟨u4, p4, cr4, pc4, m4, g4, lv4⟩ := fstore_x he A big cr3 (k := 192) (by decide) i4124 rfl j3.pc (by omega)
      (by omega) (by omega)
    obtain ⟨u5, p5, cr5, pc5, m5, g5, lv5⟩ := fstore_x he A big cr4 (k := 200) (by decide) i4128 rfl pc4 (by omega)
      (by omega) (by omega)
    rw [xzr0] at m4 m5
    refine ⟨u5, (((s1.trans s2).trans s3).trans p4).trans p5, ?_, ?_⟩
    · refine ⟨cr5, pc5, ?_, ?_, hdep, by omega, by omega, Or.inl ⟨rfl, 0, by omega, rfl, by simp [Ssz.Reference.spineLo]⟩⟩
      · rw [m5, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4, read64_write64_same]
      · rw [m5, read64_write64_same]
    · exact ((LvSame.of_mem (by rw [j3.mem, m2] : u3.mem = u.mem)).trans lv4).trans lv5
  · right
    refine ⟨hdep, ?_⟩
    obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_next (ret := ret e) c2 f2.pc (by decide) i3816
      (by rw [f2.pstate, v10, show ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 from rfl,
        eq_iff _ _ dlt (by decide)]; exact decide_eq_false hdep)
    have cr3 := Cr.jump he A cr2 c3 j3
    obtain ⟨u4, p4, cr4, pc4, m4, g4, lv4⟩ := fstore_x he A big cr3 (k := 184) (by decide) i3820 rfl j3.pc (by omega)
      (by omega) (by omega)
    obtain ⟨u5, p5, cr5, pc5, m5, g5, lv5⟩ := fstore_x he A big cr4 (k := 192) (by decide) i3824 rfl pc4 (by omega)
      (by omega) (by omega)
    rw [j3.regs, f2.regs, v10] at m4
    rw [xzr0] at m5
    refine ⟨u5, (((s1.trans s2).trans s3).trans p4).trans p5, cr5, pc5, ?_, ?_, ?_⟩
    · rw [m5, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4, read64_write64_same]
    · rw [m5, read64_write64_same]
    · exact ((LvSame.of_mem (by rw [j3.mem, m2] : u3.mem = u.mem)).trans lv4).trans lv5

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The data part of a level of both runs. -/
theorem Pr.data (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0) {P f : Nat}
    (IH : LevelsPair e₁ e₂ m₁ m₂ a P f) {lv w i used : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : State} (SA : SlotAgree m₁ m₂ a.type i s)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3808) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3808)
    (hlev : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1) (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂
      (Ssz.Reference.proofData (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dN m₁ a - used)) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hr := refL_two SA
  have D0 : dsTr e₂.base e₂.state lv = dsTr e₁.base e₁.state lv := by unfold dsTr; rw [V.base, V.S0]
  have D1 : dtTr e₂.base e₂.state lv = dtTr e₁.base e₁.state lv := by unfold dtTr; rw [V.base, V.S0]
  rw [Ssz.Reference.proofData]
  rcases data_head_x pr.he₁ pr.A₁ big₁ c₁ pc₁ with ⟨hd₁, g₁, q₁, n₁, l₁⟩ | ⟨hd₁, g₁, q₁, n₁, p₁, w₁, w₁', l₁⟩ <;>
  rcases data_head_x pr.he₂ pr.A₂ big₂ c₂ pc₂ with ⟨hd₂, g₂, q₂, n₂, l₂⟩ | ⟨hd₂, g₂, q₂, n₂, p₂, w₂, w₂', l₂⟩
  · rw [if_pos hd₁]
    rw [D0] at q₂
    obtain ⟨y₁, y₂, tw, out⟩ := pr.spine big₁ big₂ h0 IH (dN m₁ a - used) n₁ n₂ rfl hlev SA (lv₀.step l₁ l₂)
    exact ⟨y₁, y₂, (Two.of_eq q₁ q₂).trans tw, out⟩
  · exfalso; apply hd₂; rw [hr]; exact hd₁
  · exfalso; apply hd₁; rw [← hr]; exact hd₂
  · rw [if_neg hd₁]
    rw [D1] at q₂
    rw [hr] at w₂
    obtain ⟨y₁, y₂, tw, out⟩ := pr.tree big₁ big₂ h0 IH hlev SA n₁ n₂ p₁ p₂ w₁ w₁' w₂ w₂' (Or.inl ⟨rfl, rfl⟩)
      (lv₀.step l₁ l₂)
    exact ⟨y₁, y₂, (Two.of_eq q₁ q₂).trans tw, out⟩

/-- The level loop of both runs. -/
theorem Pr.levels (pr : Pr e₁ e₂ m₁ m₂ a) (P f : Nat) : LevelsPair e₁ e₂ m₁ m₂ a P f := by
  induction f with
  | zero =>
    intro lv w i s used acc₁ acc₂ t₁ t₂ big₁ big₂ h0 hf SA at₁ at₂ lv₀
    have := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos pr.he₁.1.1 at₁.cr.st.level
    omega
  | succ f ih =>
    intro lv w i s used acc₁ acc₂ t₁ t₂ big₁ big₂ h0 hf SA at₁ at₂ lv₀
    rw [Ssz.Reference.proofLevels]
    rcases pr.seg31 h0 SA at₁ at₂ lv₀ with ⟨done, u₁, u₂, head, c₁, c₂, pc₁, pc₂⟩ |
      ⟨more, hm, u₁, u₂, head, c₁, c₂, pc₁, pc₂, lu⟩ |
      ⟨more, hm, u₁, u₂, head, c₁, c₂, pc₁, pc₂, x₁, x₂, y₁, y₂, lu⟩
    · rw [if_pos (by omega)]
      rw [done] at c₁ c₂
      rw [← dN_same pr] at c₂
      exact ⟨u₁, u₂, head, ⟨_, _, _, _, by simpa only [List.append_nil] using c₁, pc₁⟩,
        ⟨_, _, _, _, by simpa only [List.append_nil] using c₂, pc₂⟩⟩
    · rw [if_neg (by omega), if_neg (fun h => h (by rw [hm]; rfl))]
      obtain ⟨g₁, g₂, data, out⟩ := pr.data big₁ big₂ h0 ih SA c₁ c₂ pc₁ pc₂ hf lu
      exact ⟨g₁, g₂, head.trans data, out⟩
    · rw [if_neg (by omega), if_pos (show (refL m₁ a i s).mixin ≠ mixinNone from hm)]
      obtain ⟨v₁, v₂, mix, mx₁, mx₂, branch⟩ := pr.mixHead h0 c₁ c₂ pc₁ pc₂ x₁ x₂ more (refL_two SA) y₁ y₂
      rcases branch with ⟨right, pc₁, pc₂⟩ | ⟨left, pc₁, pc₂⟩
      · rw [if_pos right]
        rcases pr.mixRight big₁ big₂ h0 SA mx₁ mx₂ pc₁ pc₂ lu with
          ⟨remain, g₁, g₂, tail, k₁, k₂, p₁, p₂⟩ | ⟨remain, g₁, g₂, tail, out₁, out₂, p₁, p₂, _⟩
        · rw [if_pos remain]
          exact ⟨g₁, g₂, head.trans (mix.trans tail), k₁, k₂, Or.inl ⟨rfl, p₁, p₂⟩⟩
        · rw [if_neg (not_not_intro remain)]
          have done : used + 1 = dN m₁ a := by omega
          rw [done] at out₁ out₂
          rw [← dN_same pr] at out₂
          exact ⟨g₁, g₂, head.trans (mix.trans tail), ⟨_, _, _, _, out₁, p₁⟩, ⟨_, _, _, _, out₂, p₂⟩⟩
      · rw [if_neg (by omega), show dN m₁ a - used - 1 = dN m₁ a - (used + 1) by omega]
        have lvv : LvAll lv v₁ v₂ := fun k hk => by rw [mx₁.mem, mx₂.mem]; exact lu k hk
        have hmx : P = 1 → (refL m₁ a i s).mixin = 1 ∨ (refL m₁ a i s).mixin = 2 := fun _ => by
          have : (refL m₁ a i s).mixin ≤ 2 :=
            (Ssz.Proofs.Reference.LevelWalk.valueLevel_mixin (descriptorAt m₁ a.type) m₁ i s).1
          omega
        obtain ⟨z₁, z₂, turn, cz₁, cz₂, p₁, p₂, lz⟩ := pr.mixLeft big₁ big₂ SA mx₁ mx₂ hmx pc₁ pc₂ lvv
        obtain ⟨g₁, g₂, data, out⟩ := pr.data big₁ big₂ h0 ih SA cz₁ cz₂ p₁ p₂ hf lz
        exact ⟨g₁, g₂, head.trans (mix.trans (turn.trans data)), OutPair.prepend out⟩

end

theorem publicTrace : spec.PublicTrace machineA :=
  publicTrace_of_levels fun pr => pr.levels

end Ssz.ARM64.ssz_build_proof
