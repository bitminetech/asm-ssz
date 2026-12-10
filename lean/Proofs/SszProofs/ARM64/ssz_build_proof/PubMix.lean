import SszProofs.ARM64.ssz_build_proof.PubSeg31
import SszProofs.ARM64.ssz_build_proof.Mix

/-!
`ssz_build_proof` public trace: the head of the mixin turn (3652 to 3676) with exact events
(`mix_head_x`, a copy of `mix_head`) and its pair `Pr.mixHead`.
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

/-- The own events of the mixin turn's head. -/
def mixHeadTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 3652 (S0 s), pev base 3656 (S0 s), pev base 3660 (S0 s), pev base 3664 (S0 s), pev base 3668 (S0 s),
    pev base 3672 (S0 s), pev base 3676 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `mix_head` with its exact events `mixHeadTr`. -/
theorem mix_head_x (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used : Nat} {acc : List ByteArray} {u : State} (c : Cr e m a P lv w i s used acc u)
    (pc : u.pc = e.base + BitVec.ofNat 64 3652) (x9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used))
    (hlt : used < dN m a) (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin) :
    ∃ g, Seg e.base e.sha (ret e) u g (mixHeadTr e.base e.state) ∧ Mx e m a P lv w i s used acc u g ∧
      ((Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1 ∧ g.pc = e.base + BitVec.ofNat 64 3736) ∨
        (Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 0 ∧ g.pc = e.base + BitVec.ofNat 64 3680)) := by
  have dl := dN_lt h0
  have bf := br_fit he
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subi (ret := ret e) c.ctx pc (by decide) i3652 (by decide) (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r1.val, x9, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u2, s2, c2, r2⟩ := hstep_lsrv (ret := ret e) c1 r1.pc (by decide) i3656 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_addi (ret := ret e) c2 r2.pc (by decide) i3660 (by decide) (by decide)
  have v27 : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r3.val, r2.other 27#5 (by decide), r1.other 27#5 (by decide), c.x27,
      show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_subr (ret := ret e) c3 r3.pc (by decide) i3664 (by decide) (by decide)
  have v12a : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used + 1)) := by
    rw [r4.val, v27, r3.other 26#5 (by decide), r2.other 26#5 (by decide), r1.other 26#5 (by decide), c.x26,
      dW_val he A h0, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u5, s5, c5, r5⟩ := hstep_addl (ret := ret e) c4 r4.pc (by decide) i3668 (by decide) (by decide) (by decide)
  have v12b : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used + 1))) := by
    rw [r5.val, v12a, r4.other 22#5 (by decide), r3.other 22#5 (by decide), r2.other 22#5 (by decide),
      r1.other 22#5 (by decide), c.x22, reg4 A, shl5 (by omega), ofNat_add64]
  obtain ⟨u6, s6, c6, r6⟩ := hstep_addi (ret := ret e) c5 r5.pc (by decide) i3672 (by decide) (by decide)
  have v12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r6.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
      show a.branch + 32 * (dN m a - (used + 1)) + 24 = brNode m a used by unfold brNode; omega]
  have v11 : u6.readReg64 (.gpr 11#5) = gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64) := by
    rw [r6.other 11#5 (by decide), r5.other 11#5 (by decide), r4.other 11#5 (by decide), r3.other 11#5 (by decide),
      r2.val, r1.other 24#5 (by decide), c.x24, v9]
  have keep6 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2 h3
    rw [r6.other j (ne _ (by decide) j h1), r5.other j (ne _ (by decide) j h1), r4.other j (ne _ (by decide) j h1),
      r3.other j h3, r2.other j (ne _ (by decide) j h1), r1.other j (ne _ (by decide) j h1)]
  have v9' : u6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used - 1) := by
    rw [r6.other 9#5 (by decide), r5.other 9#5 (by decide), r4.other 9#5 (by decide), r3.other 9#5 (by decide),
      r2.other 9#5 (by decide), v9]
  have v27' : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1) := by
    rw [r6.other 27#5 (by decide), r5.other 27#5 (by decide), r4.other 27#5 (by decide), v27]
  have mem6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have mx6 : Mx e m a P lv w i s used acc u u6 := ⟨c, c6, keep6, v27', v9', by rw [r6.other 10#5 (by decide), r5.other 10#5 (by decide), r4.other 10#5 (by decide), r3.other 10#5 (by decide), r2.other 10#5 (by decide), r1.other 10#5 (by decide), x10], v12, mem6, hlt⟩
  have p6 := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have hb := idxBit_lt (index m a) (dN m a - used - 1)
  by_cases hbit : Ssz.Reference.idxBit (index m a) (dN m a - used - 1) = 1
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_tbnz_taken (ret := ret e) (d := 3736) c6 r6.pc (by decide) i3676 (by decide)
      (by rw [v11]; exact (bit_idx he A (by omega)).mpr hbit)
    exact ⟨u7, p6.trans s7, mx6.step c7 (fun j _ => j7.regs j) j7.mem, Or.inl ⟨hbit, j7.pc⟩⟩
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_tbnz_next (ret := ret e) c6 r6.pc (by decide) i3676
      (by
        rw [v11]
        cases q : (gW e.state >>> ((BitVec.ofNat 64 (dN m a - used - 1)).toNat % 64)).getLsbD 0
        · rfl
        · exact absurd ((bit_idx he A (by omega)).mp q) hbit)
    exact ⟨u7, p6.trans s7, mx6.step c7 (fun j _ => j7.regs j) j7.mem,
      Or.inr ⟨by omega, j7.pc⟩⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The head of the mixin turn of both runs. -/
theorem Pr.mixHead (pr : Pr e₁ e₂ m₁ m₂ a) (h0 : index m₁ a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : State} (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁)
    (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3652) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3652)
    (x₁ : u₁.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m₁ a - used))
    (x₂ : u₂.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m₁ a - used)) (hlt : used < dN m₁ a)
    (href : refL m₂ a i s = refL m₁ a i s) (y₁ : u₁.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m₁ a i s).mixin)
    (y₂ : u₂.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m₁ a i s).mixin) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ Mx e₁ m₁ a P lv w i s used acc₁ u₁ g₁ ∧ Mx e₂ m₂ a P lv w i s used acc₂ u₂ g₂ ∧
      ((Ssz.Reference.idxBit (index m₁ a) (dN m₁ a - used - 1) = 1 ∧ g₁.pc = e₁.base + BitVec.ofNat 64 3736 ∧
          g₂.pc = e₂.base + BitVec.ofNat 64 3736) ∨
        (Ssz.Reference.idxBit (index m₁ a) (dN m₁ a - used - 1) = 0 ∧ g₁.pc = e₁.base + BitVec.ofNat 64 3680 ∧
          g₂.pc = e₂.base + BitVec.ofNat 64 3680)) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have ix := index_same pr.he₁ pr.ag
  have L : mixHeadTr e₂.base e₂.state = mixHeadTr e₁.base e₁.state := by unfold mixHeadTr; rw [V.base, V.S0]
  obtain ⟨g₁, q₁, M₁, d₁⟩ := mix_head_x pr.he₁ pr.A₁ h0 c₁ pc₁ x₁ hlt y₁
  obtain ⟨g₂, q₂, M₂, d₂⟩ := mix_head_x pr.he₂ pr.A₂ h0₂ c₂ pc₂ (by rw [dd]; exact x₂) (by rw [dd]; exact hlt)
    (by rw [href]; exact y₂)
  rw [L] at q₂
  refine ⟨g₁, g₂, Two.of_eq q₁ q₂, M₁, M₂, ?_⟩
  rw [ix, dd] at d₂
  rcases d₁ with ⟨h1, p1⟩ | ⟨h1, p1⟩ <;> rcases d₂ with ⟨h2, p2⟩ | ⟨h2, p2⟩
  · exact Or.inl ⟨h1, p1, p2⟩
  · omega
  · omega
  · exact Or.inr ⟨h1, p1, p2⟩

end

end Ssz.ARM64.ssz_build_proof
