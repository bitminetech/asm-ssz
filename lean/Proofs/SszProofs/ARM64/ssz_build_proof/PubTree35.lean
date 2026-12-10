import SszProofs.ARM64.ssz_build_proof.PubTreeH

/-!
`ssz_build_proof` public trace: label 35 (3828 to 3840) with exact events (`tree35_x`, a copy of
`tree35`) and its pair `Pr.tree35`.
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

/-- The own events of label 35. -/
def tree35Tr (base : BitVec 64) (s : State) : List Event :=
  [pev base 3828 (S0 s), aev base 3832 (S0 s) true (S0 s + BitVec.ofNat 64 176),
    aev base 3836 (S0 s) true (S0 s + BitVec.ofNat 64 160), aev base 3840 (S0 s) true (S0 s + BitVec.ofNat 64 168)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 35: the tree of the level starts. -/
theorem tree35_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State} {TD base : Nat}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 3828)
    (wD : u.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (hb : TreeBase (refL m a i s).depth TD base) :
    ∃ g, Seg e.base e.sha (ret e) u g (tree35Tr e.base e.state) ∧
      At36 e m a P lv w i s used acc TD base (dN m a - used) 0 0 [] g ∧ LvSame lv u g := by
  have dl := dN_lt h0
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx pc (by decide) i3828 (by decide) (by decide)
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  obtain ⟨u2, p2, cr2, pc2, m2, g2, l2⟩ := fstore_x he A big cr1 (k := 176) (by decide) i3832 rfl r1.pc (by omega)
    (by omega) (by omega)
  rw [v9] at m2
  obtain ⟨u5, p5, cr5, pc5, m5, g5, l5⟩ := fstore_x he A big cr2 (k := 160) (by decide) i3836 rfl pc2 (by omega)
    (by omega) (by omega)
  obtain ⟨u6, p6, cr6, pc6, m6, g6, l6⟩ := fstore_x he A big cr5 (k := 168) (by decide) i3840 rfl pc5 (by omega)
    (by omega) (by omega)
  rw [xzr0] at m5 m6
  have mu : u1.mem = u.mem := r1.mem
  have tr : Seg e.base e.sha (ret e) u u6 (tree35Tr e.base e.state) :=
    s1.trans (p2.trans (p5.trans p6))
  refine ⟨u6, tr, ⟨by rw [Nat.add_zero, List.append_nil]; exact cr6, pc6, ?_, ?_, ?_, hb, ?_, ?_, by omega, Nat.zero_le _,
    Nat.zero_le _, by decide, rfl⟩, ?_⟩
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m2, read64_write64_same]
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m2,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), mu]
    exact wD
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m2,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), mu]
    exact wF
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5, read64_write64_same]
  · rw [m6, read64_write64_same]
  · exact (LvSame.of_mem r1.mem).trans (l2.trans (l5.trans l6))

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Label 35 of both runs. -/
theorem Pr.tree35 (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : State} {TD base : Nat}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3828) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3828)
    (wD₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (wD₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (hb : TreeBase (refL m₁ a i s).depth TD base)
    (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ At36 e₁ m₁ a P lv w i s used acc₁ TD base (dN m₁ a - used) 0 0 [] g₁ ∧
      At36 e₂ m₂ a P lv w i s used acc₂ TD base (dN m₁ a - used) 0 0 [] g₂ ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have dd := dN_same pr
  have L : tree35Tr e₂.base e₂.state = tree35Tr e₁.base e₁.state := by unfold tree35Tr; rw [V.base, V.S0]
  obtain ⟨g₁, q₁, A₁, l₁⟩ := tree35_x pr.he₁ pr.A₁ big₁ h0 c₁ pc₁ wD₁ wF₁ hb
  obtain ⟨g₂, q₂, A₂, l₂⟩ := tree35_x pr.he₂ pr.A₂ big₂ h0₂ c₂ pc₂ wD₂ wF₂ (by rw [refL_two SA]; exact hb)
  rw [L] at q₂
  rw [dd] at A₂
  exact ⟨g₁, g₂, Two.of_eq q₁ q₂, A₁, A₂, lv₀.step l₁ l₂⟩

end

end Ssz.ARM64.ssz_build_proof
