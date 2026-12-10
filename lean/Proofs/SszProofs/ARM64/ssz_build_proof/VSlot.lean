import SszProofs.ARM64.ssz_build_proof.Slot

/-!
`ssz_build_proof`: at the BL to `ssz_value_level` of any pass, the call setup holds
(`setup_v`, from `At30.setup` and `setup_keep`: the slot words are stack bytes) and the
slot at SP + 96 holds `topSlotRef` (`slot_v`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64 rd_off)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The slot address. -/
abbrev slotN (s : State) : Nat := (S0 s + 96#64).toNat

section
variable {e : Env} {m : Bytes} {a : Args}

theorem slotN_eq (A : Adm e m a) : slotN e.state = e.state.sp.toNat - 112 := by
  have r := room A
  unfold slotN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A byte of `SetKeep` (with the zero table in the text) is not a stack byte. -/
theorem setKeep_ns (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : SetKeep m a (e.base.toNat + 9648) p) : ¬stack e p := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have tb : textBytes = 11728 := rfl
  rcases hp with hp | hp | hp | hp
  · exact notStack A (Or.inl hp)
  · apply notStack A (Or.inr (Or.inr ?_))
    unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; unfold scrSha at hp; omega
  · apply notStack A (Or.inr (Or.inr ?_))
    unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; unfold BuildProofCall.ctxOf scrCtx at hp; omega
  · intro hs
    apply (A.stackApart p hs).1
    left; unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega

/-- The call setup at the BL to `ssz_value_level`. -/
theorem setup_v (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t : State} (h : At30 e m a P t) :
    BuildProofCall.Setup m (fun p => (memV t.mem e.state).read8 p) a ∧
      ctxZero (fun p => (memV t.mem e.state).read8 p) (BuildProofCall.ctxOf a) = e.base.toNat + 9648 := by
  obtain ⟨s1, z1⟩ := h.setup he A big
  have ag : AgreeOn (SetKeep m a (ctxZero (fun p => t.mem.read8 p) (BuildProofCall.ctxOf a)))
      (fun p => t.mem.read8 p) (fun p => (memV t.mem e.state).read8 p) := by
    intro p hp
    rw [z1] at hp
    have ns := setKeep_ns he A big hp
    have out : ∀ c, 96 ≤ c → c + 8 ≤ 208 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 p :=
      fun c h1 h2 hw => ns (frame_within A h2 hw)
    show (memV t.mem e.state).read8 p = t.mem.read8 p
    unfold memV
    rw [read8_write64_out _ _ _ _ (out 112 (by omega) (by omega)),
      read8_write64_out _ _ _ _ (out 104 (by omega) (by omega)),
      read8_write64_out _ _ _ _ (out 96 (by omega) (by omega))]
  obtain ⟨s2, z2⟩ := setup_keep he s1 ag
  exact ⟨s2, by rw [z2, z1]⟩

theorem szz_val (he : entry m a) (A : Adm e m a) :
    szz e.state = BitVec.ofNat 64 (rootNode m a.type).sszSize := by
  rw [rootNode_eq he]; exact node_val he A (k := 24) (by omega)

theorem form_val (he : entry m a) (A : Adm e m a) : (formV e.state).toNat =
    if (rootNode m a.type).sszSize ≠ 0 then formPlace else formTop := by
  have lt : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [rootNode_eq he]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz : ((0x000#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 0 := rfl
  rw [formV, szz_val he A, Ssz.ARM64.ssz_verify_merkle_proof.flags_z, hz]
  by_cases h0 : (rootNode m a.type).sszSize = 0
  · have d : decide (BitVec.ofNat 64 (rootNode m a.type).sszSize = BitVec.ofNat 64 0) = true := by
      rw [h0]; decide
    rw [d, if_neg (not_not.mpr h0)]; rfl
  · have d : decide (BitVec.ofNat 64 (rootNode m a.type).sszSize = BitVec.ofNat 64 0) = false := by
      apply decide_eq_false
      intro h
      apply h0
      have := congrArg BitVec.toNat h
      rwa [toNat_ofNat_lt lt, BitVec.toNat_ofNat] at this
    rw [d, if_pos h0]; rfl

theorem rdV112 (M : Arm64.Memory) (s : State) : (memV M s).read64 (S0 s + BitVec.ofNat 64 112) = formV s := by
  unfold memV; exact read64_write64_same _ _ _
theorem rdV104 (M : Arm64.Memory) (s : State) : (memV M s).read64 (S0 s + BitVec.ofNat 64 104) = rV s := by
  unfold memV
  rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, rd_off _ _ _ 112 104 (by omega) (by omega) (by omega)]
  exact read64_write64_same _ _ _
theorem rdV96 (M : Arm64.Memory) (s : State) : (memV M s).read64 (S0 s + BitVec.ofNat 64 96) = rV s := by
  unfold memV
  rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, show (0x68#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
    rd_off _ _ _ 112 96 (by omega) (by omega) (by omega), rd_off _ _ _ 104 96 (by omega) (by omega) (by omega)]
  exact read64_write64_same _ _ _

theorem slot_v (he : entry m a) (A : Adm e m a) (M : Arm64.Memory) :
    slotAt (fun p => (memV M e.state).read8 p) (slotN e.state) = Ssz.Reference.topSlotRef m a.type a.value := by
  have r := room A
  have fv := (fit A).2.1
  have e0 : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have e8 : BitVec.ofNat 64 (slotN e.state + 8) = S0 e.state + BitVec.ofNat 64 104 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  have e16 : BitVec.ofNat 64 (slotN e.state + 16) = S0 e.state + BitVec.ofNat 64 112 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  unfold slotAt Ssz.Reference.topSlotRef Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  rw [u64At_read64 _ (memV M e.state) (fun _ => rfl), u64At_read64 _ (memV M e.state) (fun _ => rfl),
    u64At_read64 _ (memV M e.state) (fun _ => rfl), e0, e8, e16, rdV96, rdV104, rdV112, reg1 A,
    toNat_ofNat_lt fv]
  congr 1
  exact form_val he A

end

end Ssz.ARM64.ssz_build_proof
