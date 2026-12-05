import SszProofs.ARM64.ssz_serialize_size.Mem
import SszProofs.ARM64.ssz_hash_tree_root.Zero
import SszProofs.ARM64.ssz_hash_tree_root.HAdm

/-!
`ssz_serialize_size` and `ssz_serialize`: the memory at the first BL to `ssz_encode_value`
as contract bytes (`mB`), and which bytes of it are the entry bytes.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The call memory at the first BL, as contract bytes. -/
abbrev mB (e : Env) : Bytes := fun p => (memF e.base e.state).read8 p

/-- The slot address and the cursor address. -/
abbrev slotN (s : State) : Nat := (S0 s + 96#64).toNat
abbrev curN (s : State) : Nat := (S0 s + 128#64).toNat

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem slotN_eq (A : Adm o0 t v sc x3 R W e m) : slotN e.state = e.state.sp.toNat - 48 := by
  have r := room A
  unfold slotN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem curN_eq (A : Adm o0 t v sc x3 R W e m) : curN e.state = e.state.sp.toNat - 16 := by
  have r := room A
  unfold curN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem big_size (L : L2In m t v sc R W) (big : ¬scratchSize m sc < (rootNode m t).scratch) :
    256 ≤ scratchSize m sc := by
  have hz := Ssz.Proofs.Reference.HashTreeRootWalk.scratch_work m t sc L.tv.1 L.sb.1 big
  unfold Ssz.Reference.scrWorkAt Ssz.Reference.scrLevelAt Ssz.Reference.scrWorkSize scrWork scrLevel at hz
  omega

/-- `scratch` lies wholly below or above the stack grant. -/
theorem scr_stack (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) :
    sc + scratchSize m sc ≤ e.state.sp.toNat - 1872 ∨ e.state.sp.toNat ≤ sc := by
  obtain ⟨_, _, hf⟩ := scr_fit L
  have r := room A
  by_contra hc
  have q : (BitVec.ofNat 64 (max sc (e.state.sp.toNat - 1872))).toNat = max sc (e.state.sp.toNat - 1872) :=
    toNat_ofNat_lt (by have := e.state.sp.isLt; omega)
  have h8 := (scr_fit L).2.1
  have hw : W (BitVec.ofNat 64 (max sc (e.state.sp.toNat - 1872))) := by
    apply L.wS; unfold scratchBytes Ssz.Layout.Within; rw [q]; omega
  apply notStack A (Or.inr hw)
  rw [stack_iff A, q]; omega

theorem sepS (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch) :
    ∀ j k, 96 ≤ j → j + 8 ≤ 136 → k + 8 ≤ 144 → Sep8 (S0 e.state + BitVec.ofNat 64 j) (rS e.state + BitVec.ofNat 64 k) := by
  intro j k h1 h2 h3
  have r := room A
  have hs := scr_stack L A
  have b := big_size L big
  have hf := (scr_fit L).1
  have h8 := (scr_fit L).2.1
  have := e.state.sp.isLt
  have e1 : (S0 e.state + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 144 + j := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (rS e.state + BitVec.ofNat 64 k).toNat = sc + k := by
    rw [reg2 A, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rcases hs with hs | hs
  · apply sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega
  · apply sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

theorem rS_add (A : Adm o0 t v sc x3 R W e m) (k : Nat) : rS e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (sc + k) := by
  rw [reg2 A, ofNat_add64]

/-- A scratch word of the call memory. -/
theorem uB_scr (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch) {k : Nat} (hk : k + 8 ≤ 144) :
    u64At (mB e) (sc + k) = ((memS e.base e.state).read64 (rS e.state + BitVec.ofNat 64 k)).toNat := by
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), ← rS_add A, rdF_scr (sepS L A big) hk]

/-- A byte outside the scratch words and the frame is the byte at entry. -/
theorem mB_byte (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {p : BitVec 64} (hns : ¬stack e p)
    (hnw : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Ssz.Layout.Within (sc + c) 8 p) :
    mB e p = e.state.mem.read8 p := by
  have hf := (scr_fit L).1
  have b := big_size L big
  show (memF e.base e.state).read8 p = _
  rw [rdF_byte, m0_byte A hns, A.memory]
  · intro c h1 h2 hw
    rw [rS_add A, within_nat_iff (by omega)] at hw
    exact hnw c h1 h2 hw
  · intro j h1 h2 hw
    exact hns (frame_within A (c := j) (k := 8) (by omega) hw)

/-- A byte of the scratch buffer's complement that is not a stack byte is the entry byte. -/
theorem mB_out (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {p : BitVec 64} (hns : ¬stack e p) (hsc : ¬scratchBytes m sc p) : mB e p = m p := by
  rw [mB_byte L A big hns ?_, A.memory]
  intro c h1 h2 hw
  have hf := (scr_fit L).1
  have b := big_size L big
  apply hsc; unfold scratchBytes; unfold Ssz.Layout.Within at hw ⊢; omega

theorem desc_nsc (L : L2In m t v sc R W) {p : BitVec 64} (hp : descriptorBytes m t p) : ¬scratchBytes m sc p := by
  have h := L.inp.1
  unfold descriptorBytes scratchBytes Ssz.Layout.Within at *; unfold Ssz.Layout.Apart at h; omega

theorem val_nsc (L : L2In m t v sc R W) {p : BitVec 64} (hp : valueBytes m t v p) : ¬scratchBytes m sc p :=
  fun h => L.inp.2 p hp h

/-- A descriptor or value byte is unchanged at the first BL. -/
theorem mB_desc (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {p : BitVec 64} (hp : descriptorBytes m t p) : mB e p = m p :=
  mB_out L A big (notStack A (Or.inl (L.rD p hp))) (desc_nsc L hp)

theorem mB_val (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {p : BitVec 64} (hp : valueBytes m t v p) : mB e p = m p :=
  mB_out L A big (notStack A (Or.inl (L.rV p hp))) (val_nsc L hp)

/-- An image byte is the loaded byte at the first BL. -/
theorem mB_image (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
    {p : BitVec 64} (hp : image e p) : mB e p = e.state.mem.read8 p := by
  apply mB_byte L A big (fun hs => (A.stackApart p hs).1 hp)
  intro c h1 h2 hw
  have hf := (scr_fit L).1
  have b := big_size L big
  apply A.dataApart p _ hp
  apply L.wS; unfold scratchBytes; unfold Ssz.Layout.Within at hw ⊢; omega

end

end Ssz.ARM64.ssz_serialize_size
