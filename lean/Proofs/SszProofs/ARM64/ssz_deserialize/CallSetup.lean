import SszProofs.ARM64.ssz_deserialize.Mem
import SszProofs.Reference.HashTreeRootWalk
import SszProofs.Reference.FrameDescriptor

/-!
`ssz_deserialize`: the memory at the CBZ (9128) as contract bytes (`mF`): its
scratch words, its unchanged bytes, the `Ctx` it holds (`ctx_F`), and the frame words.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The memory at the CBZ, as contract bytes. -/
abbrev mF (e : Env) : Bytes := fun p => (memF e.base e.state).read8 p

/-- The slot address and the cursor address. -/
abbrev slotN (s : State) : Nat := (S0 s + 96#64).toNat
abbrev curN (s : State) : Nat := (S0 s + 128#64).toNat

section
variable {e : Env} {m : Bytes} {a : Args}

theorem slotN_eq (A : Adm e m a) : slotN e.state = e.state.sp.toNat - 64 := by
  have r := room A
  unfold slotN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem curN_eq (A : Adm e m a) : curN e.state = e.state.sp.toNat - 32 := by
  have r := room A
  unfold curN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem big_size (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    256 ≤ scratchSize m a.scratch := by
  have h := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type he.1
  unfold scratchNeed at h
  have : scrWork = 256 := rfl
  omega

/-- `scratch` lies wholly below or above the stack grant. -/
theorem scr_stack (he : entry m a) (A : Adm e m a) :
    a.scratch + scratchSize m a.scratch ≤ e.state.sp.toNat - 4384 ∨ e.state.sp.toNat ≤ a.scratch := by
  obtain ⟨hf, h8, _⟩ := scr_fit he
  have r := room A
  by_contra hc
  have q : (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 4384))).toNat = max a.scratch (e.state.sp.toNat - 4384) :=
    toNat_ofNat_lt (by have := e.state.sp.isLt; omega)
  have hw : writable m a (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 4384))) := by
    right; unfold scratchBytes Ssz.Layout.Within; rw [q]; omega
  apply notStack A (Or.inr hw)
  rw [stack_iff A, q]; omega

theorem sepS (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∀ j k, 96 ≤ j → j + 8 ≤ 144 → k + 8 ≤ 144 → Sep8 (S0 e.state + BitVec.ofNat 64 j) (rS e.state + BitVec.ofNat 64 k) := by
  intro j k h1 h2 h3
  have r := room A
  have hs := scr_stack he A
  have b := big_size he big
  have hf := (scr_fit he).1
  have := e.state.sp.isLt
  have e1 : (S0 e.state + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 160 + j := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (rS e.state + BitVec.ofNat 64 k).toNat = a.scratch + k := by
    rw [reg2 A, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.scratch < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  apply sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

theorem rS_add (A : Adm e m a) (k : Nat) : rS e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.scratch + k) := by
  rw [reg2 A, ofNat_add64]

/-- A scratch word of the memory at the CBZ. -/
theorem uF_scr (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) :
    u64At (mF e) (a.scratch + k) = ((memS e.base e.state).read64 (rS e.state + BitVec.ofNat 64 k)).toNat := by
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), ← rS_add A, rdF_scr (sepS he A big) hk]

/-- A byte outside the scratch words and the stack is the byte at entry. -/
theorem mF_byte (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hns : ¬stack e p)
    (hnw : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Ssz.Layout.Within (a.scratch + c) 8 p) :
    mF e p = e.state.mem.read8 p := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show (memF e.base e.state).read8 p = _
  rw [rdF_byte, m0_byte A hns, A.memory]
  · intro c h1 h2 hw
    rw [rS_add A, within_nat_iff (by omega)] at hw
    exact hnw c h1 h2 hw
  · intro j h1 h2 hw
    exact hns (frame_within A (c := j) (k := 8) (by omega) hw)

/-- The encoding lies in the serialized ByteList. -/
theorem enc_in (he : entry m a) {p : Address}
    (hp : Ssz.Layout.Within (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) p) :
    Ssz.Layout.Within a.serialized (byteListSize m a.serialized) p := by
  obtain ⟨_, ⟨_, h24, _, hle, hf⟩, _⟩ := he
  unfold Ssz.Layout.Within at *; omega

theorem wext_le (m : Bytes) (a : Args) : Ssz.Contract.Deserialize.writtenExtent m a ≤ Ssz.Contract.Deserialize.valueExtent m a := by
  unfold Ssz.Contract.Deserialize.writtenExtent Ssz.Contract.Deserialize.valueExtent
  by_cases h : (Ssz.Contract.Deserialize.root m a).sszSize = 0
  · rw [if_pos h, if_pos h]
    split <;> omega
  · rw [if_neg h, if_neg h]

/-- The readable bytes of the first pass: all but the value's size field. -/
def readableC (m : Bytes) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.type p ∨ Ssz.Layout.Within a.serialized 24 p ∨
    Ssz.Layout.Within (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) p ∨
    Ssz.Layout.Within a.scratch 8 p

theorem readableC_le {m : Bytes} {a : Args} {p : Address} (h : readableC m a p) : readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- A readable byte of the caller is unchanged at the CBZ. -/
theorem mF_readable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : readableC m a p) : mF e p = m p := by
  rw [mF_byte he A big (notStack A (Or.inl (readableC_le hp))) ?_, A.memory]
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  obtain ⟨_, ⟨_, h24, _, hle, hbf⟩, _, _, _, _, _, _, _, hA1, hA2, _⟩ := he
  unfold Fits at hbf
  rcases hp with hp | hp | hp | hp
  · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
    unfold Ssz.Layout.Within at hd hw; unfold Ssz.Layout.Apart D at hA1; omega
  · unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart at hA2; omega
  · unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart at hA2; omega
  · unfold Ssz.Layout.Within at hp hw; omega

/-- An image byte is the loaded byte at the CBZ. -/
theorem mF_image (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : image e p) : mF e p = e.state.mem.read8 p := by
  apply mF_byte he A big (fun hs => (A.stackApart p hs).1 hp)
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  apply A.dataApart p _ hp
  right; unfold scratchBytes; unfold Ssz.Layout.Within at hw ⊢; omega

end

end Ssz.ARM64.ssz_deserialize
