import SszProofs.ARM64.ssz_hash_tree_root.Mem
import SszProofs.ARM64.ssz_hash_tree_root.HAdm

/-!
`ssz_hash_tree_root`: the memory at the BL to `ssz_value_level` meets the call-site
setup `HashTreeRootCall.Setup` (`setup_b`), and the slot holds `topSlotRef` (`slot_b`).

Hypothesis `hfo`: `type + fields.offset < 2^64`. SETUP_CTX stores `ctx.fields` as the
64-bit sum `type + fields.offset`; `CtxFor` asks for the sum over Nat. A valid
descriptor with no fields may have `fields.offset = size` and end at 2^64, and then
the two differ (contract gap; the coordinator adds the entry conjunct
`type + size < 2^64`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


/-- The call memory at the first BL, as contract bytes. -/
abbrev mB (e : Env) : Bytes := fun p => (memF e.base e.state).read8 p

/-- The slot address. -/
abbrev slotN (s : State) : Nat := (S0 s + 96#64).toNat

section
variable {e : Env} {m : Bytes} {a : Args}

theorem slotN_eq (A : Adm e m a) : slotN e.state = e.state.sp.toNat - 32 := by
  have r := room A
  unfold slotN
  rw [BitVec.toNat_add, S0_toNat r.1]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem big_size (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    256 ≤ scratchSize m a.scratch := by
  have := (HashTreeRootCall.layout he big).2.2.1
  omega

/-- `scratch` lies wholly below or above the stack grant. -/
theorem scr_stack (he : entry m a) (A : Adm e m a) :
    a.scratch + scratchSize m a.scratch ≤ e.state.sp.toNat - 4960 ∨ e.state.sp.toNat ≤ a.scratch := by
  obtain ⟨hf, h8, _⟩ := scr_fit he
  have r := room A
  by_contra hc
  have q : (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 4960))).toNat = max a.scratch (e.state.sp.toNat - 4960) :=
    toNat_ofNat_lt (by have := e.state.sp.isLt; omega)
  have hw : writable m a (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 4960))) := by
    right; unfold scratchBytes Ssz.Layout.Within; rw [q]; omega
  apply notStack A (Or.inr hw)
  rw [stack_iff A, q]; omega

theorem sepS (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∀ j k, 96 ≤ j → j + 8 ≤ 120 → k + 8 ≤ 144 → Sep8 (S0 e.state + BitVec.ofNat 64 j) (rS e.state + BitVec.ofNat 64 k) := by
  intro j k h1 h2 h3
  have r := room A
  have hs := scr_stack he A
  have b := big_size he big
  have hf := (scr_fit he).1
  have := e.state.sp.isLt
  have e1 : (S0 e.state + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 128 + j := by
    rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (rS e.state + BitVec.ofNat 64 k).toNat = a.scratch + k := by
    rw [reg2 A, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.scratch < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  apply sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

theorem rS_add (A : Adm e m a) (k : Nat) : rS e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.scratch + k) := by
  rw [reg2 A, ofNat_add64]

/-- A scratch word of the call memory. -/
theorem uB_scr (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) :
    u64At (mB e) (a.scratch + k) = ((memS e.base e.state).read64 (rS e.state + BitVec.ofNat 64 k)).toNat := by
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), ← rS_add A, rdF_scr (sepS he A big) hk]

/-- A byte outside the scratch words and the slot is the byte at entry. -/
theorem mB_byte (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hns : ¬stack e p)
    (hnw : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Ssz.Layout.Within (a.scratch + c) 8 p) :
    mB e p = e.state.mem.read8 p := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show (memF e.base e.state).read8 p = _
  rw [rdF_byte, m0_byte A hns, A.memory]
  · intro c h1 h2 hw
    rw [rS_add A, within_nat_iff (by omega)] at hw
    exact hnw c h1 h2 hw
  · intro j h1 h2 hw
    exact hns (frame_within A (c := j) (k := 8) (by omega) hw)

/-- A readable byte of the caller is unchanged at the first BL. -/
theorem mB_readable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : readable m a p) : mB e p = m p := by
  rw [mB_byte he A big (notStack A (Or.inl hp)) ?_, A.memory]
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  obtain ⟨_, _, _, _, _, ⟨hA1, hA2⟩, _⟩ := he
  rcases hp with hp | hp | hp
  · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
    unfold Ssz.Layout.Within at hd hw; unfold Ssz.Layout.Apart at hA1; omega
  · exact hA2 p hp (by unfold Ssz.Layout.Within at hw ⊢; omega)
  · unfold Ssz.Layout.Within at hp hw; omega

/-- An image byte is the loaded byte at the first BL. -/
theorem mB_image (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : image e p) : mB e p = e.state.mem.read8 p := by
  apply mB_byte he A big (fun hs => (A.stackApart p hs).1 hp)
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  apply A.dataApart p _ hp
  right; unfold scratchBytes; unfold Ssz.Layout.Within at hw ⊢; omega

end

end Ssz.ARM64.ssz_hash_tree_root
