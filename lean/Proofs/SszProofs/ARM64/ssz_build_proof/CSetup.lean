import SszProofs.ARM64.ssz_build_proof.CMem
import SszProofs.ARM64.ssz_build_proof.Vals
import SszProofs.ARM64.ssz_build_proof.Keep
import SszProofs.ARM64.ssz_hash_tree_root.CallSetup2
import SszProofs.Reference.DescriptorEnd

/-!
`ssz_build_proof`: the memory at label 30 of pass 0 meets the call setup
`BuildProofCall.Setup` (`setup_c`). `ctx.fields` needs `type + fields.offset < 2^64`
(`DescriptorEnd.BuildProof.fields_nowrap`); `ctx.zero` needs the text at a multiple of 8
(`machineA`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64 sep_of_toNat zero_table)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The memory at label 30 of pass 0, as contract bytes. -/
abbrev mC (e : Env) : Bytes := fun p => (memCf e.base e.state).read8 p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem big_size (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    256 ≤ scratchSize m a.scratch := by
  have := (BuildProofCall.size_ge he big).1
  omega

/-- `scratch` lies wholly below or above the stack grant. -/
theorem scr_stack (he : entry m a) (A : Adm e m a) :
    a.scratch + scratchSize m a.scratch ≤ e.state.sp.toNat - 6624 ∨ e.state.sp.toNat ≤ a.scratch := by
  obtain ⟨hf, h8, _⟩ := scr_fit he
  have r := room A
  by_contra hc
  have q : (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 6624))).toNat = max a.scratch (e.state.sp.toNat - 6624) :=
    toNat_ofNat_lt (by have := e.state.sp.isLt; omega)
  have hw : writable m a (BitVec.ofNat 64 (max a.scratch (e.state.sp.toNat - 6624))) := by
    right; unfold scratchBytes Ssz.Layout.Within; rw [q]; omega
  apply notStack A (Or.inr hw)
  rw [stack_iff A, q]; omega

/-- `branch` lies wholly below or above the stack grant. -/
theorem br_stack (he : entry m a) (A : Adm e m a) :
    a.branch + branchSize m a.branch ≤ e.state.sp.toNat - 6624 ∨ e.state.sp.toNat ≤ a.branch := by
  obtain ⟨hf, h8, _⟩ := br_fit he
  have r := room A
  by_contra hc
  have q : (BitVec.ofNat 64 (max a.branch (e.state.sp.toNat - 6624))).toNat = max a.branch (e.state.sp.toNat - 6624) :=
    toNat_ofNat_lt (by have := e.state.sp.isLt; omega)
  have hw : writable m a (BitVec.ofNat 64 (max a.branch (e.state.sp.toNat - 6624))) := by
    left; unfold Ssz.Layout.Within; rw [q]; omega
  apply notStack A (Or.inr hw)
  rw [stack_iff A, q]; omega

theorem rS_add (A : Adm e m a) (k : Nat) : rS e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.scratch + k) := by
  rw [reg3 A, ofNat_add64]

theorem S0_add (A : Adm e m a) {k : Nat} (hk : k < 208) :
    (S0 e.state + BitVec.ofNat 64 k).toNat = e.state.sp.toNat - 208 + k := by
  have r := room A
  have := e.state.sp.isLt
  rw [BitVec.toNat_add, S0_toNat r.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem sepC (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) : Sep8 (S0 e.state + BitVec.ofNat 64 152) (rS e.state + BitVec.ofNat 64 k) := by
  have r := room A
  have hs := scr_stack he A
  have b := big_size he big
  have hf := (scr_fit he).1
  have := e.state.sp.isLt
  have e1 := S0_add A (k := 152) (by omega)
  have e2 : (rS e.state + BitVec.ofNat 64 k).toNat = a.scratch + k := by
    rw [rS_add A, toNat_ofNat_lt (by omega)]
  apply sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

/-- A scratch word of the call memory. -/
theorem uC_scr (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) :
    u64At (mC e) (a.scratch + k) = ((memSf e.base e.state).read64 (rS e.state + BitVec.ofNat 64 k)).toNat := by
  rw [u64At_read64 _ (memCf e.base e.state) (fun _ => rfl), ← rS_add A, rdC_scr (sepC he A big hk)]

/-- A byte outside the scratch words and off the stack is the byte at entry. -/
theorem mC_byte (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hns : ¬stack e p)
    (hnw : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Ssz.Layout.Within (a.scratch + c) 8 p) :
    mC e p = e.state.mem.read8 p := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show (memCf e.base e.state).read8 p = _
  rw [rdC_byte, m0_byte A hns, A.memory]
  · intro c h1 h2 hw
    rw [rS_add A, within_nat_iff (by omega)] at hw
    exact hnw c h1 h2 hw
  · intro hw
    exact hns (frame_within A (c := 152) (k := 8) (by omega) hw)

/-- A readable byte of the caller is unchanged at label 30 of pass 0. -/
theorem mC_readable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : readable m a p) : mC e p = m p := by
  rw [mC_byte he A big (notStack A (Or.inl hp)) ?_, A.memory]
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  have bs := (br_fit he).2.1
  obtain ⟨_, _, _, _, hBS, _, ⟨hA1, hA2⟩, _, hSG, _⟩ := id he
  rcases hp with hp | hp | hp | hp | hp
  · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
    unfold Ssz.Layout.Within at hd hw; unfold Ssz.Layout.Apart at hA1; omega
  · exact hA2 p hp (by unfold Ssz.Layout.Within at hw ⊢; omega)
  · unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart at hSG; omega
  · unfold Ssz.Layout.Within at hp hw; omega
  · unfold Ssz.Layout.Within at hp hw; unfold Ssz.Layout.Apart at hBS; omega

/-- An image byte is the loaded byte at label 30 of pass 0. -/
theorem mC_image (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : image e p) : mC e p = e.state.mem.read8 p := by
  apply mC_byte he A big (fun hs => (A.stackApart p hs).1 hp)
  intro c h1 h2 hw
  have hf := (scr_fit he).1
  have b := big_size he big
  apply A.dataApart p _ hp
  right; unfold scratchBytes; unfold Ssz.Layout.Within at hw ⊢; omega

theorem hA_val (A : Adm e m a) : hA e.state = BitVec.ofNat 64 (a.scratch + 8) := by
  rw [hA, reg3 A, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]

theorem fOff_val (he : entry m a) (A : Adm e m a) :
    fOff e.state = BitVec.ofNat 64 (descriptorAt m a.type).fieldsOffset := by
  have := dfacts he
  exact desc_val he A (k := 24) (by omega)

theorem zA_toNat (A : Adm e m a) : (zA e.base).toNat = e.base.toNat + 9648 := by
  have p := A.placed.1
  have tb : textBytes = 11728 := rfl
  rw [zA, BitVec.add_assoc, show BitVec.ofNat 64 3540 + 0x00000000000017dc#64 = BitVec.ofNat 64 9648 from rfl,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
include he A big

theorem ctxZero_c : ctxZero (mC e) (a.scratch + 96) = e.base.toNat + 9648 := by
  show u64At (mC e) (a.scratch + 96 + 40) = _
  rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, uC_scr he A big (k := 136) (by omega), rdS136,
    zA_toNat A]

theorem ctxSha_c : ctxSha (mC e) (a.scratch + 96) = a.scratch + 8 := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show u64At (mC e) (a.scratch + 96 + 32) = _
  rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, uC_scr he A big (k := 128) (by omega), rdS128,
    hA_val A, toNat_ofNat_lt (by omega)]

theorem agree_c : Ssz.Proofs.Reference.Frame.AgreeOn (readable m a) m (mC e) :=
  fun _ hp => mC_readable he A big hp

theorem ctx_c : CtxFor (mC e) (a.scratch + 96) a.type := by
  have hfo := Ssz.Proofs.Reference.DescriptorEnd.BuildProof.fields_nowrap he
  have hf := (scr_fit he).1
  have h8 := (scr_fit he).2.2
  have b := big_size he big
  have df := dfacts he
  have hD := descSame_of_agree he.1.1 ((agree_c he A big).mono fun p hp => Or.inl hp)
  have l : Linked e.base e.sha e.state.mem := A.linked
  have tb : textBytes = 11728 := rfl
  have pl := A.placed.1
  refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show u64At (mC e) (a.scratch + 96) = _
    rw [uC_scr he A big (k := 96) (by omega), rdS96, nOff_val he A, reg0 A, ofNat_add64,
      toNat_ofNat_lt (by omega), hD.nodesOffset]
  · show u64At (mC e) (a.scratch + 96 + 8) = _
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, uC_scr he A big (k := 104) (by omega), rdS104,
      fOff_val he A, reg0 A, ofNat_add64, toNat_ofNat_lt hfo, hD.fieldsOffset]
  · rw [ctxSha_c he A big]
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_⟩
    · rw [uC_scr he A big (k := 8) (by omega), rdS8]; rfl
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, uC_scr he A big (k := 16) (by omega), rdS16]; rfl
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, uC_scr he A big (k := 24) (by omega), rdS24]; rfl
  · rw [ctxZero_c he A big]
    apply zero_table l.library (by rw [tb] at pl ⊢; omega)
    intro k hk
    apply mC_image he A big
    left
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 9648 + k < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by rw [tb] at pl; omega)]; rw [tb]; omega
  · left
    show u64At (mC e) (a.scratch + 96 + 16) = 0
    rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, uC_scr he A big (k := 112) (by omega), rdS112]; rfl

/-- The zero table lies in the text, apart from every writable byte. -/
theorem zero_apart {w n : Nat} (hw : w + n ≤ 2 ^ 64) (hn : 0 < n) (hW : ∀ p, Ssz.Layout.Within w n p → writable m a p) :
    Ssz.Layout.Apart (e.base.toNat + 9648) (65 * 32) w n := by
  have pl := A.placed.1
  have tb : textBytes = 11728 := rfl
  apply MerkleRec.apart_of_disjoint (by rw [tb] at pl; omega) hw (by omega) hn
  intro p h1 h2
  apply A.dataApart p (hW p h2)
  left; unfold Ssz.Layout.Within at h1 ⊢; rw [tb]; omega

/-- The call setup at label 30 of pass 0. -/
theorem setup_c : BuildProofCall.Setup m (mC e) a := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have hrf := (br_fit he).1
  refine ⟨agree_c he A big, ctx_c he A big, ctxSha_c he A big, ?_, ?_⟩
  · show Ssz.Layout.Apart (ctxZero (mC e) (a.scratch + 96)) (65 * 32) _ _
    rw [ctxZero_c he A big]
    exact zero_apart he A big hf (by omega) fun p hp => Or.inr hp
  · show Ssz.Layout.Apart (ctxZero (mC e) (a.scratch + 96)) (65 * 32) _ _
    rw [ctxZero_c he A big]
    exact zero_apart he A big hrf (by have := (br_fit he).2.1; omega) fun p hp => Or.inl hp

end

end Ssz.ARM64.ssz_build_proof
