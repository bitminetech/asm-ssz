import SszProofs.ARM64.ssz_deserialize_size.CallSetup

/-!
`ssz_deserialize_size`: the `Ctx` at scratch + 96 in the memory at the CBZ (`ctx_F`),
its `end` (`ctxEnd_F`), and the frame words (`slot` and `cursor.pos`).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem hA_val (A : Adm e m a) : hA e.state = BitVec.ofNat 64 (a.scratch + 8) := by
  rw [hA, reg2 A, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]

theorem zA_toNat (A : Adm e m a) : (zA e.base).toNat = e.base.toNat + 8400 := by
  have p := A.placed.1
  have tb : textBytes = 10480 := rfl
  rw [zA, BitVec.add_assoc, show BitVec.ofNat 64 7392 + 0x00000000000003f0#64 = BitVec.ofNat 64 8400 from rfl,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `type + fields.offset` does not wrap (the entry's descriptor end). -/
theorem hfo_of (he : entry m a) : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 := by
  have := (dfacts he).2.2.2.2
  have := desc_end he
  omega

variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
include he A big

theorem ctxZero_F : ctxZero (mF e) (a.scratch + 96) = e.base.toNat + 8400 := by
  show u64At (mF e) (a.scratch + 96 + 40) = _
  rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, uF_scr he A big (k := 136) (by omega), rdS136,
    zA_toNat A]

theorem ctxSha_F : ctxSha (mF e) (a.scratch + 96) = a.scratch + 8 := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show u64At (mF e) (a.scratch + 96 + 32) = _
  rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, uF_scr he A big (k := 128) (by omega), rdS128,
    hA_val A, toNat_ofNat_lt (by omega)]

theorem agree_F : AgreeOn (readable m a) m (mF e) := fun _ hp => mF_readable he A big hp

theorem ctx_F : CtxFor (mF e) (a.scratch + 96) a.type := by
  have hf := (scr_fit he).1
  have h8 := (scr_fit he).2.2
  have b := big_size he big
  have df := dfacts he
  have hfo := hfo_of he
  have hD := descSame_of_agree he.1 ((agree_F he A big).mono fun p hp => Or.inl hp)
  have l : Linked e.base e.sha e.state.mem := A.linked
  have tb : textBytes = 10480 := rfl
  have pl := A.placed.1
  refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show u64At (mF e) (a.scratch + 96) = _
    rw [uF_scr he A big (k := 96) (by omega), rdS96, nOff_val he A, reg0 A, ofNat_add64,
      toNat_ofNat_lt (by omega), hD.nodesOffset]
  · show u64At (mF e) (a.scratch + 96 + 8) = _
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, uF_scr he A big (k := 104) (by omega), rdS104,
      fOff_val he A, reg0 A, ofNat_add64, toNat_ofNat_lt hfo, hD.fieldsOffset]
  · rw [ctxSha_F he A big]
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_⟩
    · rw [uF_scr he A big (k := 8) (by omega), rdS8]; rfl
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, uF_scr he A big (k := 16) (by omega), rdS16]; rfl
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, uF_scr he A big (k := 24) (by omega), rdS24]; rfl
  · rw [ctxZero_F he A big]
    apply zero_table l.library (by rw [tb] at pl ⊢; omega)
    intro k hk
    apply mF_image he A big
    left
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8400 + k < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by rw [tb] at pl; omega)]; rw [tb]; omega
  · left
    show u64At (mF e) (a.scratch + 96 + 16) = 0
    rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, uF_scr he A big (k := 112) (by omega), rdS112]; rfl

theorem ctxEnd_F : ctxEnd (mF e) (a.scratch + 96) = startN m a + byteListCount m a.serialized := by
  have b := (bl_facts he).2
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  show u64At (mF e) (a.scratch + 96 + 24) = _
  rw [show a.scratch + 96 + 24 = a.scratch + 120 by omega, uF_scr he A big (k := 120) (by omega), rdS120,
    end_val he A, toNat_ofNat_lt (by omega)]

/-- The zero table lies in the text, apart from every writable byte. -/
theorem zero_apart {w n : Nat} (hw : w + n ≤ 2 ^ 64) (hn : 0 < n) (hW : ∀ p, Ssz.Layout.Within w n p → writable m a p) :
    Ssz.Layout.Apart (e.base.toNat + 8400) (65 * 32) w n := by
  have pl := A.placed.1
  have tb : textBytes = 10480 := rfl
  apply MerkleRec.apart_of_disjoint (by rw [tb] at pl; omega) hw (by omega) hn
  intro p h1 h2
  apply A.dataApart p (hW p h2)
  left; unfold Ssz.Layout.Within at h1 ⊢; rw [tb]; omega

end

end Ssz.ARM64.ssz_deserialize_size
