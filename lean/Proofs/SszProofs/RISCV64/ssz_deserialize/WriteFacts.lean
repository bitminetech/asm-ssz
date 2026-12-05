import SszProofs.RISCV64.ssz_deserialize.WriteTop
import SszProofs.RISCV64.ssz_deserialize.WriteMemory

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.Contract.L0 (sharedReads)
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame (DescSame descSame_of_agree)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev writeCallee (m : Bytes) (a : Args) (P : Pub) (size : Nat) :=
  topArgs m a.type (a.scratch + 96) (slN P) (slN P + 32) (topRoom (descriptorAt m a.type) size)

section
variable {base : Addr} {e : Env} {m mc : Bytes} {a : Args} {P : Pub}

theorem writeReadMap (g : Good base e m a P) (C : CallFacts e m a P)
    (hS : DescSame (descriptorAt m a.type) (descriptorAt mc a.type))
    (sha : ctxSha mc (a.scratch + 96) = a.scratch + 8)
    (zero : ctxZero mc (a.scratch + 96) = (zv base).toNat)
    {p : Addr} (h : sharedReads mc (a.scratch + 96) a.type p ∨ Within (slN P) 32 p ∨
      Within (slN P + 32) 16 p ∨ Within (startOf m a) (countOf m a) p) :
    readable m a p ∨ writable m a p ∨ Machine.image e p ∨ Within (slN P) 48 p := by
  have hBig : 256 ≤ scratchSize m a.scratch := C.big
  rcases h with (h | h | h | h) | h | h | h
  · left; left; unfold descriptorBytes at h ⊢; rwa [hS.size] at h
  · exact Or.inr (Or.inl (scr_w g C (within_sub (by omega) (by omega) h)))
  · rw [sha] at h
    exact Or.inr (Or.inl (scr_w g C (within_sub (by omega) (by omega) h)))
  · rw [zero] at h
    exact Or.inr (Or.inr (Or.inl (zt_image g h)))
  · exact Or.inr (Or.inr (Or.inr (within_sub (by omega) (by omega) h)))
  · exact Or.inr (Or.inr (Or.inr (within_sub (by omega) (by omega) h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))

theorem valueApart (g : Good base e m a P) (C : CallFacts e m a P)
    (hS : DescSame (descriptorAt m a.type) (descriptorAt mc a.type))
    (sha : ctxSha mc (a.scratch + 96) = a.scratch + 8)
    (zero : ctxZero mc (a.scratch + 96) = (zv base).toNat)
    {p : Addr} (h : Within a.value (writtenExtent m a) p) :
    ¬Within (slN P + 32) 16 p ∧ ¬Within (slN P) 32 p ∧
      ¬Within (startOf m a) (countOf m a) p ∧ ¬sharedReads mc (a.scratch + 96) a.type p := by
  obtain ⟨hstack, hscratch⟩ := valueSeparate g h
  have hBig : 256 ≤ scratchSize m a.scratch := C.big
  have hw : writable m a p := Or.inl h
  have hext : writtenExtent m a ≤ valueExtent m a := by
    unfold writtenExtent valueExtent
    split
    · cases reference m a <;> simp
    · exact le_rfl
  have hapD := g.ent.2.2.2.2.2.2.2.1
  have hapB := g.ent.2.2.2.2.2.2.2.2.1
  have hb := g.ent.2.1.2.2.2
  have bEnd : byteListOffset m a.serialized + byteListCount m a.serialized ≤ byteListSize m a.serialized := hb.1
  refine ⟨fun hq => hstack (loc_stack g C (within_sub (by omega) (by omega) hq)),
    fun hq => hstack (loc_stack g C (within_sub (by omega) (by omega) hq)), ?_, ?_⟩
  · intro henc
    unfold Within startOf countOf at henc
    unfold Within at h
    unfold Apart at hapB
    omega
  · intro hshared
    rcases hshared with hd | hctx | hsha | hzero
    · unfold descriptorBytes Within at hd
      rw [hS.size] at hd
      unfold Within at h
      unfold Apart D at hapD
      omega
    · exact hscratch (within_sub (by omega) (by omega) hctx)
    · rw [sha] at hsha
      exact hscratch (within_sub (by omega) (by omega) hsha)
    · rw [zero] at hzero
      exact g.adm.dataApart p hw (zt_image g hzero)

theorem writeTop_rank {size nx : Nat}
    (S : TopSetup m mc a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) a.value nx)
    (he : Ssz.Contract.DecodeValue.entry mc (writeCallee m a P size)) :
    ssz_decode_value.frameBytes * ssz_decode_value.rank mc (writeCallee m a P size) ≤ cBound := by
  have hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf
      (Ssz.Contract.DecodeValue.D mc (writeCallee m a P size))
      (Ssz.Contract.DecodeValue.nodeIndex mc (writeCallee m a P size)) ≤ Builder.maxLevels :=
    (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels he).2
  obtain ⟨hS, hi, hslot, _⟩ := top_nums (room := topRoom (descriptorAt m a.type) size) S
  have hj : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount :=
    S.valid.2.2.2.2.2.2.2.1
  have hn : nodeRec (Ssz.Contract.DecodeValue.D mc (writeCallee m a P size))
      (Ssz.Contract.DecodeValue.nodeIndex mc (writeCallee m a P size)) =
        nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root := by
    unfold writeCallee
    rw [hi]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same hS hj
  have hExtra : Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
      (Ssz.Contract.DecodeValue.D mc (writeCallee m a P size))
      (Ssz.Contract.DecodeValue.nodeIndex mc (writeCallee m a P size))
      (Ssz.Contract.DecodeValue.slotRef mc (writeCallee m a P size)) = 0 := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [ite_eq_right]
    intro ⟨hplace, hvar, _⟩
    rw [hn] at hvar
    change (Ssz.Contract.DecodeValue.slotRef mc (topArgs m a.type (a.scratch + 96)
      (slN P) (slN P + 32) (topRoom (descriptorAt m a.type) size))).form = formPlace at hplace
    rw [hslot, deSlot, ite_eq_right (not_not_intro hvar)] at hplace
    exact (by decide : formTop ≠ formPlace) hplace
  unfold ssz_decode_value.rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank
  rw [hExtra]
  unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.frames ssz_decode_value.frameBytes cBound
  have hm : Builder.maxLevels = 12 := rfl
  omega

end

end Ssz.RISCV64.ssz_deserialize
