import SszProofs.ARM64.ssz_deserialize.Close
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.IntFacts
import SszProofs.ARM64.ssz_deserialize.WriteEffects
import SszProofs.ARM64.ssz_deserialize.WriteRun
import SszProofs.ARM64.ssz_deserialize.WriteReturn

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- Compose the write pass and return using the decoder's byte-preserving result. -/
theorem write_tail_of_keep (hD : DecodeEq) (keep : DecoderKeep) : WriteTail := by
  intro e m a he A big u stMeasure size initial measured roomFits
  obtain ⟨_, stWrite, _, hWrite⟩ := measureToWrite he measured
  obtain ⟨written, extent⟩ := measuredSize_fits he measured
    (fun vr => Nat.le_of_not_gt (fun h => roomFits ⟨vr, h⟩))
  have capFit := he.2.2.2.2.2.1
  have endFit : a.value + size < 2 ^ 64 := by omega
  obtain ⟨zeroed, Lzero, sgZero, lenZero, goodZero, cz, z⟩ := zero_after_measure he A initial measured roomFits
  obtain ⟨s, f, Lprep, Ldec, w, sgPrep, lenPrep, goodPrep, ac, regs, entryC, wrC, admC, sgDec, out, decWalk⟩ :=
    run_write_call hD he A big initial z cz measured hWrite written extent
  have ts := write_top_setup he A big initial z written extent
  have hm : (fun p => s.mem.read8 p) = writeBytes e m a zeroed := by funext p; rw [ac.mem]
  have result := keep _ _ _ entryC admC f Ldec decWalk
  have verdict := top_result (room := topRoom (DD m a) size) ts (f.readReg64 (x 0)).toNat
    (fun p => f.mem.read8 p) (by rw [← hm]; exact out.res)
  rw [topWalk_ok hWrite] at verdict
  unfold Verdict at verdict
  have status : f.readReg64 (x 0) = 0#64 := BitVec.eq_of_toNat_eq verdict.1
  have preserved := write_output he A big initial z written extent measured hWrite ac.mem entryC
    (by simpa only [status, BitVec.toNat_zero] using result)
  have ctx := write_ctx he A big initial z written extent
  have endAddr : cA e.state + 0x18#64 = BitVec.ofNat 64 (a.scratch + 120) := by
    rw [cA_add, rS_add A]
  have need := big_size he big
  have hf := (scr_fit he).1
  have hc := (curN_eq A)
  have stk := room A
  have scratchNoStack : ∀ p, Ssz.Layout.Within (a.scratch + 120) 8 p → ¬stack e p := by
    intro p h
    apply notStack A (Or.inr (Or.inr ?_))
    unfold scratchBytes Ssz.Layout.Within at *
    omega
  have beforeEnd : s.mem.read64 (cA e.state + 0x18#64) = BitVec.ofNat 64 (startN m a + byteListCount m a.serialized) := by
    have word := callMem_ctx he A big zeroed.mem (writeRoot m a)
    rw [ac.mem, word.2, stA_val he A, cnt_val he A, ofNat_add64]
  have afterEnd : f.mem.read64 (cA e.state + 0x18#64) = s.mem.read64 (cA e.state + 0x18#64) := by
    rw [endAddr]
    apply read64_congr
    intro j hj
    let p := BitVec.ofNat 64 (a.scratch + 120) + BitVec.ofNat 64 j
    have inScratch : Ssz.Layout.Within (a.scratch + 120) 8 p := within_offset_nat (by omega) hj
    have hs := scratchNoStack p inScratch
    apply out.kept p ?_ (Or.inl hs)
    intro hw
    rcases wrC p hw with cur | value
    · exact hs (cur_stack A cur)
    · have value' : Ssz.Layout.Within a.value (valueExtent m a) p := by
        unfold Ssz.Layout.Within at value ⊢
        omega
      apply outputApart he value'
      unfold scratchBytes Ssz.Layout.Within at inScratch ⊢
      omega
  have afterPos : (f.mem.read64 (S0 e.state + 0x80#64)).toNat = stWrite.pos := by
    have pos := verdict.2.1.2
    rw [u64At_read64 _ f.mem (fun _ => rfl), ofNat_cur he A big] at pos
    exact pos
  have tailCheck (h : (rootNode m a.type).sszSize ≠ 0 ∨ ¬(kindW e.state = 4#64 ∨ kindW e.state = 6#64)) :
      f.mem.read64 (S0 e.state + 0x80#64) = f.mem.read64 (cA e.state + 0x18#64) := by
    have kind := kindW_val he A
    have nonList : ¬ (kindW e.state = 4#64 ∨ kindW e.state = 6#64) →
        (rootNode m a.type).kind ≠ kindByteList ∧ (rootNode m a.type).kind ≠ kindBitList := by
      intro hn
      refine ⟨fun k => hn (Or.inl ?_), fun k => hn (Or.inr ?_)⟩
      · rw [kind, k]; rfl
      · rw [kind, k]; rfl
    have pos := topPosition hWrite (by rw [rootNode_rec he]; exact h.imp id nonList)
    have endN : startN m a + byteListCount m a.serialized < 2 ^ 64 := by
      have := (bl_facts he).2
      unfold startN
      omega
    apply BitVec.eq_of_toNat_eq
    rw [afterPos, pos, afterEnd, beforeEnd, toNat_ofNat_lt endN]
  have pReturn : f.pc = e.base + BitVec.ofNat 64 (if (rootNode m a.type).sszSize = 0 then 9556 else 9516) := by
    rw [out.pc]
    unfold writeCallPC
    split <;> rfl
  obtain ⟨r, retPath, cr, pr, rm, rx⟩ := at_write_leave he A big out.ctx pReturn status
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.2.1)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.2.2)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.1)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.1) tailCheck
  obtain ⟨Lret, sgRet, lenRet, goodRet⟩ := good_of_pc retPath
  have kept : ∀ p, ¬writable m a p → ¬stack e p → r.mem.read8 p = m p := by
    intro p unw hs
    have noV : ¬Ssz.Layout.Within a.value size p := fun hv => unw (Or.inl (by rwa [written]))
    have noScr : ¬scratchBytes m a.scratch p := fun hw => unw (Or.inr hw)
    have noCtx : ¬Ssz.Layout.Within (a.scratch + 112) 16 p := by
      intro h
      apply noScr
      unfold scratchBytes
      unfold Ssz.Layout.Within at h ⊢
      omega
    have noZero : ¬Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) p := by
      intro h
      apply noV
      have hl : a.value ≤ zeroFrom m a := by unfold zeroFrom; split <;> omega
      unfold Ssz.Layout.Within at h ⊢
      omega
    rw [rm, out.kept p (fun h => (wrC p h).elim (fun h => hs (cur_stack A h)) noV) (Or.inl hs), ac.mem]
    exact (writeMem_kept he A big initial z _ p hs noCtx noZero).trans (mF_outside_scratch he A big noScr hs)
  obtain ⟨fn, Lend, final⟩ := finish_write_result he A big measured hWrite roomFits cr pr rx
    (by rw [rm]; exact preserved.1) (by rw [rm]; exact preserved.2) kept
  have segmentation := sgZero.trans (sgPrep.trans (sgDec.trans sgRet))
  have good := goodZero.append (goodPrep.append (out.good.append goodRet))
  refine ⟨fn, _, ⟨segmentation.walk final.walk, good.append final.good, ?_, final.back, final.res, final.kept⟩⟩
  have ls := out.steps
  have lend := final.len
  simp only [List.length_append, List.length_cons]
  omega

/-- Exact equality from the bounded decoder's strengthened byte theorem. -/
theorem equal_of_keep (keep : DecoderKeep) : spec.Equal .arm64 stepBound machine :=
  equal_of_write Ssz.ARM64.ssz_decode_value.equalB Ssz.ARM64.ssz_decode_value.errNZ
    (write_tail_of_keep Ssz.ARM64.ssz_decode_value.equalB keep)

end Ssz.ARM64.ssz_deserialize
