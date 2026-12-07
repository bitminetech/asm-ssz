import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanTail

/-! The observed NEXT_END result identifies the reference span bounds. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

structure FieldSpanBounds (e : Env) (m : Bytes) (a : Args) (z : Cpu) (p : DState)
    (f0 : TypeField) (rest : List TypeField) (i q : Nat) (f : TypeField) : Prop where
  qlt : q < (f0 :: rest).length
  start : u32At m (p.pos + f.sszOffset) = u32At m (p.pos + ((f0 :: rest)[q]'qlt).sszOffset)
  stopReg : z.regs.get .r9 = nv (stopOf m p.pos (scope m a) (f0 :: rest) q)
  stopFit : stopOf m p.pos (scope m a) (f0 :: rest) q < 2 ^ 64
  last : z.regs.get .r8 = 0 ↔ q + 1 = (f0 :: rest).length
  next : ¬q + 1 = (f0 :: rest).length → ∃ j, ∃ hj : j < (fsl m a).length, i < j ∧ fieldVariable (fsl m a)[j] = true ∧
    (∀ (l : Nat) (hl : l < (fsl m a).length), i < l → l < j → fieldVariable (fsl m a)[l] = false) ∧
    z.regs.get .r8 = nv (fa m a j)

set_option maxHeartbeats 5500000 in
theorem field_span_bounds {e : Env} {m : Bytes} {a : Args} {u w z : Cpu}
    {V : Nat → Val} {v i0 i q : Nat} {p s : DState} {f0 f : TypeField} {rest : List TypeField}
    (h : Setup e m a) (kind : (nd m a).kind = kindContainer)
    (P : P47 e m a u V v p s f0 rest i0 i q) (E : NextEndResult e m a u w V p s i 1097)
    (O : FieldSpanRead e m a w z V v p s i f) (hf : (fsl m a)[i]'P.hP.1 = f) :
    FieldSpanBounds e m a z p f0 rest i q f := by
  have hq : q < (f0 :: rest).length := posF_lt P.hP
  have current : (f0 :: rest)[q] = f := (posF_get P.hP hq P.hP.1).trans hf
  have start : u32At m (p.pos + f.sszOffset) = u32At m (p.pos + (f0 :: rest)[q].sszOffset) := by rw [current]
  rcases E.out with ⟨j, hj, hij, hvj, hfj, r8, r9⟩ | ⟨hall, r8, r9⟩
  · have hlt := posF_lt (posF_next P.hP hj hij hvj hfj)
    have hfaj := PF.fa_ge h.entry j
    have fit : fa m a j < 2 ^ 64 := by
      have hjl : j < (nd m a).length := by rw [← PF.fsl_len]; exact hj
      have := PF.fa_lt_end h.entry kind hjl
      have := (PF.fend h.entry kind).1
      omega
    have x8 := O.r8.trans r8
    have x9 := O.r9.trans r9
    have stop := (PF.stop_found (m := m) P.hP hj hij hvj hfj p.pos (scope m a)).symm
    have stopReg : z.regs.get .r9 = nv (stopOf m p.pos (scope m a) (f0 :: rest) q) :=
      x9.trans (congrArg nv stop)
    have stopFit : stopOf m p.pos (scope m a) (f0 :: rest) q < 2 ^ 64 := by
      rw [← stop]
      have := PF.u32_lt m (p.pos + (fsl m a)[j].sszOffset)
      omega
    refine ⟨hq, start, stopReg, stopFit, ⟨?_, ?_⟩, fun _ => ⟨j, hj, hij, hvj, hfj, x8⟩⟩
    · intro zero
      have nzero := (PF.nv_zero fit).mp (x8.symm.trans zero)
      omega
    · intro eq
      omega
  · have last := posF_last P.hP hall
    have x8 := O.r8.trans r8
    have x9 := O.r9.trans r9
    have stop := (PF.stop_none (m := m) P.hP hall p.pos (scope m a)).symm
    exact ⟨hq, start, x9.trans (congrArg nv stop), by rw [← stop]; exact sc_lt m a,
      ⟨fun _ => last, fun _ => x8⟩, fun hno => (hno last).elim⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
