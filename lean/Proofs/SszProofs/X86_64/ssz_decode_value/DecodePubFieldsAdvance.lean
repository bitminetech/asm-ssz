import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSuffix
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSetup

/-! A successful fixed-field child advances the actual first-pass invariant. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

set_option maxHeartbeats 4000000 in
theorem fixed_field_advance {e : Env} {m : Bytes} {a : Args} {orig setup child ret : Cpu}
    {V W : Nat → Val} {s p next : DState} {base k : Nat} {f : TypeField}
    (h : Setup e m a) (L : P41 e m a orig V base p k s)
    (lt : k < (fsl m a).length) (fld : f = (fsl m a)[k]) (fixed : fieldVariable (fsl m a)[k] = false)
    (C : FixedFieldChildAt e m a setup child W k base f s)
    (dst : setup.regs.get .r14 = nv base) (scopeReg : setup.regs.get .rbp = nv (scope m a))
    (localEq : ∀ d ∈ [0x48, 0x58, 0x60, 0x68], W d = V d)
    (AC : AfterCall e m a child ret 1014 f.node ⟨base + f.memOffset, base, formPlace⟩ (nodeRec (D m a) f.node).sszSize s)
    (good : kid m a f.node ⟨base + f.memOffset, base, formPlace⟩ (nodeRec (D m a) f.node).sszSize s = .ok next)
    (rax : ret.regs.get .rax = 0) (cu : CurAt e m a ret next) :
    ∃ t u W', DPiece e m a ret u t 4 ∧ P41 e m a u W' base p (k + 1) next ∧
      t.map Prod.snd = [i1019, i1022, i1028, i1034] ∧
      accessList (observe ret (t.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
  have F := h.pf_after C.fs AC cu
  obtain ⟨t, u, P, G, ip, regs, I, O⟩ := fixed_field_next_suffix h F AC.rip rax
  have retDst : ret.regs.get .r14 = nv base := by
    rw [AC.regs .r14 (by simp [calleeSaved]), C.baseReg, dst]
  have retScope : ret.regs.get .rbp = nv (scope m a) := by
    rw [AC.regs .rbp (by simp [calleeSaved]), C.scopeReg, scopeReg]
  have X := good
  rw [fld] at X
  have ⟨nPos, nEnc⟩ := PF.fix_child h.entry L.hF lt fixed L.pass X
  refine ⟨t, u, _, P, ⟨G, ip, L.hF, by rw [← PF.fsl_len]; exact Nat.succ_le_of_lt lt, ?_, ?_, nEnc, ?_, ?_, ?_, ?_, ?_, ?_⟩, I, O⟩
  · rw [pass_succ lt L.pass, if_neg (by simpa [fixed])]
    exact X
  · rw [PF.sum_succ (D m a) lt, ← Nat.add_assoc, ← L.pos]
    exact nPos
  · rw [regs, retDst]
  · rw [regs, retScope]
  · simp only [upd_same]
    rw [localEq 0x48 (by decide), L.l48, PF.nv_addl, PF.fa_succ]
  · simp [upd, localEq 0x58 (by decide), L.l58]
  · have same : fv m a (k + 1) = fv m a k := by rw [fv_succ lt, if_neg (by simp [fixed])]
    simp [upd, localEq 0x60 (by decide), L.l60, same]
  · simp [upd, localEq 0x68 (by decide), L.l68]

end Ssz.X86_64.ssz_decode_value.DecodePub
