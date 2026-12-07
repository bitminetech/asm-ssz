import SszProofs.RISCV64.ssz_deserialize.WriteReference

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.Baseline
open Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame

/-- The writes following the zero fill replace the slot's value address and form, and set
the write bit and cursor. The descriptor and shared read buffers are preserved. -/
theorem writeTopSetup {m before after : Memory} {d ctx sl c start count oldNext v nx : Nat}
    (hs : TopSetup m before d ctx sl c start count 0 oldNext)
    (desc : AgreeOn (descriptorBytes m d) m after)
    (enc : AgreeOn (Within start count) m after)
    (nodes : ctxNodes after ctx = ctxNodes before ctx)
    (fields : ctxFields after ctx = ctxFields before ctx)
    (sha : ctxSha after ctx = ctxSha before ctx)
    (zero : ctxZero after ctx = ctxZero before ctx)
    (Sha : ShaList after (ctxSha before ctx)) (Zero : ZeroTable after (ctxZero before ctx))
    (mode : ctxWrite after ctx = 1)
    (endAddr : ctxEnd after ctx = start + count)
    (slotP' : slotP after sl = v) (slotB' : slotB after sl = v)
    (form : slotForm after sl = (deSlot (descriptorAt m d) v).form)
    (scope : slotScope after sl = count)
    (pos : HoldsU64 after c start) (next : HoldsU64 after (c + 8) nx)
    (nextFixed : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 →
      nx = v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize) :
    TopSetup m after d ctx sl c start count v nx := by
  have hbefore := descSame_of_agree hs.valid hs.desc
  have hafter := descSame_of_agree hs.valid desc
  obtain ⟨ha, hf, hn, hfields, _, _, _⟩ := hs.ctxOk
  have ctxFor : CtxFor after ctx d := by
    refine ⟨ha, hf, ?_, ?_, sha ▸ Sha, zero ▸ Zero, Or.inr mode⟩
    · rw [nodes, hn, hbefore.nodesOffset, hafter.nodesOffset]
    · rw [fields, hfields, hbefore.fieldsOffset, hafter.fieldsOffset]
  have shared : ApartFromShared after ctx d c 16 := by
    unfold ApartFromShared
    rw [hafter.size, ← hbefore.size, sha, zero]
    exact hs.cShared
  have hslt : slotAt after sl = deSlot (descriptorAt m d) v := by
    obtain ⟨hb, hp⟩ := deSlot_bp (descriptorAt m d) v
    unfold slotAt
    rw [slotP', slotB', form]
    generalize deSlot (descriptorAt m d) v = t at hb hp ⊢
    cases t
    simp_all
  exact ⟨hs.valid, desc, enc, ctxFor, endAddr, hslt, scope, hs.sl8, hs.slFits,
    hs.c8, hs.cFits, hs.cSl, shared, hs.cEnc, pos, next, nextFixed, hs.fits, hs.count64, hs.end56, hs.descEnd⟩

end Ssz.RISCV64.ssz_deserialize
