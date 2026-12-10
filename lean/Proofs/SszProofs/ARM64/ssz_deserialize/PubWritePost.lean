import SszProofs.ARM64.ssz_deserialize.PubFinishReturn
import SszProofs.ARM64.ssz_deserialize.WriteRun
import SszProofs.ARM64.ssz_deserialize.WriteBytes
import SszProofs.ARM64.ssz_deserialize.WriteResult

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

section
variable {e : Env} {m : Bytes} {a : Args} {u t s f pre : State} {size : Nat}

/-- The accepted second call checks the encoded end and follows its exact return trace. -/
theorem writePost (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (written : writtenExtent m a = size)
    (extent : size ≤ valueExtent m a) {st : DState}
    (hWrite : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (ac : AtCall e.base e.state pre s (writeCallPC m a) (writeCallMem e.state t.mem (writeRoot m a)))
    (regs : s.readReg64 (.gpr 25#5) = rZ e.state ∧ s.readReg64 (.gpr 24#5) = kindW e.state ∧
      s.readReg64 (.gpr 19#5) = cA e.state ∧ s.readReg64 (.gpr 20#5) = nodeA e.state)
    (wrC : ∀ p, DecodeValue.writable (fun q => s.mem.read8 q) (dArgsFor m a e.state (topRoom (DD m a) size)) p →
      Ssz.Layout.Within (curN e.state) 16 p ∨ Ssz.Layout.Within a.value size p)
    {bl : Event} {events : List Event}
    (out : DOutFor e m a (topRoom (DD m a) size) s f (writeCallPC m a) bl events) :
    ∃ r, Walk e.base e.sha (ret e) f r
      (writeReturnEvents e.base (S0 e.state) (cA e.state) (nodeA e.state) (kindW e.state) (rootNode m a.type).sszSize ++
       leaveTrace e.base 9616 (S0 e.state) 160) := by
  have ts := write_top_setup he A big g z written extent
  have hm : (fun p => s.mem.read8 p) = writeBytes e m a t := by funext p; rw [ac.mem]
  have verdict := top_result (room := topRoom (DD m a) size) ts (f.readReg64 (x 0)).toNat
    (fun p => f.mem.read8 p) (by rw [← hm]; exact out.res)
  rw [topWalk_ok hWrite] at verdict
  unfold Verdict at verdict
  have status : f.readReg64 (x 0) = 0#64 := BitVec.eq_of_toNat_eq verdict.1
  have endAddr : cA e.state + 0x18#64 = BitVec.ofNat 64 (a.scratch + 120) := by
    rw [cA_add, rS_add A]
  have need := big_size he big
  have hf := (scr_fit he).1
  have sep := he.2.2.2.2.2.2.1
  have scratchNoStack : ∀ p, Ssz.Layout.Within (a.scratch + 120) 8 p → ¬stack e p := by
    intro p h
    apply notStack A (Or.inr (Or.inr ?_))
    unfold scratchBytes Ssz.Layout.Within at *
    omega
  have beforeEnd : s.mem.read64 (cA e.state + 0x18#64) = BitVec.ofNat 64 (startN m a + byteListCount m a.serialized) := by
    have word := callMem_ctx he A big t.mem (writeRoot m a)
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
    · unfold Ssz.Layout.Apart at sep
      unfold Ssz.Layout.Within at inScratch value
      omega
  have afterPos : (f.mem.read64 (S0 e.state + 0x80#64)).toNat = st.pos := by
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
  obtain ⟨r, retPath, cr, pr, _, _⟩ := at_write_leave_trace he A big out.ctx pReturn status
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.2.1)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.2.2)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.2.1)
    ((out.regs _ (Or.inr ⟨by decide, by decide⟩)).trans regs.1) tailCheck
  have lo : LeaveOk e.state (Wall e m a) :=
    leave_ok A (Wc := writable m a) (B := 4384) (fun p hw hs => notStack A (Or.inr hw) hs)
  obtain ⟨next, walk, _⟩ := tail_end cr pr lo
  exact ⟨next, retPath.1.walk walk⟩

end
end Ssz.ARM64.ssz_deserialize
