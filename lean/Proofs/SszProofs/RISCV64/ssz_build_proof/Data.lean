import SszProofs.RISCV64.ssz_build_proof.Spine10
import SszProofs.RISCV64.ssz_build_proof.Level3

/-! `ssz_build_proof`: the data part of a level against `proofData` (`dataRun`, label 35 on). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)

local notation "ofN" => BitVec.ofNat 64

/-- The bound of the data part of a level. -/
abbrev DBb (f : Nat) : Nat := 64 * (60 + sub12) + TTb f + 10

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Label 35 on: the data tree or the spine of a level of fuel `f + 1`. -/
theorem dataRun (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0xc78)
    (hl : P = 1 → acc.length = used) (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Reach b e m a P acc (proofData (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) (dD m a - used))
      (DBb f) u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have dl := dD_lt m a
  rw [proofData]
  by_cases hd : (refL m a i s).depth = depthSpine
  · rw [if_pos hd]
    obtain ⟨t, A, g, q, ht⟩ := spine_entry ent adm (by omega) hs h pc hl hd
    have := spineRun ent adm hb hbig IH hlev (dD m a - used) used 0 acc t rfl h.usedLe ht
    rw [Ssz.Reference.spineLo_zero, Nat.mul_zero] at this
    have hr : (dD m a - used) * (60 + sub12) ≤ 64 * (60 + sub12) := Nat.mul_le_mul_right (60 + sub12) (show dD m a - used ≤ 64 by omega)
    exact (Reach.pre g q (fun c hc => absurd hc List.not_mem_nil) this).mono (by unfold DBb TTb; omega)
  · rw [if_neg hd]
    obtain ⟨t, A, g, q, h36⟩ := tree_entry ent adm (by omega) hs h pc hl hd
    have := treeTailG ent adm hb hbig IH h36 hlev
    exact (Reach.pre g q (fun c hc => absurd hc List.not_mem_nil) this).mono (by unfold DBb TTb; omega)

end

end Ssz.RISCV64.ssz_build_proof
