import SszProofs.RISCV64.ssz_build_proof.NextC2
import SszProofs.RISCV64.ssz_build_proof.Seg70

/-! `ssz_build_proof`: the call of `ssz_child_level` ends at a gap (`PATH_INTO_GAP`): `bnez a0` jumps to
LEAVE (0xd58 to 0xe60). -/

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

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {q : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The call of `ssz_child_level` at a gap: `PATH_INTO_GAP` at LEAVE. -/
theorem child_gap (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtC b e m a P lv w i s used acc q v)
    (hg : Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = true) :
    ∃ t A n cs, Seg e.base e.cpu.mem v 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 2 + cst.cl ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ ExitSt b e m a 0x1b t := by
  have C := h.cr
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, osaved, osp, inv1, au1, pl1, chg1, hch1, fw1, hgA, -⟩ :=
    callC ent adm (by omega) hbig h
  have h10 := hgA hg
  have RB : RQ Tr e.base out (Q b e m a) 0xd58 [] (Function.update (viewK m a e lv w used) 10 (some (ofN 0x1b)))
      0xe60 [] (Function.update (viewK m a e lv w used) 10 (some (ofN 0x1b))) _ 1 :=
    q1 hfq (brT (T := 0xe60) at_248 (by imgB) (by decide) rfl rfl (by decide) (by decide))
  obtain ⟨t, g2, st2⟩ := RB.1 pl1 out (stN h opc osaved osp h10)
  have hm : t.mem = out.mem := st2.mem
  refine ⟨t, A1 ++ _, n1 + 1, cs1 ++ [], g1.trans (Seg.lift au1 g2), ?_, by omega, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact q1' x hx
    · exact RB.2 x hx
  · intro c hc
    rw [List.append_nil] at hc
    exact hc1 c hc
  · refine ⟨st2.pc, st2.known 2 _ ?_, by rw [st2.frame 8 rfl, osaved 8 (by decide), C.r8],
      by rw [st2.frame 27 rfl, osaved 27 (by decide), C.r27], st2.known 10 _ rfl, hm ▸ inv1,
      LocalCallL.Auth.trans au1 st2.auth, hm ▸ pl1, hm ▸ chg1⟩
    rw [Function.update_of_ne (show (2 : Reg) ≠ 10 by decide)]; rfl

end

end Ssz.RISCV64.ssz_build_proof
