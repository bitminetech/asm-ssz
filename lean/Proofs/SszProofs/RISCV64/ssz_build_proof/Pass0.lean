import SszProofs.RISCV64.ssz_build_proof.Start

/-! `ssz_build_proof`: the run from the entry to label 30 of pass 0 (`start`) when the index is
at least 2 and the scratch check passes: the head, SETUP_CTX, the log2 loop and `pass` := 0. -/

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
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxRecDepth 100000 in
/-- The code from the entry to label 30 of pass 0, as one `RQ`. -/
theorem toL30 (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x1880 [] (view0 a e.cpu) 0x192a (W0 e m a) (view30 m a e) A
      (4 * dD m a + 57) := by
  obtain ⟨A0, R0⟩ := toCheck ent adm hb h0 h1
  obtain ⟨A1, R1⟩ := ctxA ent adm hb hbig
  obtain ⟨A2, R2⟩ := ctxB ent adm hbig
  obtain ⟨A3, R3⟩ := logLoop (b := b) (e := e) (W := enterWrites e.cpu ++ scrW e.base m a) h0 (dD m a + 1) 0
    (by omega)
  have C := ((((R0.trans (brBig hbig)).trans R1).trans R2).trans logStart).trans R3
  have C' := RQ.weaken C (R2 := view30 m a e) (by unfold viewL view30; rw [s8_fin]; wkr)
  obtain ⟨sa, sc, sq⟩ := st_fr adm hb (Ssz.RISCV64.Bytes.Auth.refl _) (k := 56) (by omega) (by omega)
    (ad := sp1 e + 0x38) rfl
  have C2 := C'.trans (q2 hfq' (storeZ at_a8 (by imgB) (by decide) rfl sa sc) sq)
  exact ⟨_, rqCast C2 (by omega)⟩

/-- From the entry to label 30 of pass 0. -/
theorem start (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hbig : ¬scr m a < nScr m a) :
    ∃ u A, Seg e.base e.cpu.mem e.cpu 0 u 0 A (4 * dD m a + 57) [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      At30 b e m a 0 u := by
  have F := facts ent adm
  have hs := big_scr ent.1.1 hbig
  have sF := F.sF
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by unfold scr at hs sF; omega
  obtain ⟨A, R⟩ := toL30 ent adm hb h0 h1 hbig
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  have chg : Chg b e (writable m a) m u.mem := by
    rw [su.mem]
    refine Chg.writesW (Chg.entry adm) (fun w hw i hi => ?_)
    rcases w0_in adm hb hF w hw i hi with h | h
    · exact Or.inl h
    · exact Or.inr (inScr_w (by omega) h)
  refine ⟨u, A, g, R.2, ⟨su.pc, su.known 2 _ rfl, su.known 9 _ rfl, su.known 19 _ rfl, su.known 20 _ rfl,
    su.known 21 _ rfl, su.known 22 _ rfl, su.known 23 _ rfl, su.known 24 _ rfl, su.frame 8 rfl, su.frame 27 rfl,
    su.mem ▸ inv0 ent adm hb hbig, ?_, by omega, fun h => absurd h (by omega), su.auth,
    placed_of_chg adm su.auth chg, chg⟩⟩
  rw [su.mem]
  unfold W0
  exact Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (fun w hw => absurd hw List.not_mem_nil)

end

end Ssz.RISCV64.ssz_build_proof
