import SszProofs.RISCV64.ssz_build_proof.PubFin

/-! `ssz_build_proof` public trace: the run from the entry to label 30 of pass 0 with an exact access
list (`logAcc`: the shift loop; `toL30T_acc`: the whole run), and the same for `start` (`startT`). -/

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
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.PubExtract
open Ssz.RISCV64.Seg (Seg Done)

local notation "ofN" => BitVec.ofNat 64

/-- The accesses of one turn of the shift loop. -/
def logTurnA (base : Addr) : List Access :=
  [.fetch (base + ofN 0x90c) 4, .fetch (base + ofN 0x910) 4, .fetch (base + ofN 0x914) 2,
    .fetch (base + ofN 0x916) 2]

/-- The accesses of the shift loop with `d` turns left. -/
def logAcc (base : Addr) : Nat → List Access
  | 0 => [.fetch (base + ofN 0x90c) 4]
  | d + 1 => logTurnA base ++ logAcc base d

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {W : List (Addr × Addr)}

/-- The shift loop with its exact accesses. -/
theorem logLoopT (h0 : index m a ≠ 0) : ∀ d k, k + d = dD m a + 1 →
    RQ Tr e.base e.cpu (Q b e m a) 0x90c W (viewL m a e k) 0x918 W (viewL m a e (dD m a + 1)) (logAcc e.base d)
      (4 * d + 1) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = dD m a + 1 := by omega
    subst hk'
    exact logEnd (Nat.div_eq_of_lt Nat.lt_log2_self)
  | succ d ih =>
    intro k hk
    have hp : 2 ^ k ≤ index m a :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by unfold dD at hk; omega)) (Nat.log2_self_le h0)
    have hne : index m a / 2 ^ k ≠ 0 := by
      have := Nat.div_pos hp (Nat.two_pow_pos k); omega
    exact rqCast ((logTurn hne).trans (ih (k + 1) (by omega))) (by omega)

set_option maxRecDepth 100000 in
/-- `toL30` with the exact accesses of the shift loop. -/
theorem toL30T (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x870 [] (view0 a e.cpu) 0x91a (W0 e m a) (view30 m a e) A
      (4 * dD m a + 57) := by
  have R0 := toCheck_acc ent adm hb h0 h1
  have R1 := ctxA_acc ent adm hb hbig
  have R2 := ctxB_acc ent adm hbig
  have R3 := logLoopT (b := b) (e := e) (W := enterWrites e.cpu ++ scrW e.base m a) h0 (dD m a + 1) 0
    (by omega)
  have C := ((((R0.trans (brBig hbig)).trans R1).trans R2).trans logStart).trans R3
  have C' := RQ.weaken C (R2 := view30 m a e) (by unfold viewL view30; rw [s8_fin]; wkr)
  obtain ⟨sa, sc, sq⟩ := st_fr adm hb (Ssz.RISCV64.Bytes.Auth.refl _) (k := 56) (by omega) (by omega)
    (ad := sp1 e + 0x38) rfl
  have C2 := C'.trans (q2 hfq' (storeZ at_a8 (by imgB) (by decide) rfl sa sc) sq)
  exact ⟨_, rqCast C2 (by omega)⟩

extract_lists toL30T as toL30T_acc

/-- `start` with the exact accesses. -/
theorem startT (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hbig : ¬scr m a < nScr m a) :
    ∃ u, Seg e.base e.cpu.mem e.cpu 0 u 0 (toL30T_acc_A (e := e) (m := m) (a := a)) (4 * dD m a + 57) [] ∧ At30 b e m a 0 u := by
  have F := facts ent adm
  have hs := big_scr ent.1.1 hbig
  have sF := F.sF
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by unfold scr at hs sF; omega
  have R := toL30T_acc ent adm hb h0 h1 hbig
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  have chg : Chg b e (writable m a) m u.mem := by
    rw [su.mem]
    refine Chg.writesW (Chg.entry adm) (fun w hw i hi => ?_)
    rcases w0_in adm hb hF w hw i hi with h | h
    · exact Or.inl h
    · exact Or.inr (inScr_w (by omega) h)
  refine ⟨u, g, ⟨su.pc, su.known 2 _ rfl, su.known 9 _ rfl, su.known 19 _ rfl, su.known 20 _ rfl,
    su.known 21 _ rfl, su.known 22 _ rfl, su.known 23 _ rfl, su.known 24 _ rfl, su.frame 8 rfl, su.frame 27 rfl,
    su.mem ▸ inv0 ent adm hb hbig, ?_, by omega, fun h => absurd h (by omega), su.auth,
    placed_of_chg adm su.auth chg, chg⟩⟩
  rw [su.mem]
  unfold W0
  exact Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (fun w hw => absurd hw List.not_mem_nil)

end

end Ssz.RISCV64.ssz_build_proof
