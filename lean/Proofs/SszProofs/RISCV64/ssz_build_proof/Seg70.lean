import SszProofs.RISCV64.ssz_build_proof.Ld

/-! `ssz_build_proof` at label 70 (0x1a6e), the end of a pass: in pass 1 the status `SSZ_OK`
(`seg70_ok`); in pass 0 the branch size check (`seg70_small`, `BUFFER_TOO_SMALL`) or the
header words `offset` := 24, `count` := D, `pass` := 1 and the jump back to label 30
(`seg70_next`). `ExitSt` is the state at LEAVE before its result is known. -/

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
open Ssz.RISCV64.FrameMacros (slot savedReg)

local notation "ofN" => BitVec.ofNat 64

/-- The state at LEAVE with status `st`, before its result is known. -/
structure ExitSt (b : Nat) (e : Env) (m : Bytes) (a : Args) (st : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x1aac
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  a0 : u.reg 10 = ofN st
  inv : Inv b e m a u.mem
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem

theorem ExitSt.atL {b : Nat} {e : Env} {m : Bytes} {a : Args} {st : Nat} {u : CPU} (h : ExitSt b e m a st u)
    (res : result m a st (fun p => u.mem.read8 p)) : AtL b e m a st u :=
  ⟨h.pc, h.sp, h.r8, h.r27, h.a0, h.inv.slots, h.auth, h.placed, h.chg, res⟩

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- A run from a `Cr` state to LEAVE with no store gives an exit state. -/
theorem exit_of (h : Cr b e m a P lv w i s used acc u) {N : Nat} {R : Regs} {t : CPU} {c : Nat}
    (st : St Tr e.base u N [] R t) (hN : N = 0x1aac) (h2 : R 2 = some (sp1 e)) (h10 : R 10 = some (ofN c)) :
    ExitSt b e m a c t := by
  have hm : t.mem = u.mem := st.mem
  refine ⟨by rw [st.pc, hN], st.known 2 _ h2, (st.frame 8 rfl).trans h.r8, (st.frame 27 rfl).trans h.r27,
    st.known 10 _ h10, hm ▸ h.inv, LocalCallL.Auth.trans h.auth st.auth, hm ▸ h.placed, hm ▸ h.chg⟩

set_option maxRecDepth 100000 in
/-- Pass 1 at label 70: status `SSZ_OK`. -/
theorem seg70_ok (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a 1 lv w i s used acc u)
    (pc : u.pc = e.base + ofN 0x1a6e) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 4 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ ExitSt b e m a 0 t ∧ t.mem = u.mem := by
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 1 := h.pass
  have R : RQ Tr e.base u (Q b e m a) 0x1a6e [] (viewK m a e lv w used) 0x1aac [] _ _ 4 :=
    (((q2 hfq (load (R := viewK m a e lv w used) at_1ee (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1').trans
      (q1 hfq (brT (T := 0x1a92) at_1f0 (by imgB) (by decide) rfl rfl (by decide) (by decide)))).trans exOkG)
  obtain ⟨t, g, st⟩ := R.1 h.placed u (h.start pc)
  exact ⟨t, _, Seg.lift h.auth g, R.2, exit_of h st rfl rfl rfl, st.mem⟩

/-- The branch size word, as a load from a `Cr` state. -/
theorem ldB (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) :
    (ofN a.branch + 0x0).toNat % 8 = 0 ∧ u.mem.canRead (ofN a.branch + 0x0) 8 = true ∧
      (writes u.mem []).read64 (ofN a.branch + 0x0) = ofN (branchSize m a.branch) ∧
      Q b e m a (.read (ofN a.branch + 0x0) .double) :=
  ldInv adm h.inv h.auth (rd_branch ent) (W := []) (fun w hw => absurd hw List.not_mem_nil) (add0 _)

theorem need_val (m : Bytes) (a : Args) : ofN (dD m a) <<< (5 : BitVec 6).toNat + 0x18 = ofN (32 * dD m a + 24) := by
  have := dD_lt m a
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq]
  have : (0x18 : Addr).toNat = 24 := rfl
  rw [this]
  rw [Nat.mod_eq_of_lt (show dD m a < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (show dD m a * 2 ^ 5 < 2 ^ 64 by omega)]
  omega

set_option maxRecDepth 100000 in
/-- Pass 0 at label 70, the branch size word and the check. -/
theorem r70 (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a 0 lv w i s used acc u) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x1a6e [] (viewK m a e lv w used) 0x1a7e []
      (Function.update (Function.update (Function.update (Function.update (viewK m a e lv w used) 5 (some (ofN 0))) 6
        (some (ofN (branchSize m a.branch)))) 7 (some (ofN (dD m a) <<< (5 : BitVec 6).toNat))) 7
        (some (ofN (32 * dD m a + 24)))) A 5 := by
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 0 := h.pass
  obtain ⟨l2, c2, v2, q2'⟩ := ldB ent adm h
  exact ⟨_, ((((q2 hfq (load (R := viewK m a e lv w used) at_1ee (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1').trans
    (q1 hfq (brF at_1f0 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q2 hfq (load at_1f4 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hfq (slliR at_1f8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiRv at_1fc (by imgB) (by decide) rfl (by decide) rfl (need_val m a)))⟩

set_option maxRecDepth 100000 in
/-- Pass 0 at label 70, the branch is too small: status `BUFFER_TOO_SMALL`. -/
theorem seg70_small (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a 0 lv w i s used acc u)
    (pc : u.pc = e.base + ofN 0x1a6e) (hsm : branchSize m a.branch < 24 + 32 * dD m a) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 8 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ ExitSt b e m a 1 t := by
  obtain ⟨A0, R0⟩ := r70 ent adm hb h
  have := dD_lt m a
  have R := (R0.trans (q1 hfq (brT (T := 0x1a96) at_1fe (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ltu (x := branchSize m a.branch) (y := 32 * dD m a + 24) (u64_lt _ _) (by omega)]; exact decide_eq_true (by omega)) (by decide)))).trans exSmallG
  obtain ⟨t, g, st⟩ := R.1 h.placed u (h.start pc)
  exact ⟨t, _, Seg.lift h.auth g, R.2, exit_of h st rfl rfl rfl⟩

end

end Ssz.RISCV64.ssz_build_proof
