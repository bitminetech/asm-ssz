import SszProofs.RISCV64.ssz_subtree_root.Close5

/-! `ssz_subtree_root`: after the closing loop (label 50): `out := h` when pending, else
`out := frontier[depth]` (`pathEnd`), to offset 0x65e. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier closeRun valueLevel)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The end state at 0x65e, before the result is stated. -/
structure AtE (b : Nat) (e : Env) (m : Bytes) (a : Args) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x65e
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  auth : Auth e.cpu.mem u.mem
  chg : Chg b e (writable m a) m u.mem
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => u.mem.read8 p) a.level)
  ws : workSize (fun p => u.mem.read8 p) a.work = workSize m a.work

/-- The end state after a copy into `out`. -/
theorem atE_of (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {s t : CPU} (R9 : Regs9 e m a t)
    (M : MemOk b e m a s.mem) (pc : t.pc = e.base + ofN 0x65e)
    (au : Auth e.cpu.mem t.mem) (chg : Chg b e (writable m a) m t.mem)
    (tkeep : ∀ p, ¬Within a.out 32 p → t.mem.read8 p = s.mem.read8 p) : AtE b e m a t := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have F := facts ent adm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, h13, -⟩ := id ent
  refine ⟨pc, R9.sp, R9.r8, R9.r27, ?_, au, chg, ?_, ?_⟩
  · intro k hk
    rw [← M.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => tkeep _ (fun hw =>
      wr_notStack adm (Or.inl hw) (frame_stack hb (slot_frame big hk hi))))
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => s.mem.read8 p) (fun i hi => tkeep _ ?_)]
    · exact M.walk
    · have lF := F.lF
      have hp : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
      intro hw; unfold Within at hw; rw [hp] at hw
      unfold Apart levelSize at h13; omega
  · refine Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => s.mem.read8 p) (fun i hi => tkeep _ ?_)) M.wsize
    obtain ⟨-, ht⟩ := ws_byte ent hi
    have LY := lay ent
    have eS : sz m a = workSize m a.work := rfl
    intro hw; unfold Within at hw; rw [ht] at hw
    unfold Apart at h11; omega

/-- **The end of the run's data part.** -/
theorem pathEnd (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {F1 : Frontier} {c0 : Bool × ByteArray}
    {p : Bool} {u : CPU} (h : AtC b e m a F1 c0 (dp m a) p u) :
    ∃ v A n, Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 14 ∧ AtE b e m a v ∧
      rootAt (fun q => v.mem.read8 q) a.out = (if p then Hm m a u.mem else F1 (dp m a)) ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have F := facts ent adm
  have d64 := F.d64
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := id ent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := id ent
  unfold Apart at h11
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN (dp m a))])) u :=
    stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN (dp m a))])) 0x610 []
      (regsOf (cv e m a ++ [(24, ofN (dp m a))])) [.fetch (e.base + ofN 0x5c0) 4] 1 :=
    q1 hf (brT (c := .geu) (vx := ofN (dp m a)) (vy := ofN (dp m a)) at_110 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true (Nat.le_refl _)) (by decide))
  have C := B.trans (q2 hf (load at_160 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm hb 0x8 (by decide)).1)
  have hpl := placed_of_chg adm h.mem.auth h.mem.chg
  have hD : ∀ q, Within a.out 32 q → writable m a q := fun q hq => Or.inl hq
  cases p with
  | true =>
    have C2 := C.trans (q1 hf (brT (c := .ne) (vx := pw true) (vy := 0) at_162 (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x63e) (by decide)))
    obtain ⟨s, g1, st⟩ := C2.1 hpl u st0
    have hsm : s.mem = u.mem := st.mem
    have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold cv; wkr) rfl rfl h.regs
    obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
      (src := 26) (dst := 22) (by decide) (by decide) at_18e at_192 at_196 at_19a at_19e at_1a2 at_1a6 at_1aa R9s.s10 R9s.s6
      (by omega) F.oF (by have := F.w8; omega) F.oA (by omega)
      (fun q hq => Or.inr (inWork ent (hN_in ent).1 (hN_in ent).2 hq)) hD
      (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
    refine ⟨t, _, _, (Seg.lift h.mem.auth g1).trans g3, ?_, by omega,
      atE_of ent adm hb (Regs9.copy R9s treg) (by rw [hsm]; exact h.mem) (by rw [tpc]) tau tchg tkeep, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact C2.2 x hx
      · exact q3 x hx
    · rw [troot, hsm]; rfl
    · intro i hi
      have lF := F.lF
      have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
      have ho : ¬Within a.out 32 (addr (a.level + i)) := fun ho => by
        unfold Apart levelSize at h13; unfold Within at ho hw; omega
      rw [tkeep _ ho, hsm]
  | false =>
    have C2 := (((C.trans (q1 hf (brF (c := .ne) (vx := pw false) (vy := 0) at_162 (by imgS) (by decide) rfl rfl
      (by decide)))).trans
      (q1 hf (slliR at_166 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 hf (addR at_16a (by imgS) (by decide) rfl (by decide) rfl rfl)))
    obtain ⟨s, g1, st⟩ := C2.1 hpl u st0
    have hsm : s.mem = u.mem := st.mem
    have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold cv; wkr) rfl rfl h.regs
    have r6 : s.reg 6 = ofN (fr a (dp m a)) := (st.known 6 _ rfl).trans (frv ent (Nat.le_refl _))
    have hfr := fr_in ent (Nat.le_refl (dp m a))
    have e1 : fr a (dp m a) = a.work + 8 + 32 * dp m a := rfl
    obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
      (src := 6) (dst := 22) (by decide) (by decide) at_16c at_170 at_174 at_178 at_17c at_180 at_184 at_188 r6 R9s.s6
      (by omega) F.oF (by have := F.w8; omega) F.oA (by omega)
      (fun q hq => Or.inr (inWork ent hfr.1 hfr.2 hq)) hD
      (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
    have R9t := Regs9.copy R9s treg
    have st1 : St Tr e.base t (0x61c + 32) [] (regsOf (cv e m a)) t := stOf tpc (cv_holds R9t)
    have J : RQ Tr e.base t (Q b e m a) (0x61c + 32) [] (regsOf (cv e m a)) 0x65e [] (regsOf (cv e m a))
        [.fetch (e.base + ofN (0x61c + 32)) 2] 1 :=
      q1 hf (jumpR at_18c (by imgS) (by decide) (T := 0x65e) (by decide))
    obtain ⟨v, g4, stv⟩ := J.1 (placed_of_chg adm tau tchg) t st1
    have hvm : v.mem = t.mem := stv.mem
    have atE := atE_of ent adm hb (s := s) (t := v) (Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl R9t)
      (by rw [hsm]; exact h.mem) stv.pc (by rw [hvm]; exact tau) (by rw [hvm]; exact tchg)
      (fun q hq => by rw [hvm]; exact tkeep q hq)
    refine ⟨v, _, _, ((Seg.lift h.mem.auth g1).trans g3).trans (Seg.lift tau g4), ?_, by omega, atE, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact C2.2 x hx
        · exact q3 x hx
      · exact J.2 x hx
    · show rootAt (fun q => v.mem.read8 q) a.out = F1 (dp m a)
      rw [hvm, troot, hsm, ← h.front, Fm_at (Nat.le_refl _)]
    · intro i hi
      have lF := F.lF
      have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
      have ho : ¬Within a.out 32 (addr (a.level + i)) := fun ho => by
        unfold Apart levelSize at h13; unfold Within at ho hw; omega
      rw [hvm, tkeep _ ho, hsm]

end

end Ssz.RISCV64.ssz_subtree_root
