import SszProofs.RISCV64.ssz_verify_merkle_proof.Depth

/-! The three refusals of `ssz_verify_merkle_proof` (labels 81, 82, 83) and the
path to the `Branch` count check. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within gindexAt branchCount branchOffset u64At)
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc InTop)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

theorem log2_lt64 {g : Nat} (hg : g < 2 ^ 64) : Nat.log2 g < 64 := by
  by_cases h : g = 0
  · subst h; decide
  · exact (Nat.log2_lt h).mpr hg

theorem minus_one_add {L : Nat} (h : L < 64) :
    (0 : Addr) + 0xffffffffffffffff + BitVec.ofNat 64 (L + 1) = BitVec.ofNat 64 L := by
  bv_omega

theorem notStack_of_out (e : Env) {x n i : Nat} (st : StackOut (e.cpu.reg 2).toNat x n) (fit : x + n ≤ 2 ^ 64)
    (hi : i < n) (big : 704 ≤ (e.cpu.reg 2).toNat) : ¬Machine.stack bound e (BitVec.ofNat 64 (x + i)) := by
  unfold StackOut at st; unfold Machine.stack bound; bv_omega

/-- A u64 outside the stack region, read from a state whose memory there is as at entry. -/
theorem read64_out {e : Env} {m : Bytes} {c : CPU} (out : Out e m c) (mem : ∀ p, e.cpu.mem.read8 p = m p)
    {x : Nat} (notS : ∀ i, i < 8 → ¬Machine.stack bound e (BitVec.ofNat 64 (x + i))) :
    c.mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  rw [Ssz.RISCV64.Bytes.read64_eq e.cpu.mem c.mem _ (fun i hi => ?_), read64_u64 mem]
  rw [← BitVec.ofNat_add, out _ (notS i hi), mem]

def acc1 (base sp : Addr) (gindex g : Nat) : List Access :=
  preAcc0 base sp gindex ++ [.fetch (base + BitVec.ofNat 64 0x1aec) 4] ++
    [.fetch (base + BitVec.ofNat 64 0x1af0) 2, .fetch (base + BitVec.ofNat 64 0x1af2) 2] ++
    (depthAcc base (Nat.log2 g + 1) ++ [.fetch (base + BitVec.ofNat 64 0x1af4) 4])

def steps1 (g : Nat) : Nat := 13 + 1 + 2 + (4 * (Nat.log2 g + 1) + 1)

set_option maxHeartbeats 1000000 in
/-- From the entry to `beqz t1, 82f`, for a non-zero generalized index. -/
theorem stage1 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg0 : gindexAt m a.gindex ≠ 0) :
    ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 0 (acc1 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex))
        (steps1 (gindexAt m a.gindex)) [] ∧
      c.pc = e.base + BitVec.ofNat 64 0x1b00 ∧ c.reg 2 = fr (e.cpu.reg 2).toNat 0 ∧
      c.reg 19 = BitVec.ofNat 64 (gindexAt m a.gindex) ∧
      c.reg 6 = BitVec.ofNat 64 (Nat.log2 (gindexAt m a.gindex)) ∧
      (∀ x, x ≠ 2 → x ≠ 5 → x ≠ 6 → x ≠ 19 → c.reg x = e.cpu.reg x) ∧ Slots e c ∧ Out e m c := by
  have placed := adm.placed
  have sp := span
  have hg : gindexAt m a.gindex < 2 ^ 64 := u64At_lt m a.gindex
  obtain ⟨c, g0, p0, r2, r19, rx, sl, out⟩ := pre0 ent adm
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_f (N := 0x1aec) 0 placed g0.auth p0 (by omega) (by decide)
    Listed.at_1c (by simp only [Branch.taken]; rw [r19]; simp only [CPU.reg]; exact beq_ofNat_zero hg hg0)
  obtain ⟨t2, g2, p2, r_2, m2⟩ := Ssz.RISCV64.Ops.add (N := 0x1af0) (k := 2) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_20
  obtain ⟨t3, g3, p3, r_3, m3⟩ := Ssz.RISCV64.Ops.addi (N := 0x1af2) (k := 2) 0 placed g2.auth
    (pcN p2 (by decide)) (by omega) (by decide) Listed.at_22
  have t5 : t3.reg 5 = BitVec.ofNat 64 (gindexAt m a.gindex) := by
    rw [regKeep r_3 5 (by decide), regSet (by decide) r_2]; simp only [r1, r19]; simp [CPU.reg]
  obtain ⟨t4, g4, p4, r_4, rx4, m4⟩ := depthLoop placed g3.auth (pcN p3 (by decide)) t5 hg hg0
  refine ⟨t4, (g0.trans g1 |>.trans g2 |>.trans g3 |>.trans g4).cast ?_ ?_ rfl, p4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [acc1]
  · simp [steps1]
  · rw [rx4 2 (by decide) (by decide), regKeep r_3 2 (by decide), regKeep r_2 2 (by decide), r1, r2]
  · rw [rx4 19 (by decide) (by decide), regKeep r_3 19 (by decide), regKeep r_2 19 (by decide), r1, r19]
  · rw [r_4, regSet (by decide) r_3]
    simp only [CPU.reg, if_true]
    exact minus_one_add (log2_lt64 hg)
  · intro x h2 h5 h6 h19
    rw [rx4 x h5 h6, regKeep r_3 x h6, regKeep r_2 x h5, r1, rx x h2 h19]
  · intro k hk; rw [m4, m3, m2, m1]; exact sl k hk
  · intro p hp; rw [m4, m3, m2, m1]; exact out p hp

/-! ## The refusals -/

def acc81 (base sp : Addr) (gindex : Nat) : List Access :=
  preAcc0 base sp gindex ++ [.fetch (base + BitVec.ofNat 64 0x1aec) 4] ++ exitAcc base sp 0x1c3c true

theorem run81 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg0 : gindexAt m a.gindex = 0) :
    ∃ f, Done e.base e.cpu f (acc81 e.base (e.cpu.reg 2) a.gindex) 29 [] ∧ Fin e f f ∧
      f.reg 10 = BitVec.ofNat 64 Ssz.Status.NOT_A_GINDEX ∧ Out e m f := by
  have placed := adm.placed
  have sp := span
  obtain ⟨c, g0, p0, r2, r19, rx, sl, out⟩ := pre0 ent adm
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_t (N := 0x1aec) (M := 0x1c3c) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_1c (by decide) (by simp only [Branch.taken]; rw [r19, hg0]; simp [CPU.reg])
  obtain ⟨f, gf, fin, f10⟩ := exitAt (N := 0x1c3c) (code := 24) (jump := true) ent adm
    ⟨g1.auth, by rw [r1, r2], fun k hk => by rw [m1]; exact sl k hk,
      by rw [r1, rx 8 (by decide) (by decide)], by rw [r1, rx 27 (by decide) (by decide)]⟩
    p1 (by omega) (by decide) Listed.at_16c (by decide) (fun _ => Listed.at_16e) (by decide)
  refine ⟨f, ((g0.trans g1).done gf).cast (by simp [acc81]) rfl rfl, ⟨fin.pc, fin.sp, fin.saved, rfl⟩, f10, ?_⟩
  intro p hp; rw [fin.mem, m1]; exact out p hp

def acc82 (base sp : Addr) (gindex g : Nat) : List Access :=
  acc1 base sp gindex g ++ [.fetch (base + BitVec.ofNat 64 0x1b00) 4] ++ exitAcc base sp 0x1c40 true

theorem run82 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg1 : gindexAt m a.gindex = 1) :
    ∃ f, Done e.base e.cpu f (acc82 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex))
        (steps1 (gindexAt m a.gindex) + 1 + 15) [] ∧ Fin e f f ∧
      f.reg 10 = BitVec.ofNat 64 Ssz.Status.ROOT_HAS_NO_BRANCH ∧ Out e m f := by
  have placed := adm.placed
  have sp := span
  obtain ⟨c, g0, p0, r2, r19, r6, rx, sl, out⟩ := stage1 ent adm (by omega)
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_t (N := 0x1b00) (M := 0x1c40) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_30 (by decide) (by simp only [Branch.taken]; rw [r6, hg1, show Nat.log2 1 = 0 from rfl]; simp [CPU.reg])
  obtain ⟨f, gf, fin, f10⟩ := exitAt (N := 0x1c40) (code := 29) (jump := true) ent adm
    ⟨g1.auth, by rw [r1, r2], fun k hk => by rw [m1]; exact sl k hk,
      by rw [r1, rx 8 (by decide) (by decide) (by decide) (by decide)],
      by rw [r1, rx 27 (by decide) (by decide) (by decide) (by decide)]⟩
    p1 (by omega) (by decide) Listed.at_170 (by decide) (fun _ => Listed.at_172) (by decide)
  refine ⟨f, ((g0.trans g1).done gf).cast (by simp [acc82]) (by simp) rfl, ⟨fin.pc, fin.sp, fin.saved, rfl⟩, f10, ?_⟩
  intro p hp; rw [fin.mem, m1]; exact out p hp

def acc2 (base sp : Addr) (gindex g branch : Nat) : List Access :=
  acc1 base sp gindex g ++ [.fetch (base + BitVec.ofNat 64 0x1b00) 4] ++
    [.fetch (base + BitVec.ofNat 64 0x1b04) 4, .read (BitVec.ofNat 64 branch + 0x10) .double]

set_option maxHeartbeats 1000000 in
/-- Past `beqz t1, 82f` and `ld s2, SSZ_BYTES_COUNT(a1)`, for a generalized index of at least 2. -/
theorem stage2 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg2 : 2 ≤ gindexAt m a.gindex) :
    ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 0 (acc2 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex) a.branch)
        (steps1 (gindexAt m a.gindex) + 2) [] ∧
      c.pc = e.base + BitVec.ofNat 64 0x1b08 ∧ c.reg 2 = fr (e.cpu.reg 2).toNat 0 ∧
      c.reg 19 = BitVec.ofNat 64 (gindexAt m a.gindex) ∧
      c.reg 6 = BitVec.ofNat 64 (Nat.log2 (gindexAt m a.gindex)) ∧
      c.reg 18 = BitVec.ofNat 64 (branchCount m a.branch) ∧
      (∀ x, x ≠ 2 → x ≠ 5 → x ≠ 6 → x ≠ 18 → x ≠ 19 → c.reg x = e.cpu.reg x) ∧ Slots e c ∧ Out e m c := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have hg : gindexAt m a.gindex < 2 ^ 64 := u64At_lt m a.gindex
  have hS : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  obtain ⟨c, g0, p0, r2, r19, r6, rx, sl, out⟩ := stage1 ent adm (by omega)
  have l1 : Nat.log2 (gindexAt m a.gindex) ≠ 0 := by
    have := (Nat.le_log2 (show gindexAt m a.gindex ≠ 0 by omega) (k := 1)).mpr (by simpa using hg2)
    omega
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_f (N := 0x1b00) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_30
    (by simp only [Branch.taken]; rw [r6]; simp only [CPU.reg]; exact beq_ofNat_zero (by have := log2_lt64 hg; omega) l1)
  have c11 : t1.reg 11 = BitVec.ofNat 64 a.branch := by
    rw [r1, rx 11 (by decide) (by decide) (by decide) (by decide), F.a1]
  have bF := F.bF
  have offLo := F.offLo
  have sizeHi := F.sizeHi
  have b16 : (BitVec.ofNat 64 a.branch + 0x10).toNat = a.branch + 16 := by
    rw [show (0x10 : Addr) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, toNat_ofNat_of (by omega)]
  obtain ⟨t2, g2, p2, r_2, m2⟩ := Ssz.RISCV64.Ops.ld (N := 0x1b04) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_34 (by rw [c11, b16]; have := F.bA; omega)
    (by
      rw [c11]
      apply Ssz.RISCV64.Mem.canRead_from
      intro i hi
      apply adm.readPerm
      right; right; right; left; unfold Within
      rw [show (0x10 : Addr) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        toNat_ofNat_of (by have := F.bF; have := F.offLo; omega)]
      omega)
  rw [c11] at g2 r_2
  refine ⟨t2, (g0.trans g1 |>.trans g2).cast (by simp [acc2]) (by omega) rfl, p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regKeep r_2 2 (by decide), r1, r2]
  · rw [regKeep r_2 19 (by decide), r1, r19]
  · rw [regKeep r_2 6 (by decide), r1, r6]
  · rw [regSet (by decide) r_2, m1, show (0x10 : Addr) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    rw [read64_out out adm.memory (fun i hi => by
      rw [Nat.add_assoc]; exact notStack_of_out e F.stB (by omega) (by omega) hS)]
    rfl
  · intro x h2 h5 h6 h18 h19
    rw [regKeep r_2 x h18, r1, rx x h2 h5 h6 h19]
  · intro k hk; rw [m2, m1]; exact sl k hk
  · intro p hp; rw [m2, m1]; exact out p hp

end Ssz.RISCV64.ssz_verify_merkle_proof
