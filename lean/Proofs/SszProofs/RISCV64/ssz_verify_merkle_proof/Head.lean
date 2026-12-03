import SszProofs.RISCV64.ssz_verify_merkle_proof.Setup
import SszProofs.RISCV64.ssz_verify_merkle_proof.Ref

/-! The loop head `3:` of `ssz_verify_merkle_proof` and its invariant, the
refusal at label 83, and the set-up from the count check to the loop head at
level 0. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within gindexAt branchCount branchOffset u64At rootAt bytesAt byteAt)
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc InTop)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN copyAcc copyWrites)
open Ssz.RISCV64.Mem (writes)

/-- The loop-head invariant at level `i`: registers, the saved slots, the
SHA-256 input header, the running node at `sp + 88` and the memory outside the
stack region. -/
structure Head (e : Env) (m : Bytes) (a : Args) (i : Nat) (c : CPU) : Prop where
  pc : c.pc = e.base + BitVec.ofNat 64 0x1b4e
  sp : c.reg 2 = fr (e.cpu.reg 2).toNat 0
  s1 : c.reg 9 = BitVec.ofNat 64 (nodeAt m a i)
  s2 : c.reg 18 = BitVec.ofNat 64 (branchCount m a.branch)
  s3 : c.reg 19 = BitVec.ofNat 64 (gindexAt m a.gindex)
  s4 : c.reg 20 = BitVec.ofNat 64 a.root
  s5 : c.reg 21 = BitVec.ofNat 64 a.valid
  s6 : c.reg 22 = BitVec.ofNat 64 i
  r8 : c.reg 8 = e.cpu.reg 8
  r27 : c.reg 27 = e.cpu.reg 27
  slots : Slots e c
  hdr0 : c.mem.read64 (fr (e.cpu.reg 2).toNat 0) = BitVec.ofNat 64 88
  hdr1 : c.mem.read64 (fr (e.cpu.reg 2).toNat 8) = BitVec.ofNat 64 24
  hdr2 : c.mem.read64 (fr (e.cpu.reg 2).toNat 16) = BitVec.ofNat 64 64
  node : rootAt (fun p => c.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 88) = nodeVal m a i
  out : Out e m c

theorem rootAt_of {f g : Bytes} {x y : Nat}
    (h : ∀ i, i < 32 → f (BitVec.ofNat 64 (x + i)) = g (BitVec.ofNat 64 (y + i))) : rootAt f x = rootAt g y := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [byteAt, Ssz.Layout.addr, h i hi]

theorem fr_add {S k j : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) (hk : k + j ≤ 224) :
    fr S k + BitVec.ofNat 64 j = fr S (k + j) := by
  unfold fr; bv_omega

/-- A store into the frame locals (below the saved slots) leaves memory outside
the stack region alone. -/
theorem out_write64 (e : Env) (M : Memory) {p : Addr} (v : Addr) {k : Nat} (hk : k + 8 ≤ 224)
    (big : 704 ≤ (e.cpu.reg 2).toNat) (hp : ¬Machine.stack bound e p) :
    (M.write64 (fr (e.cpu.reg 2).toNat k) v).read8 p = M.read8 p := by
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  unfold Machine.stack bound at hp; unfold fr; bv_omega

theorem slot_write64 (e : Env) (M : Memory) (v : Addr) {k j : Nat} (hk : k + 8 ≤ 128) (hj : j < 11)
    (big : 704 ≤ (e.cpu.reg 2).toNat) :
    (M.write64 (fr (e.cpu.reg 2).toNat k) v).read64 (slot (e.cpu.reg 2) j) = M.read64 (slot (e.cpu.reg 2) j) := by
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  unfold slot fr; bv_omega

theorem fr_write64_other (M : Memory) (v : Addr) {S k j : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64)
    (hk : k + 8 ≤ 224) (hj : j + 8 ≤ 224) (ne : k + 8 ≤ j ∨ j + 8 ≤ k) :
    (M.write64 (fr S k) v).read64 (fr S j) = M.read64 (fr S j) := by
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  unfold fr; bv_omega

theorem fr_write64_same (M : Memory) (v : Addr) (S k : Nat) : (M.write64 (fr S k) v).read64 (fr S k) = v :=
  Ssz.RISCV64.Bytes.read64_write64 _ _ _

/-! ## Copies into the frame locals -/

section
variable (e : Env) (M : Memory) (src : Addr)

theorem copy_out {k : Nat} (hk : k + 32 ≤ 224) (big : 704 ≤ (e.cpu.reg 2).toNat) {p : Addr}
    (hp : ¬Machine.stack bound e p) :
    (writes M (copyWrites M src (fr (e.cpu.reg 2).toNat k))).read8 p = M.read8 p := by
  apply Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by unfold fr; bv_omega)
  unfold Machine.stack bound at hp; unfold fr; bv_omega

theorem copy_slot {k : Nat} (hk : k + 32 ≤ 128) (big : 704 ≤ (e.cpu.reg 2).toNat) {j : Nat} (hj : j < 11) :
    (writes M (copyWrites M src (fr (e.cpu.reg 2).toNat k))).read64 (slot (e.cpu.reg 2) j) =
      M.read64 (slot (e.cpu.reg 2) j) := by
  apply Ssz.RISCV64.Mem.writes_read64_outside
  intro w hw i hi
  simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> (unfold slot fr; bv_omega)

theorem copy_fr {k j : Nat} (hk : k + 32 ≤ 224) (hj : j + 8 ≤ 224) (ne : k + 32 ≤ j ∨ j + 8 ≤ k)
    (big : 704 ≤ (e.cpu.reg 2).toNat) :
    (writes M (copyWrites M src (fr (e.cpu.reg 2).toNat k))).read64 (fr (e.cpu.reg 2).toNat j) =
      M.read64 (fr (e.cpu.reg 2).toNat j) := by
  apply Ssz.RISCV64.Mem.writes_read64_outside
  intro w hw i hi
  simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> (unfold fr; bv_omega)

theorem copy_root_in {k : Nat} (hk : k + 32 ≤ 224) (big : 704 ≤ (e.cpu.reg 2).toNat) :
    rootAt (fun p => (writes M (copyWrites M src (fr (e.cpu.reg 2).toNat k))).read8 p)
        ((e.cpu.reg 2).toNat - 224 + k) = rootAt (fun p => M.read8 p) src.toNat := by
  apply rootAt_of
  intro i hi
  have e1 : BitVec.ofNat 64 ((e.cpu.reg 2).toNat - 224 + k + i) = fr (e.cpu.reg 2).toNat k + BitVec.ofNat 64 i := by
    unfold fr; rw [BitVec.ofNat_add]
  have e2 : BitVec.ofNat 64 (src.toNat + i) = src + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e1, e2, Ssz.RISCV64.Copy32.copy_read8_in _ _ _ (by unfold fr; bv_omega) hi]

theorem copy_root_out {k j : Nat} (hk : k + 32 ≤ 224) (hj : j + 32 ≤ 224) (ne : k + 32 ≤ j ∨ j + 32 ≤ k)
    (big : 704 ≤ (e.cpu.reg 2).toNat) :
    rootAt (fun p => (writes M (copyWrites M src (fr (e.cpu.reg 2).toNat k))).read8 p)
        ((e.cpu.reg 2).toNat - 224 + j) = rootAt (fun p => M.read8 p) ((e.cpu.reg 2).toNat - 224 + j) := by
  apply rootAt_of
  intro i hi
  apply Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by unfold fr; bv_omega)
  unfold fr; bv_omega

theorem write_root_out (v : Addr) {k j : Nat} (hk : k + 8 ≤ 224) (hj : j + 32 ≤ 224) (ne : k + 8 ≤ j ∨ j + 32 ≤ k)
    (big : 704 ≤ (e.cpu.reg 2).toNat) :
    rootAt (fun p => (M.write64 (fr (e.cpu.reg 2).toNat k) v).read8 p) ((e.cpu.reg 2).toNat - 224 + j) =
      rootAt (fun p => M.read8 p) ((e.cpu.reg 2).toNat - 224 + j) := by
  apply rootAt_of
  intro i hi
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  unfold fr; bv_omega

end

theorem fr_lit0 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x0 = fr S 0 := by unfold fr; bv_omega
theorem fr_lit8 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x8 = fr S 8 := by unfold fr; bv_omega
theorem fr_lit16 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x10 = fr S 16 := by unfold fr; bv_omega
theorem fr_lit24 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x18 = fr S 24 := by unfold fr; bv_omega
theorem fr_lit56 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x38 = fr S 56 := by unfold fr; bv_omega
theorem fr_lit88 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x58 = fr S 88 := by unfold fr; bv_omega
theorem fr_lit96 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x60 = fr S 96 := by unfold fr; bv_omega
theorem fr_lit104 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x68 = fr S 104 := by unfold fr; bv_omega
theorem fr_lit112 {S : Nat} (h : 224 ≤ S) (hS : S < 2 ^ 64) : fr S 0 + 0x70 = fr S 112 := by unfold fr; bv_omega

/-! ## The refusal at label 83 -/

def acc83 (base sp : Addr) (gindex g branch : Nat) : List Access :=
  acc2 base sp gindex g branch ++ [.fetch (base + BitVec.ofNat 64 0x1b08) 4] ++ exitAcc base sp 0x1c44 false

theorem run83 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg2 : 2 ≤ gindexAt m a.gindex) (hn : branchCount m a.branch ≠ Nat.log2 (gindexAt m a.gindex)) :
    ∃ f, Done e.base e.cpu f (acc83 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex) a.branch)
        (steps1 (gindexAt m a.gindex) + 2 + 1 + 14) [] ∧ Fin e f f ∧
      f.reg 10 = BitVec.ofNat 64 Ssz.Status.BRANCH_LENGTH ∧ Out e m f := by
  have placed := adm.placed
  have sp := span
  have hg : gindexAt m a.gindex < 2 ^ 64 := u64At_lt m a.gindex
  have hc : branchCount m a.branch < 2 ^ 64 := u64At_lt m _
  obtain ⟨c, g0, p0, r2, r19, r6, r18, rx, sl, out⟩ := stage2 ent adm hg2
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_t (N := 0x1b08) (M := 0x1c44) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_38 (by decide)
    (by
      simp only [Branch.taken]; rw [r18, r6]
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [toNat_ofNat_of hc, toNat_ofNat_of (x := Nat.log2 (gindexAt m a.gindex)) (by have := log2_lt64 hg; omega)] at this
      exact hn this)
  obtain ⟨f, gf, fin, f10⟩ := exitAt (N := 0x1c44) (code := 30) (jump := false) (rel := 0) ent adm
    ⟨g1.auth, by rw [r1, r2], fun k hk => by rw [m1]; exact sl k hk,
      by rw [r1, rx 8 (by decide) (by decide) (by decide) (by decide) (by decide)],
      by rw [r1, rx 27 (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
    p1 (by omega) (by decide) Listed.at_174 (by decide) (fun h => by simp at h) (by decide)
  refine ⟨f, ((g0.trans g1).done gf).cast (by simp [acc83]) (by simp) rfl, ⟨fin.pc, fin.sp, fin.saved, rfl⟩,
    f10, ?_⟩
  intro p hp; rw [fin.mem, m1]; exact out p hp

/-! ## Frame permissions -/

theorem frW {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (big : 704 ≤ (e.cpu.reg 2).toNat) {k n : Nat}
    (hk : k + n ≤ 224) : e.cpu.mem.canWrite (fr (e.cpu.reg 2).toNat k) n = true :=
  Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (adm.stackPerm _ (stack_fr_add e big (by omega))).2

theorem frR {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (big : 704 ≤ (e.cpu.reg 2).toNat) {k n : Nat}
    (hk : k + n ≤ 224) : e.cpu.mem.canRead (fr (e.cpu.reg 2).toNat k) n = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => (adm.stackPerm _ (stack_fr_add e big (by omega))).1

theorem frA {S k : Nat} (big : 704 ≤ S) (hS : S < 2 ^ 64) (a16 : S % 16 = 0) (hk : k ≤ 224) (k8 : k % 8 = 0) :
    (fr S k).toNat % 8 = 0 := by
  rw [fr_toNat hS hk (by omega)]; omega

/-! ## From the count check to the loop head -/

def setupAcc (base sp : Addr) (leaf branch : Nat) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1b08) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1b0c) 4, .read (BitVec.ofNat 64 branch + 0x8) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1b10) 4] ++ [.fetch (base + BitVec.ofNat 64 0x1b14) 2] ++
  [.fetch (base + BitVec.ofNat 64 0x1b16) 2] ++ [.fetch (base + BitVec.ofNat 64 0x1b18) 4] ++
  copyAcc base 0x1b1c (BitVec.ofNat 64 leaf) (fr sp.toNat 88) ++
  [.fetch (base + BitVec.ofNat 64 0x1b3c) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1b40) 2, .write (fr sp.toNat 0) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1b42) 2] ++
  [.fetch (base + BitVec.ofNat 64 0x1b44) 2, .write (fr sp.toNat 8) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1b46) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1b4a) 2, .write (fr sp.toNat 16) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1b4c) 2]

def acc3 (base sp : Addr) (a : Args) (g : Nat) : List Access :=
  acc2 base sp a.gindex g a.branch ++ setupAcc base sp a.leaf a.branch

def steps3 (g : Nat) : Nat := steps1 g + 2 + 21

set_option maxHeartbeats 4000000 in
/-- From the entry to the loop head at level 0, when the count is the depth. -/
theorem toHead {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg2 : 2 ≤ gindexAt m a.gindex) (hn : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex)) :
    ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 0 (acc3 e.base (e.cpu.reg 2) a (gindexAt m a.gindex))
        (steps3 (gindexAt m a.gindex)) [] ∧ Head e m a 0 c := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have hg : gindexAt m a.gindex < 2 ^ 64 := u64At_lt m a.gindex
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have bF := F.bF
  have offLo := F.offLo
  have sizeHi := F.sizeHi
  have lF := F.lF
  obtain ⟨c, g0, p0, r2, r19, r6, r18, rx, sl, out⟩ := stage2 ent adm hg2
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_f (N := 0x1b08) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_38 (by simp only [Branch.taken]; rw [r18, r6, hn]; simp)
  have c11 : t1.reg 11 = BitVec.ofNat 64 a.branch := by
    rw [r1, rx 11 (by decide) (by decide) (by decide) (by decide) (by decide), F.a1]
  have b8 : (BitVec.ofNat 64 a.branch + 0x8).toNat = a.branch + 8 := by
    rw [show (0x8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, toNat_ofNat_of (by omega)]
  obtain ⟨t2, g2, p2, r_2, m2⟩ := Ssz.RISCV64.Ops.ld (N := 0x1b0c) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_3c (by rw [c11, b8]; have := F.bA; omega)
    (by
      rw [c11]
      apply Ssz.RISCV64.Mem.canRead_from
      intro i hi
      apply adm.readPerm
      right; right; right; left; unfold Within
      rw [show (0x8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        toNat_ofNat_of (by omega)]
      omega)
  rw [c11] at g2 r_2
  have v5 : t2.reg 5 = BitVec.ofNat 64 (branchOffset m a.branch) := by
    rw [regSet (by decide) r_2, m1, show (0x8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    rw [read64_out out adm.memory (fun i hi => by
      rw [Nat.add_assoc]; exact notStack_of_out e F.stB (by omega) (by omega) big)]
    rfl
  obtain ⟨t3, g3, p3, r_3, m3⟩ := Ssz.RISCV64.Ops.add (N := 0x1b10) (k := 4) 0 placed g2.auth p2 (by omega)
    (by decide) Listed.at_40
  obtain ⟨t4, g4, p4, r_4, m4⟩ := Ssz.RISCV64.Ops.add (N := 0x1b14) (k := 2) 0 placed g3.auth p3 (by omega)
    (by decide) Listed.at_44
  obtain ⟨t5, g5, p5, r_5, m5⟩ := Ssz.RISCV64.Ops.add (N := 0x1b16) (k := 2) 0 placed g4.auth p4 (by omega)
    (by decide) Listed.at_46
  obtain ⟨t6, g6, p6, r_6, m6⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b18) (k := 4) 0 placed g5.auth p5 (by omega)
    (by decide) Listed.at_48
  have k6 : ∀ x, x ≠ 5 → x ≠ 9 → x ≠ 20 → x ≠ 21 → t6.reg x = t1.reg x := by
    intro x h5 h9 h20 h21
    rw [regKeep r_6 x h5, regKeep r_5 x h21, regKeep r_4 x h20, regKeep r_3 x h9, regKeep r_2 x h5]
  have t2r2 : t6.reg 2 = fr (e.cpu.reg 2).toNat 0 := by
    rw [k6 2 (by decide) (by decide) (by decide) (by decide), r1, r2]
  have v6 : t6.reg 5 = fr (e.cpu.reg 2).toNat 88 := by
    rw [regSet (by decide) r_6, regKeep r_5 2 (by decide), regKeep r_4 2 (by decide), regKeep r_3 2 (by decide),
      regKeep r_2 2 (by decide), r1, r2, fr_lit88 b224 spN]
  have l10 : t6.reg 10 = BitVec.ofNat 64 a.leaf := by
    rw [k6 10 (by decide) (by decide) (by decide) (by decide), r1,
      rx 10 (by decide) (by decide) (by decide) (by decide) (by decide), F.a0]
  have lN : (BitVec.ofNat 64 a.leaf).toNat = a.leaf := toNat_ofNat_of (by omega)
  have stL := F.stL
  unfold StackOut at stL
  have f88 : (fr (e.cpu.reg 2).toNat 88).toNat = (e.cpu.reg 2).toNat - 224 + 88 := fr_toNat spN (by omega) b224
  obtain ⟨t7, g7, p7, rx7, m7⟩ := Ssz.RISCV64.Copy32.copy32 (N := 0x1b1c) (src := 10) (dst := 5) 0 placed
    g6.auth (pcN p6 (by decide)) (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    Listed.at_4c Listed.at_50 Listed.at_54 Listed.at_58 Listed.at_5c Listed.at_60 Listed.at_64 Listed.at_68
    (by rw [l10, v6]; unfold Ssz.RISCV64.Copy32.Apart32; rw [lN, f88]; omega)
    (by rw [l10, lN]; exact F.lA) (by rw [v6]; exact frA big spN F.spA (by omega) (by decide))
    (by
      intro i hi; rw [l10]; apply adm.readPerm; left
      unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_of (by omega)]; omega)
    (by
      intro i hi; rw [v6]
      exact (adm.stackPerm _ (stack_fr_add e big (by omega))).2)
  rw [l10, v6] at g7 m7
  have r27 : t7.reg 2 = fr (e.cpu.reg 2).toNat 0 := by rw [rx7 2 (by decide) (by decide), t2r2]
  obtain ⟨t8, g8, p8, r_8, m8⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b3c) (k := 4) 0 placed g7.auth p7 (by omega)
    (by decide) Listed.at_6c
  have a8 : t8.reg 2 + 0x0 = fr (e.cpu.reg 2).toNat 0 := by
    rw [regKeep r_8 2 (by decide), r27, fr_lit0 b224 spN]
  obtain ⟨t9, g9, p9, r_9, m9⟩ := Ssz.RISCV64.Ops.sd (N := 0x1b40) (k := 2) 0 placed g8.auth (pcN p8 (by decide))
    (by omega) (by decide) Listed.at_70 (by rw [a8]; exact frA big spN F.spA (by omega) (by decide))
    (by rw [a8]; exact frW adm big (by omega))
  rw [a8] at g9 m9
  obtain ⟨t10, g10, p10, r_10, m10⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b42) (k := 2) 0 placed g9.auth
    (pcN p9 (by decide)) (by omega) (by decide) Listed.at_72
  have a10 : t10.reg 2 + 0x8 = fr (e.cpu.reg 2).toNat 8 := by
    rw [regKeep r_10 2 (by decide), r_9, regKeep r_8 2 (by decide), r27, fr_lit8 b224 spN]
  obtain ⟨t11, g11, p11, r_11, m11⟩ := Ssz.RISCV64.Ops.sd (N := 0x1b44) (k := 2) 0 placed g10.auth
    (pcN p10 (by decide)) (by omega) (by decide) Listed.at_74
    (by rw [a10]; exact frA big spN F.spA (by omega) (by decide)) (by rw [a10]; exact frW adm big (by omega))
  rw [a10] at g11 m11
  obtain ⟨t12, g12, p12, r_12, m12⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b46) (k := 4) 0 placed g11.auth
    (pcN p11 (by decide)) (by omega) (by decide) Listed.at_76
  have a12 : t12.reg 2 + 0x10 = fr (e.cpu.reg 2).toNat 16 := by
    rw [regKeep r_12 2 (by decide), r_11, regKeep r_10 2 (by decide), r_9, regKeep r_8 2 (by decide), r27,
      fr_lit16 b224 spN]
  obtain ⟨t13, g13, p13, r_13, m13⟩ := Ssz.RISCV64.Ops.sd (N := 0x1b4a) (k := 2) 0 placed g12.auth
    (pcN p12 (by decide)) (by omega) (by decide) Listed.at_7a
    (by rw [a12]; exact frA big spN F.spA (by omega) (by decide)) (by rw [a12]; exact frW adm big (by omega))
  rw [a12] at g13 m13
  obtain ⟨t14, g14, p14, r_14, m14⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b4c) (k := 2) 0 placed g13.auth
    (pcN p13 (by decide)) (by omega) (by decide) Listed.at_7c
  -- registers
  have k14 : ∀ x, x ≠ 5 → x ≠ 16 → x ≠ 17 → x ≠ 22 → t14.reg x = t7.reg x := by
    intro x h5 h16 h17 h22
    rw [regKeep r_14 x h22, r_13, regKeep r_12 x h5, r_11, regKeep r_10 x h5, r_9, regKeep r_8 x h5]
  have k7 : ∀ x, x ≠ 5 → x ≠ 16 → x ≠ 17 → x ≠ 9 → x ≠ 20 → x ≠ 21 → x ≠ 22 → t14.reg x = t1.reg x := by
    intro x h5 h16 h17 h9 h20 h21 h22
    rw [k14 x h5 h16 h17 h22, rx7 x h16 h17, k6 x h5 h9 h20 h21]
  have zero : ∀ u : CPU, u.reg 0 = 0 := fun u => by simp [CPU.reg]
  have z0 : ∀ x : Addr, 0 + x = x := fun x => by simp
  -- memory
  have M13 : t13.mem = ((((writes t6.mem (copyWrites t6.mem (BitVec.ofNat 64 a.leaf) (fr (e.cpu.reg 2).toNat 88))).write64
      (fr (e.cpu.reg 2).toNat 0) (t8.reg 5)).write64 (fr (e.cpu.reg 2).toNat 8) (t10.reg 5)).write64
      (fr (e.cpu.reg 2).toNat 16) (t12.reg 5)) := by
    rw [m13, m12, m11, m10, m9, m8, m7]
  have v8 : t8.reg 5 = BitVec.ofNat 64 88 := by rw [regSet (by decide) r_8, zero]; rfl
  have v10 : t10.reg 5 = BitVec.ofNat 64 24 := by rw [regSet (by decide) r_10, zero]; rfl
  have v12 : t12.reg 5 = BitVec.ofNat 64 64 := by rw [regSet (by decide) r_12, zero]; rfl
  rw [v8, v10, v12] at M13
  have outM : ∀ p, ¬Machine.stack bound e p → t14.mem.read8 p = m p := by
    intro p hp
    rw [m14, M13, out_write64 e _ _ (by omega) big hp, out_write64 e _ _ (by omega) big hp,
      out_write64 e _ _ (by omega) big hp, copy_out e _ _ (by omega) big hp, m6, m5, m4, m3, m2, m1]
    exact out p hp
  refine ⟨t14, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outM⟩⟩
  · refine (g0.trans g1 |>.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8
      |>.trans g9 |>.trans g10 |>.trans g11 |>.trans g12 |>.trans g13 |>.trans g14).cast ?_ ?_ rfl
    · simp [acc3, setupAcc]
    · simp [steps3]
  · exact pcN p14 (by decide)
  · rw [k14 2 (by decide) (by decide) (by decide) (by decide), r27]
  · rw [k14 9 (by decide) (by decide) (by decide) (by decide), rx7 9 (by decide) (by decide),
      regKeep r_6 9 (by decide), regKeep r_5 9 (by decide), regKeep r_4 9 (by decide), regSet (by decide) r_3,
      regKeep r_2 11 (by decide), r1, rx 11 (by decide) (by decide) (by decide) (by decide) (by decide), F.a1, v5]
    unfold nodeAt; rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add]
  · rw [k7 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1, r18]
  · rw [k7 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1, r19]
  · rw [k14 20 (by decide) (by decide) (by decide) (by decide), rx7 20 (by decide) (by decide),
      regKeep r_6 20 (by decide), regKeep r_5 20 (by decide), regSet (by decide) r_4, zero, z0,
      regKeep r_3 13 (by decide), regKeep r_2 13 (by decide), r1,
      rx 13 (by decide) (by decide) (by decide) (by decide) (by decide), F.a3]
  · rw [k14 21 (by decide) (by decide) (by decide) (by decide), rx7 21 (by decide) (by decide),
      regKeep r_6 21 (by decide), regSet (by decide) r_5, zero, z0, regKeep r_4 14 (by decide),
      regKeep r_3 14 (by decide), regKeep r_2 14 (by decide), r1,
      rx 14 (by decide) (by decide) (by decide) (by decide) (by decide), F.a4]
  · rw [regSet (by decide) r_14, zero]; rfl
  · rw [k7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1,
      rx 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [k7 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1,
      rx 27 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro k hk
    rw [m14, M13, slot_write64 e _ _ (by omega) hk big, slot_write64 e _ _ (by omega) hk big,
      slot_write64 e _ _ (by omega) hk big, copy_slot e _ _ (by omega) big hk, m6, m5, m4, m3, m2, m1]
    exact sl k hk
  · rw [m14, M13, fr_write64_other _ _ b224 spN (by omega) (by omega) (by omega),
      fr_write64_other _ _ b224 spN (by omega) (by omega) (by omega), fr_write64_same]
  · rw [m14, M13, fr_write64_other _ _ b224 spN (by omega) (by omega) (by omega), fr_write64_same]
  · rw [m14, M13, fr_write64_same]
  · rw [nodeVal_zero, m14, M13, write_root_out e _ _ (by omega) (by omega) (by omega) big,
      write_root_out e _ _ (by omega) (by omega) (by omega) big,
      write_root_out e _ _ (by omega) (by omega) (by omega) big, copy_root_in e _ _ (by omega) big, lN]
    apply rootAt_of
    intro i hi
    rw [m6, m5, m4, m3, m2, m1, out _ (notStack_of_out e F.stL (by omega) hi big)]

end Ssz.RISCV64.ssz_verify_merkle_proof
