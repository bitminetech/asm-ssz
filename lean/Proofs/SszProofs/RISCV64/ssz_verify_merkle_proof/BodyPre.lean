import SszProofs.RISCV64.ssz_verify_merkle_proof.Copies

/-! The loop body of `ssz_verify_merkle_proof` from the loop head `3:` to the
first instruction of `crypto_sha256`: the level check, bit `k` of the index,
the two copies, `mv a0, sp`, `addi a1, sp, 88` and the call. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within rootAt gindexAt branchCount branchOffset)
open Ssz.RISCV64 (localAt shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN copyAcc copyWrites)
open Ssz.RISCV64.Mem (writes)

/-- Bit `i` of the index: set when the branch node is the left child. -/
def bitOf (g i : Nat) : Bool := decide ((g >>> i) % 2 = 1)

def headAcc (base : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1b4e) 4, .fetch (base + BitVec.ofNat 64 0x1b52) 4,
   .fetch (base + BitVec.ofNat 64 0x1b56) 4, .fetch (base + BitVec.ofNat 64 0x1b5a) 4,
   .fetch (base + BitVec.ofNat 64 0x1b5e) 4, .fetch (base + BitVec.ofNat 64 0x1b62) 4,
   .fetch (base + BitVec.ofNat 64 0x1b66) 4]

def copiesAcc (base : Addr) (S : Nat) (s1 : Addr) (b : Bool) : List Access :=
  if b then copyAcc base 0x1b6a s1 (fr S 24) ++ copyAcc base 0x1b8a (fr S 88) (fr S 56) ++
    [.fetch (base + BitVec.ofNat 64 0x1baa) 2]
  else copyAcc base 0x1bac (fr S 88) (fr S 24) ++ copyAcc base 0x1bcc s1 (fr S 56)

def callAcc (base : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1bec) 2, .fetch (base + BitVec.ofNat 64 0x1bee) 2,
   .fetch (base + BitVec.ofNat 64 0x1bf0) 4]

def preBodyAcc (base : Addr) (S : Nat) (s1 : Addr) (b : Bool) : List Access :=
  headAcc base ++ copiesAcc base S s1 b ++ callAcc base

def preBodySteps (b : Bool) : Nat := 7 + (if b then 17 else 16) + 3

theorem bit_test {g i : Nat} (hg : g < 2 ^ 64) (hi : i < 64) :
    ((BitVec.ofNat 64 g >>> ((BitVec.ofNat 64 i).setWidth 6).toNat &&& 0x1) == 0) = !bitOf g i := by
  have hs : ((BitVec.ofNat 64 i).setWidth 6).toNat = i := by
    rw [BitVec.toNat_setWidth, toNat_ofNat_of (by omega)]; exact Nat.mod_eq_of_lt (by simpa using hi)
  rw [hs]
  have ht : ((BitVec.ofNat 64 g >>> i) &&& 0x1).toNat = (g >>> i) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, toNat_ofNat_of hg]
    exact Nat.and_one_is_mod _
  have key : ((BitVec.ofNat 64 g >>> i) &&& 0x1) = 0 ↔ (g >>> i) % 2 = 0 := by
    rw [← BitVec.toNat_inj, ht]; simp
  rw [Bool.eq_iff_iff, beq_iff_eq, key]
  unfold bitOf
  by_cases hb : (g >>> i) % 2 = 1
  · simp [hb]
  · have h0 : (g >>> i) % 2 = 0 := by omega
    simp [hb, h0]

theorem calls_sha (base : Addr) :
    Machine.calleeName base (base + BitVec.ofNat 64 0x1bf0 + 0x890) = "crypto_sha256" := by
  unfold Machine.calleeName
  rw [if_pos]
  unfold shaBase Image.shaOffset
  rw [BitVec.add_assoc]
  rfl

theorem pc_sha (base : Addr) : base + BitVec.ofNat 64 0x1bf0 + 0x890 = shaBase base := by
  unfold shaBase Image.shaOffset
  rw [BitVec.add_assoc]
  rfl

theorem nodeAt_fit {m : Bytes} {a : Args} {e : Env} (F : Facts e m a) {i : Nat} (hi : i < branchCount m a.branch) :
    nodeAt m a i + 32 ≤ 2 ^ 64 := by
  have := F.bF; have := F.sizeHi; unfold nodeAt; omega

/-- `mv a0, sp`, `addi a1, sp, 88` and `jal crypto_sha256`. -/
theorem callTail {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {u : CPU} (x : Mid e m u)
    (pc : u.pc = e.base + BitVec.ofNat 64 0x1bec) (r2 : u.reg 2 = fr (e.cpu.reg 2).toNat 0) :
    ∃ cc, Seg e.base e.cpu.mem u 0 cc 1 (callAcc e.base) 3 ["crypto_sha256"] ∧
      cc.pc = shaBase e.base ∧ cc.reg 1 = e.base + BitVec.ofNat 64 0x1bf4 ∧
      cc.reg 2 = fr (e.cpu.reg 2).toNat 0 ∧ cc.reg 10 = fr (e.cpu.reg 2).toNat 0 ∧
      cc.reg 11 = fr (e.cpu.reg 2).toNat 88 ∧ (∀ y, y ≠ 1 → y ≠ 10 → y ≠ 11 → cc.reg y = u.reg y) ∧
      cc.mem = u.mem := by
  have F := adm.stackRAM
  have placed := adm.placed
  have sp := span
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.add (N := 0x1bec) (k := 2) 0 placed x.auth pc (by omega)
    (by decide) Listed.at_11c
  obtain ⟨t2, g2, p2, r_2, m2⟩ := Ssz.RISCV64.Ops.addi (N := 0x1bee) (k := 2) 0 placed g1.auth
    (pcN p1 (by decide)) (by omega) (by decide) Listed.at_11e
  obtain ⟨t3, g3, p3, r3, m3⟩ := Ssz.RISCV64.Ops.jal (N := 0x1bf0) 0 placed g2.auth
    (pcN p2 (by decide)) (by omega) (by decide) Listed.at_120
  rw [calls_sha] at g3
  have zero : ∀ u : CPU, u.reg 0 = 0 := fun u => by simp [CPU.reg]
  have z0 : ∀ x : Addr, 0 + x = x := fun x => by simp
  refine ⟨t3, (g1.trans g2 |>.trans g3).cast rfl rfl rfl, by rw [p3, pc_sha], by rw [regSet (by decide) r3], ?_, ?_,
    ?_, ?_, by rw [m3, m2, m1]⟩
  · rw [regKeep r3 2 (by decide), regKeep r_2 2 (by decide), regKeep r1 2 (by decide), r2]
  · rw [regKeep r3 10 (by decide), regKeep r_2 10 (by decide), regSet (by decide) r1, zero, z0, r2]
  · rw [regKeep r3 11 (by decide), regSet (by decide) r_2, regKeep r1 2 (by decide), r2, fr_lit88 b224 spN]
  · intro y h1 h10 h11
    rw [regKeep r3 y h1, regKeep r_2 y h11, regKeep r1 y h10]

set_option maxHeartbeats 8000000 in
theorem bodyPre {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {i : Nat} {c : CPU}
    (h : Head e m a i c) (auth : Auth e.cpu.mem c.mem) (hi : i < branchCount m a.branch)
    (hn : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex)) :
    ∃ cc, Seg e.base e.cpu.mem c 0 cc 1
        (preBodyAcc e.base (e.cpu.reg 2).toNat (BitVec.ofNat 64 (nodeAt m a i)) (bitOf (gindexAt m a.gindex) i))
        (preBodySteps (bitOf (gindexAt m a.gindex) i)) ["crypto_sha256"] ∧
      cc.pc = shaBase e.base ∧ cc.reg 1 = e.base + BitVec.ofNat 64 0x1bf4 ∧
      cc.reg 2 = fr (e.cpu.reg 2).toNat 0 ∧ cc.reg 10 = fr (e.cpu.reg 2).toNat 0 ∧
      cc.reg 11 = fr (e.cpu.reg 2).toNat 88 ∧
      (∀ x, x ≠ 1 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 10 → x ≠ 11 → x ≠ 16 → x ≠ 17 → x ≠ 28 → cc.reg x = c.reg x) ∧
      Mid e m cc ∧
      rootAt (fun p => cc.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 24) =
        (if bitOf (gindexAt m a.gindex) i then rootAt m (nodeAt m a i) else nodeVal m a i) ∧
      rootAt (fun p => cc.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 56) =
        (if bitOf (gindexAt m a.gindex) i then nodeVal m a i else rootAt m (nodeAt m a i)) := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have hg : gindexAt m a.gindex < 2 ^ 64 := u64At_lt m a.gindex
  have hc : branchCount m a.branch < 2 ^ 64 := u64At_lt m _
  have i64 : i < 64 := by have := log2_lt64 hg; omega
  have nF := nodeAt_fit F hi
  have spA := F.spA
  -- bgeu s6, s2, 6f: not taken
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_f (N := 0x1b4e) 0 placed auth h.pc (by omega) (by decide) Listed.at_7e
    (by
      simp only [Branch.taken]; rw [h.s6, h.s2]
      simp only [Bool.not_eq_false', BitVec.ult, toNat_ofNat_of (show i < 2 ^ 64 by omega), toNat_ofNat_of hc]
      simpa using hi)
  obtain ⟨t2, g2, p2, r2, m2⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b52) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_82
  obtain ⟨t3, g3, p3, r3, m3⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b56) (k := 4) 0 placed g2.auth
    (pcN p2 (by decide)) (by omega) (by decide) Listed.at_86
  obtain ⟨t4, g4, p4, r4, m4⟩ := Ssz.RISCV64.Ops.addi (N := 0x1b5a) (k := 4) 0 placed g3.auth
    (pcN p3 (by decide)) (by omega) (by decide) Listed.at_8a
  obtain ⟨t5, g5, p5, r5, m5⟩ := Ops2.srl (N := 0x1b5e) 0 placed g4.auth (pcN p4 (by decide)) (by omega)
    (by decide) Listed.at_8e
  obtain ⟨t6, g6, p6, r6, m6⟩ := Ops2.andi (N := 0x1b62) (k := 4) 0 placed g5.auth (pcN p5 (by decide))
    (by omega) (by decide) Listed.at_92
  have zero : ∀ u : CPU, u.reg 0 = 0 := fun u => by simp [CPU.reg]
  have k6 : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 28 → t6.reg x = c.reg x := by
    intro x h5 h6 h7 h28
    rw [regKeep r6 x h28, regKeep r5 x h28, regKeep r4 x h7, regKeep r3 x h6, regKeep r2 x h5, r1]
  have sp6 : t6.reg 2 = fr (e.cpu.reg 2).toNat 0 := by
    rw [k6 2 (by decide) (by decide) (by decide) (by decide), h.sp]
  have v28 : t6.reg 28 = BitVec.ofNat 64 (gindexAt m a.gindex) >>> ((BitVec.ofNat 64 i).setWidth 6).toNat &&& 0x1 := by
    rw [regSet (by decide) r6, regSet (by decide) r5, regKeep r4 19 (by decide), regKeep r3 19 (by decide),
      regKeep r2 19 (by decide), r1, h.s3, regKeep r4 22 (by decide), regKeep r3 22 (by decide),
      regKeep r2 22 (by decide), r1, h.s6]
  have v5 : t6.reg 5 = fr (e.cpu.reg 2).toNat 24 := by
    rw [regKeep r6 5 (by decide), regKeep r5 5 (by decide), regKeep r4 5 (by decide), regKeep r3 5 (by decide),
      regSet (by decide) r2, r1, h.sp, fr_lit24 b224 spN]
  have v6 : t6.reg 6 = fr (e.cpu.reg 2).toNat 56 := by
    rw [regKeep r6 6 (by decide), regKeep r5 6 (by decide), regKeep r4 6 (by decide), regSet (by decide) r3,
      regKeep r2 2 (by decide), r1, h.sp, fr_lit56 b224 spN]
  have v7 : t6.reg 7 = fr (e.cpu.reg 2).toNat 88 := by
    rw [regKeep r6 7 (by decide), regKeep r5 7 (by decide), regSet (by decide) r4, regKeep r3 2 (by decide),
      regKeep r2 2 (by decide), r1, h.sp, fr_lit88 b224 spN]
  have v9 : t6.reg 9 = BitVec.ofNat 64 (nodeAt m a i) := by
    rw [k6 9 (by decide) (by decide) (by decide) (by decide), h.s1]
  have mid6 : Mid e m t6 :=
    ⟨g6.auth, by intro j hj; rw [m6, m5, m4, m3, m2, m1]; exact h.slots j hj,
      by rw [m6, m5, m4, m3, m2, m1]; exact h.hdr0, by rw [m6, m5, m4, m3, m2, m1]; exact h.hdr1,
      by rw [m6, m5, m4, m3, m2, m1]; exact h.hdr2, by intro p hp; rw [m6, m5, m4, m3, m2, m1]; exact h.out p hp⟩
  have node6 : rootAt (fun p => t6.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 88) = nodeVal m a i := by
    rw [m6, m5, m4, m3, m2, m1]; exact h.node
  have f88 : (fr (e.cpu.reg 2).toNat 88).toNat = (e.cpu.reg 2).toNat - 224 + 88 := fr_toNat spN (by omega) b224
  have nN : (BitVec.ofNat 64 (nodeAt m a i)).toNat = nodeAt m a i := toNat_ofNat_of (by omega)
  have stN := F.stN i hi
  unfold StackOut at stN
  have nA : (BitVec.ofNat 64 (nodeAt m a i)).toNat % 8 = 0 := by
    rw [nN]; unfold nodeAt; have := F.bA; have := F.offA; omega
  have nR : ∀ j < 32, e.cpu.mem.canRead (BitVec.ofNat 64 (nodeAt m a i) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply adm.readPerm; right; right; right; right
    unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_of (by omega)]; unfold nodeAt; constructor <;> nlinarith
  have fR : ∀ j < 32, e.cpu.mem.canRead (fr (e.cpu.reg 2).toNat 88 + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (adm.stackPerm _ (stack_fr_add e big (by omega))).1
  have nodeM : rootAt (fun p => t6.mem.read8 p) (nodeAt m a i) = rootAt m (nodeAt m a i) := by
    apply rootAt_of; intro j hj
    exact mid6.out _ (notStack_of_out e (F.stN i hi) nF hj big)
  have nodeMid : ∀ t, Mid e m t → rootAt (fun p => t.mem.read8 p) (nodeAt m a i) = rootAt m (nodeAt m a i) := by
    intro t mt; apply rootAt_of; intro j hj
    exact mt.out _ (notStack_of_out e (F.stN i hi) nF hj big)
  have apN : ∀ k, k + 32 ≤ 224 → (BitVec.ofNat 64 (nodeAt m a i)).toNat + 32 ≤ (e.cpu.reg 2).toNat - 224 + k ∨
      (e.cpu.reg 2).toNat - 224 + k + 32 ≤ (BitVec.ofNat 64 (nodeAt m a i)).toNat := by
    intro k hk; rw [nN]; omega
  cases hb : bitOf (gindexAt m a.gindex) i with
  | true =>
    obtain ⟨t7, g7, p7, r7, m7⟩ := Ops2.br_f (N := 0x1b66) 0 placed g6.auth p6 (by omega) (by decide)
      Listed.at_96 (by simp only [Branch.taken]; rw [v28, zero, bit_test hg i64, hb]; rfl)
    have mid7 : Mid e m t7 := ⟨g7.auth, by intro j hj; rw [m7]; exact mid6.slots j hj, by rw [m7]; exact mid6.hdr0,
      by rw [m7]; exact mid6.hdr1, by rw [m7]; exact mid6.hdr2, by intro p hp; rw [m7]; exact mid6.out p hp⟩
    obtain ⟨t8, g8, p8, r8, mid8, m8⟩ := copyFrame (N := 0x1b6a) (src := 9) (dst := 5) (k := 24) ent adm mid7 p7
      (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      Listed.at_9a Listed.at_9e Listed.at_a2 Listed.at_a6 Listed.at_aa Listed.at_ae Listed.at_b2 Listed.at_b6
      (by rw [r7, v9]) (by rw [r7, v5]) ⟨by decide, by decide, by decide⟩ (by rw [nN]; omega) nA
      (apN 24 (by omega)) nR
    obtain ⟨t9, g9, p9, r9, mid9, m9⟩ := copyFrame (N := 0x1b8a) (src := 7) (dst := 6) (k := 56) ent adm mid8 p8
      (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      Listed.at_ba Listed.at_be Listed.at_c2 Listed.at_c6 Listed.at_ca Listed.at_ce Listed.at_d2 Listed.at_d6
      (by rw [r8 7 (by decide) (by decide), r7, v7]) (by rw [r8 6 (by decide) (by decide), r7, v6])
      ⟨by decide, by decide, by decide⟩ (by rw [f88]; omega) (by rw [f88]; omega) (by rw [f88]; omega) fR
    obtain ⟨t10, g10, p10, r10, m10⟩ := Ops2.jump (N := 0x1baa) (k := 2) (M := 0x1bec) 0 placed g9.auth p9
      (by omega) (by decide) Listed.at_da (by decide)
    have mid10 : Mid e m t10 := ⟨g10.auth, by intro j hj; rw [m10]; exact mid9.slots j hj, by rw [m10]; exact mid9.hdr0,
      by rw [m10]; exact mid9.hdr1, by rw [m10]; exact mid9.hdr2, by intro p hp; rw [m10]; exact mid9.out p hp⟩
    have sp10 : t10.reg 2 = fr (e.cpu.reg 2).toNat 0 := by
      rw [r10, r9 2 (by decide) (by decide), r8 2 (by decide) (by decide), r7, sp6]
    obtain ⟨cc, gc, pc, c1, c2, c10, c11, cx, cm⟩ := callTail adm mid10 p10 sp10
    refine ⟨cc, (g1.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8
      |>.trans g9 |>.trans g10 |>.trans gc).cast (by simp [preBodyAcc, headAcc, copiesAcc, callAcc]) (by simp [preBodySteps]) rfl,
      pc, c1, c2, c10, c11, ?_, ?_, ?_, ?_⟩
    · intro x h1 h5 h6 h7 h10 h11 h16 h17 h28
      rw [cx x h1 h10 h11, r10, r9 x h16 h17, r8 x h16 h17, r7, k6 x h5 h6 h7 h28]
    · exact ⟨gc.auth, by intro j hj; rw [cm]; exact mid10.slots j hj, by rw [cm]; exact mid10.hdr0,
        by rw [cm]; exact mid10.hdr1, by rw [cm]; exact mid10.hdr2, by intro p hp; rw [cm]; exact mid10.out p hp⟩
    · rw [if_pos rfl, cm, m10, m9, copy_root_out e _ _ (by omega) (by omega) (by omega) big, m8,
        copy_root_in e _ _ (by omega) big, nN, m7]
      exact nodeM
    · rw [if_pos rfl, cm, m10, m9, copy_root_in e _ _ (by omega) big, f88, m8,
        copy_root_out e _ _ (by omega) (by omega) (by omega) big, m7]
      exact node6
  | false =>
    obtain ⟨t7, g7, p7, r7, m7⟩ := Ops2.br_t (N := 0x1b66) (M := 0x1bac) 0 placed g6.auth p6 (by omega) (by decide)
      Listed.at_96 (by decide) (by simp only [Branch.taken]; rw [v28, zero, bit_test hg i64, hb]; rfl)
    have mid7 : Mid e m t7 := ⟨g7.auth, by intro j hj; rw [m7]; exact mid6.slots j hj, by rw [m7]; exact mid6.hdr0,
      by rw [m7]; exact mid6.hdr1, by rw [m7]; exact mid6.hdr2, by intro p hp; rw [m7]; exact mid6.out p hp⟩
    obtain ⟨t8, g8, p8, r8, mid8, m8⟩ := copyFrame (N := 0x1bac) (src := 7) (dst := 5) (k := 24) ent adm mid7 p7
      (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      Listed.at_dc Listed.at_e0 Listed.at_e4 Listed.at_e8 Listed.at_ec Listed.at_f0 Listed.at_f4 Listed.at_f8
      (by rw [r7, v7]) (by rw [r7, v5]) ⟨by decide, by decide, by decide⟩ (by rw [f88]; omega) (by rw [f88]; omega)
      (by rw [f88]; omega) fR
    obtain ⟨t9, g9, p9, r9, mid9, m9⟩ := copyFrame (N := 0x1bcc) (src := 9) (dst := 6) (k := 56) ent adm mid8 p8
      (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      Listed.at_fc Listed.at_100 Listed.at_104 Listed.at_108 Listed.at_10c Listed.at_110 Listed.at_114 Listed.at_118
      (by rw [r8 9 (by decide) (by decide), r7, v9]) (by rw [r8 6 (by decide) (by decide), r7, v6])
      ⟨by decide, by decide, by decide⟩ (by rw [nN]; omega) nA (apN 56 (by omega)) nR
    have sp9 : t9.reg 2 = fr (e.cpu.reg 2).toNat 0 := by
      rw [r9 2 (by decide) (by decide), r8 2 (by decide) (by decide), r7, sp6]
    obtain ⟨cc, gc, pc, c1, c2, c10, c11, cx, cm⟩ := callTail adm mid9 p9 sp9
    refine ⟨cc, (g1.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8
      |>.trans g9 |>.trans gc).cast (by simp [preBodyAcc, headAcc, copiesAcc, callAcc]) (by simp [preBodySteps]) rfl,
      pc, c1, c2, c10, c11, ?_, ?_, ?_, ?_⟩
    · intro x h1 h5 h6 h7 h10 h11 h16 h17 h28
      rw [cx x h1 h10 h11, r9 x h16 h17, r8 x h16 h17, r7, k6 x h5 h6 h7 h28]
    · exact ⟨gc.auth, by intro j hj; rw [cm]; exact mid9.slots j hj, by rw [cm]; exact mid9.hdr0,
        by rw [cm]; exact mid9.hdr1, by rw [cm]; exact mid9.hdr2, by intro p hp; rw [cm]; exact mid9.out p hp⟩
    · rw [if_neg (by simp), cm, m9, copy_root_out e _ _ (by omega) (by omega) (by omega) big, m8,
        copy_root_in e _ _ (by omega) big, f88, m7]
      exact node6
    · rw [if_neg (by simp), cm, m9, copy_root_in e _ _ (by omega) big, nN]
      exact nodeMid t8 mid8

end Ssz.RISCV64.ssz_verify_merkle_proof
