import SszProofs.RISCV64.ssz_verify_merkle_proof.Head

/-! The end of `ssz_verify_merkle_proof` after the loop: `bgeu` to label 6, the
compare of the node with `root` word by word, `seqz`, the store to `valid`,
`li a0, 0` and LEAVE. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within rootAt bytesAt byteAt gindexAt branchCount u64At)
open Ssz.RISCV64 (localAt shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

theorem rootAt_bytes {f : Bytes} {x y : Nat} :
    rootAt f x = rootAt f y ↔ ∀ i, i < 32 → f (BitVec.ofNat 64 (x + i)) = f (BitVec.ofNat 64 (y + i)) := by
  constructor
  · intro h i hi
    have h1 := congrArg (fun b : ByteArray => b.data.toList) h
    simp only [rootAt, bytesAt, List.toList_toArray] at h1
    rw [List.map_inj_left] at h1
    have := h1 i (List.mem_range.mpr hi)
    simp only [byteAt] at this
    exact congrArg UInt8.toBitVec this
  · exact rootAt_of

theorem read64_congr (M : Memory) (a b : Addr)
    (h : ∀ i < 8, M.read8 (a + BitVec.ofNat 64 i) = M.read8 (b + BitVec.ofNat 64 i)) : M.read64 a = M.read64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun x : BitVec 8 => x.getLsbD (j % 8))
    ((Ssz.RISCV64.Bytes.read64_byte M a (j / 8) (by omega)).trans
      ((h (j / 8) (by omega)).trans (Ssz.RISCV64.Bytes.read64_byte M b (j / 8) (by omega)).symm))
  simp only [BitVec.getLsbD_extractLsb'] at this
  have lt : j % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [lt, decide_true, Bool.true_and] at this
  rwa [show 8 * (j / 8) + j % 8 = j by omega] at this

/-- Four 64-bit words agree exactly when their 32 bytes agree. -/
theorem words_iff (M : Memory) {x y : Nat} :
    rootAt (fun p => M.read8 p) x = rootAt (fun p => M.read8 p) y ↔
      ∀ k, k < 4 → M.read64 (BitVec.ofNat 64 (x + 8 * k)) = M.read64 (BitVec.ofNat 64 (y + 8 * k)) := by
  rw [rootAt_bytes]
  constructor
  · intro h k hk
    apply read64_congr
    intro j hj
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc]
    exact h (8 * k + j) (by omega)
  · intro h i hi
    have := congrArg (fun v : Addr => v.extractLsb' (8 * (i % 8)) 8) (h (i / 8) (by omega))
    simp only [Ssz.RISCV64.Bytes.read64_byte _ _ _ (Nat.mod_lt _ (by decide)), ← BitVec.ofNat_add] at this
    rwa [show x + 8 * (i / 8) + i % 8 = x + i by omega, show y + 8 * (i / 8) + i % 8 = y + i by omega] at this

theorem xor_or4 (w0 w1 w2 w3 r0 r1 r2 r3 : Addr) :
    ((((w0 ^^^ r0) ||| (w1 ^^^ r1)) ||| (w2 ^^^ r2)) ||| (w3 ^^^ r3)) = 0#64 ↔
      w0 = r0 ∧ w1 = r1 ∧ w2 = r2 ∧ w3 = r3 := by
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_assoc]

def cmpAcc (base : Addr) (S root valid : Nat) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1b4e) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1bfc) 2, .read (fr S 88) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1bfe) 4, .read (BitVec.ofNat 64 root + 0x0) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c02) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1c06) 2, .read (fr S 96) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c08) 4, .read (BitVec.ofNat 64 root + 0x8) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c0c) 4] ++ [.fetch (base + BitVec.ofNat 64 0x1c10) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1c14) 2, .read (fr S 104) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c16) 4, .read (BitVec.ofNat 64 root + 0x10) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c1a) 4] ++ [.fetch (base + BitVec.ofNat 64 0x1c1e) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1c22) 2, .read (fr S 112) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c24) 4, .read (BitVec.ofNat 64 root + 0x18) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x1c28) 4] ++ [.fetch (base + BitVec.ofNat 64 0x1c2c) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1c30) 4] ++
  [.fetch (base + BitVec.ofNat 64 0x1c34) 4, .write (BitVec.ofNat 64 valid + 0x0) .double]

set_option maxHeartbeats 8000000 in
/-- From the loop head at the last level to the return. -/
theorem compare {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {c : CPU}
    (h : Head e m a (branchCount m a.branch) c) (auth : Auth e.cpu.mem c.mem) :
    ∃ f, Done e.base c f (cmpAcc e.base (e.cpu.reg 2).toNat a.root a.valid ++
        exitAcc e.base (e.cpu.reg 2) 0x1c38 true) (1 + 17 + 15) [] ∧ Fin e f f ∧
      f.reg 10 = BitVec.ofNat 64 0 ∧
      u64At (fun p => f.mem.read8 p) a.valid =
        (if nodeVal m a (branchCount m a.branch) = rootAt m a.root then 1 else 0) ∧
      (∀ p, ¬Machine.stack bound e p → ¬Within a.valid 8 p → f.mem.read8 p = m p) := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have spA := F.spA
  have rF := F.rF
  have rA := F.rA
  have vF := F.vF
  have hc : branchCount m a.branch < 2 ^ 64 := u64At_lt m _
  obtain ⟨t0, g0, p0, r0, m0⟩ := Ops2.br_t (N := 0x1b4e) (M := 0x1bfc) 0 placed auth h.pc (by omega) (by decide)
    Listed.at_7e (by decide) (by simp only [Branch.taken]; rw [h.s6, h.s2]; simp [BitVec.ult])
  -- the eight loads and the folds
  have rootR : ∀ jj : Addr, jj.toNat ≤ 24 → jj.toNat % 8 = 0 → (BitVec.ofNat 64 a.root + jj).toNat % 8 = 0 ∧
      e.cpu.mem.canRead (BitVec.ofNat 64 a.root + jj) 8 = true := by
    intro jj hk h8
    have rN : (BitVec.ofNat 64 a.root).toNat = a.root := toNat_ofNat_of (by omega)
    refine ⟨by bv_omega, ?_⟩
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    apply adm.readPerm; right; right; left
    unfold Within; bv_omega
  have frRd : ∀ k : Nat, k + 8 ≤ 224 → k % 8 = 0 → (fr (e.cpu.reg 2).toNat k).toNat % 8 = 0 ∧
      e.cpu.mem.canRead (fr (e.cpu.reg 2).toNat k) 8 = true :=
    fun k hk h8 => ⟨frA big spN spA (by omega) h8, frR adm big hk⟩
  have sp0 : t0.reg 2 = fr (e.cpu.reg 2).toNat 0 := by rw [r0, h.sp]
  have rt0 : t0.reg 20 = BitVec.ofNat 64 a.root := by rw [r0, h.s4]
  have l0 : ∀ j : Addr, BitVec.ofNat 64 a.root + j = BitVec.ofNat 64 a.root + BitVec.ofNat 64 j.toNat := by
    intro j; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.ld (N := 0x1bfc) (k := 2) 0 placed g0.auth p0 (by omega)
    (by decide) Listed.at_12c (by rw [sp0, fr_lit88 b224 spN]; exact (frRd 88 (by omega) rfl).1)
    (by rw [sp0, fr_lit88 b224 spN]; exact (frRd 88 (by omega) rfl).2)
  rw [sp0, fr_lit88 b224 spN] at g1 r1
  have kp : ∀ (u v : CPU) (d : Reg) (val : Addr), (∀ y, v.reg y = if y = 0 then 0 else if y = d then val else u.reg y) →
      d ≠ 2 ∧ d ≠ 20 ∧ d ≠ 21 → v.reg 2 = u.reg 2 ∧ v.reg 20 = u.reg 20 ∧ v.reg 21 = u.reg 21 :=
    fun u v d val hv hd => ⟨regKeep hv 2 (Ne.symm hd.1), regKeep hv 20 (Ne.symm hd.2.1), regKeep hv 21 (Ne.symm hd.2.2)⟩
  have dd : ∀ d : Reg, d = 5 ∨ d = 6 ∨ d = 7 → d ≠ 2 ∧ d ≠ 20 ∧ d ≠ 21 := by decide
  have K1 := kp _ _ _ _ r1 (dd 5 (by simp))
  have rl : ∀ k : Nat, BitVec.ofNat 64 a.root + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.root + k) :=
    fun k => (BitVec.ofNat_add _ _).symm
  obtain ⟨t2, g2, p2, r2, m2⟩ := Ssz.RISCV64.Ops.ld (N := 0x1bfe) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_12e (by rw [K1.2.1, rt0]; exact (rootR 0x0 (by decide) (by decide)).1)
    (by rw [K1.2.1, rt0]; exact (rootR 0x0 (by decide) (by decide)).2)
  rw [K1.2.1, rt0] at g2 r2
  have K2 := kp _ _ _ _ r2 (dd 6 (by simp))
  obtain ⟨t3, g3, p3, r3, m3⟩ := Ops2.xor (N := 0x1c02) (k := 4) 0 placed g2.auth p2 (by omega) (by decide)
    Listed.at_132
  have K3 := kp _ _ _ _ r3 (dd 5 (by simp))
  obtain ⟨t4, g4, p4, r4, m4⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c06) (k := 2) 0 placed g3.auth p3 (by omega)
    (by decide) Listed.at_136
    (by rw [K3.1, K2.1, K1.1, sp0, fr_lit96 b224 spN]; exact (frRd 96 (by omega) rfl).1)
    (by rw [K3.1, K2.1, K1.1, sp0, fr_lit96 b224 spN]; exact (frRd 96 (by omega) rfl).2)
  rw [K3.1, K2.1, K1.1, sp0, fr_lit96 b224 spN] at g4 r4
  have K4 := kp _ _ _ _ r4 (dd 6 (by simp))
  have R4 : t4.reg 20 = BitVec.ofNat 64 a.root := by rw [K4.2.1, K3.2.1, K2.2.1, K1.2.1, rt0]
  obtain ⟨t5, g5, p5, r5, m5⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c08) (k := 4) 0 placed g4.auth p4 (by omega)
    (by decide) Listed.at_138 (by rw [R4]; exact (rootR 0x8 (by decide) (by decide)).1)
    (by rw [R4]; exact (rootR 0x8 (by decide) (by decide)).2)
  rw [R4] at g5 r5
  have K5 := kp _ _ _ _ r5 (dd 7 (by simp))
  obtain ⟨t6, g6, p6, r6, m6⟩ := Ops2.xor (N := 0x1c0c) (k := 4) 0 placed g5.auth p5 (by omega) (by decide)
    Listed.at_13c
  have K6 := kp _ _ _ _ r6 (dd 6 (by simp))
  obtain ⟨t7, g7, p7, r7, m7⟩ := Ops2.or (N := 0x1c10) (k := 4) 0 placed g6.auth p6 (by omega) (by decide)
    Listed.at_140
  have K7 := kp _ _ _ _ r7 (dd 5 (by simp))
  have S7 : t7.reg 2 = fr (e.cpu.reg 2).toNat 0 := by rw [K7.1, K6.1, K5.1, K4.1, K3.1, K2.1, K1.1, sp0]
  obtain ⟨t8, g8, p8, r8, m8⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c14) (k := 2) 0 placed g7.auth p7 (by omega)
    (by decide) Listed.at_144
    (by rw [S7, fr_lit104 b224 spN]; exact (frRd 104 (by omega) rfl).1)
    (by rw [S7, fr_lit104 b224 spN]; exact (frRd 104 (by omega) rfl).2)
  rw [S7, fr_lit104 b224 spN] at g8 r8
  have K8 := kp _ _ _ _ r8 (dd 6 (by simp))
  have R8 : t8.reg 20 = BitVec.ofNat 64 a.root := by rw [K8.2.1, K7.2.1, K6.2.1, K5.2.1, R4]
  obtain ⟨t9, g9, p9, r9, m9⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c16) (k := 4) 0 placed g8.auth p8 (by omega)
    (by decide) Listed.at_146 (by rw [R8]; exact (rootR 0x10 (by decide) (by decide)).1)
    (by rw [R8]; exact (rootR 0x10 (by decide) (by decide)).2)
  rw [R8] at g9 r9
  have K9 := kp _ _ _ _ r9 (dd 7 (by simp))
  obtain ⟨t10, g10, p10, r10, m10⟩ := Ops2.xor (N := 0x1c1a) (k := 4) 0 placed g9.auth p9 (by omega) (by decide)
    Listed.at_14a
  have K10 := kp _ _ _ _ r10 (dd 6 (by simp))
  obtain ⟨t11, g11, p11, r11, m11⟩ := Ops2.or (N := 0x1c1e) (k := 4) 0 placed g10.auth p10 (by omega) (by decide)
    Listed.at_14e
  have K11 := kp _ _ _ _ r11 (dd 5 (by simp))
  have S11 : t11.reg 2 = fr (e.cpu.reg 2).toNat 0 := by rw [K11.1, K10.1, K9.1, K8.1, S7]
  obtain ⟨t12, g12, p12, r12, m12⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c22) (k := 2) 0 placed g11.auth p11 (by omega)
    (by decide) Listed.at_152
    (by rw [S11, fr_lit112 b224 spN]; exact (frRd 112 (by omega) rfl).1)
    (by rw [S11, fr_lit112 b224 spN]; exact (frRd 112 (by omega) rfl).2)
  rw [S11, fr_lit112 b224 spN] at g12 r12
  have K12 := kp _ _ _ _ r12 (dd 6 (by simp))
  have R12 : t12.reg 20 = BitVec.ofNat 64 a.root := by rw [K12.2.1, K11.2.1, K10.2.1, K9.2.1, R8]
  obtain ⟨t13, g13, p13, r13, m13⟩ := Ssz.RISCV64.Ops.ld (N := 0x1c24) (k := 4) 0 placed g12.auth p12 (by omega)
    (by decide) Listed.at_154 (by rw [R12]; exact (rootR 0x18 (by decide) (by decide)).1)
    (by rw [R12]; exact (rootR 0x18 (by decide) (by decide)).2)
  rw [R12] at g13 r13
  have K13 := kp _ _ _ _ r13 (dd 7 (by simp))
  obtain ⟨t14, g14, p14, r14, m14⟩ := Ops2.xor (N := 0x1c28) (k := 4) 0 placed g13.auth p13 (by omega) (by decide)
    Listed.at_158
  have K14 := kp _ _ _ _ r14 (dd 6 (by simp))
  obtain ⟨t15, g15, p15, r15, m15⟩ := Ops2.or (N := 0x1c2c) (k := 4) 0 placed g14.auth p14 (by omega) (by decide)
    Listed.at_15c
  have K15 := kp _ _ _ _ r15 (dd 5 (by simp))
  obtain ⟨t16, g16, p16, r16, m16⟩ := Ops2.sltiu (N := 0x1c30) 0 placed g15.auth p15 (by omega) (by decide)
    Listed.at_160
  have K16 := kp _ _ _ _ r16 (dd 5 (by simp))
  have V16 : t16.reg 21 = BitVec.ofNat 64 a.valid := by
    rw [K16.2.2, K15.2.2, K14.2.2, K13.2.2, K12.2.2, K11.2.2, K10.2.2, K9.2.2, K8.2.2, K7.2.2, K6.2.2, K5.2.2,
      K4.2.2, K3.2.2, K2.2.2, K1.2.2, r0, h.s5]
  have vN : (BitVec.ofNat 64 a.valid).toNat = a.valid := toNat_ofNat_of (by omega)
  obtain ⟨t17, g17, p17, r17, m17⟩ := Ssz.RISCV64.Ops.sd (N := 0x1c34) (k := 4) 0 placed g16.auth p16 (by omega)
    (by decide) Listed.at_164 (by rw [V16, add0, vN]; exact F.vA)
    (by
      rw [V16, add0]
      apply Ssz.RISCV64.Mem.canWrite_from
      intro i hi
      apply (adm.writePerm _ _).2
      unfold writable Within; rw [← BitVec.ofNat_add, toNat_ofNat_of (by omega)]; omega)
  rw [V16] at g17 m17
  -- the memory: c.mem, then the store to valid
  have M16 : t16.mem = c.mem := by
    rw [m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]
  -- the words
  have x3 : t3.reg 5 = c.mem.read64 (fr (e.cpu.reg 2).toNat 88) ^^^ c.mem.read64 (BitVec.ofNat 64 a.root + 0x0) := by
    rw [regSet (by decide) r3, regKeep r2 5 (by decide), regSet (by decide) r1, regSet (by decide) r2, m1, m0]
  have x6 : t6.reg 6 = c.mem.read64 (fr (e.cpu.reg 2).toNat 96) ^^^ c.mem.read64 (BitVec.ofNat 64 a.root + 0x8) := by
    rw [regSet (by decide) r6, regKeep r5 6 (by decide), regSet (by decide) r4, regSet (by decide) r5, m4, m3, m2,
      m1, m0]
  have x7 : t7.reg 5 = t3.reg 5 ||| t6.reg 6 := by
    rw [regSet (by decide) r7, regKeep r6 5 (by decide), regKeep r5 5 (by decide), regKeep r4 5 (by decide)]
  have x10 : t10.reg 6 = c.mem.read64 (fr (e.cpu.reg 2).toNat 104) ^^^ c.mem.read64 (BitVec.ofNat 64 a.root + 0x10) := by
    rw [regSet (by decide) r10, regKeep r9 6 (by decide), regSet (by decide) r8, regSet (by decide) r9, m8, m7, m6,
      m5, m4, m3, m2, m1, m0]
  have x11 : t11.reg 5 = t7.reg 5 ||| t10.reg 6 := by
    rw [regSet (by decide) r11, regKeep r10 5 (by decide), regKeep r9 5 (by decide), regKeep r8 5 (by decide)]
  have x14 : t14.reg 6 = c.mem.read64 (fr (e.cpu.reg 2).toNat 112) ^^^ c.mem.read64 (BitVec.ofNat 64 a.root + 0x18) := by
    rw [regSet (by decide) r14, regKeep r13 6 (by decide), regSet (by decide) r12, regSet (by decide) r13, m12, m11,
      m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]
  have x15 : t15.reg 5 = t11.reg 5 ||| t14.reg 6 := by
    rw [regSet (by decide) r15, regKeep r14 5 (by decide), regKeep r13 5 (by decide), regKeep r12 5 (by decide)]
  have kall : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → t16.reg x = c.reg x := by
    intro x h5 h6 h7
    rw [regKeep r16 x h5, regKeep r15 x h5, regKeep r14 x h6, regKeep r13 x h7, regKeep r12 x h6, regKeep r11 x h5,
      regKeep r10 x h6, regKeep r9 x h7, regKeep r8 x h6, regKeep r7 x h5, regKeep r6 x h6, regKeep r5 x h7,
      regKeep r4 x h6, regKeep r3 x h5, regKeep r2 x h6, regKeep r1 x h5, r0]
  -- the compare is the root equality
  have frP : ∀ j, j ≤ 24 → fr (e.cpu.reg 2).toNat (88 + j) = BitVec.ofNat 64 ((e.cpu.reg 2).toNat - 224 + 88 + j) := by
    intro j hj; unfold fr; rw [Nat.add_assoc]
  have rootC : rootAt (fun p => c.mem.read8 p) a.root = rootAt m a.root := by
    apply rootAt_of; intro i hi
    exact h.out _ (notStack_of_out e F.stR (by omega) hi big)
  have key : t15.reg 5 = 0#64 ↔ nodeVal m a (branchCount m a.branch) = rootAt m a.root := by
    rw [x15, x11, x7, x3, x6, x10, x14, xor_or4, ← h.node, ← rootC, words_iff]
    rw [show (96 : Nat) = 88 + 8 from rfl, show (104 : Nat) = 88 + 16 from rfl, show (112 : Nat) = 88 + 24 from rfl,
      frP 8 (by omega), frP 16 (by omega), frP 24 (by omega), show (88 : Nat) = 88 + 0 from rfl, frP 0 (by omega),
      add0, show (0x8 : Addr) = BitVec.ofNat 64 8 from rfl, show (0x10 : Addr) = BitVec.ofNat 64 16 from rfl,
      show (0x18 : Addr) = BitVec.ofNat 64 24 from rfl, rl, rl, rl]
    constructor
    · rintro ⟨e0, e1, e2, e3⟩ k hk
      interval_cases k
      · simpa using e0
      · simpa using e1
      · simpa using e2
      · simpa using e3
    · intro hw
      exact ⟨by simpa using hw 0 (by omega), by simpa using hw 1 (by omega), by simpa using hw 2 (by omega),
        by simpa using hw 3 (by omega)⟩
  have v16 : t16.reg 5 = if t15.reg 5 = 0#64 then 1 else 0 := by
    rw [regSet (by decide) r16]
    by_cases hz : t15.reg 5 = 0#64
    · rw [if_pos hz, if_pos (by rw [hz]; decide)]
    · rw [if_neg hz, if_neg]
      intro hl
      apply hz
      apply BitVec.eq_of_toNat_eq
      have : (0x1 : Addr).toNat = 1 := rfl
      rw [this] at hl
      show (t15.reg 5).toNat = (0#64).toNat
      rw [show (0#64).toNat = 0 from rfl]
      omega
  rw [add0] at g17 m17
  have stV := F.stV
  unfold StackOut at stV
  have sp17 : t17.reg 2 = fr (e.cpu.reg 2).toNat 0 := by
    rw [r17, kall 2 (by decide) (by decide) (by decide), h.sp]
  have slots17 : Slots e t17 := by
    intro k hk
    rw [m17, M16]
    rw [Ssz.RISCV64.Bytes.read64_eq c.mem _ _ (fun j hj => ?_)]
    · exact h.slots k hk
    · apply Ssz.RISCV64.Bytes.read8_write64_outside
      unfold slot; bv_omega
  obtain ⟨f, gf, fin, f10⟩ := exitAt (N := 0x1c38) (code := 0) (jump := true) (rel := 0xc) ent adm
    ⟨g17.auth, sp17, slots17, by rw [r17, kall 8 (by decide) (by decide) (by decide), h.r8],
      by rw [r17, kall 27 (by decide) (by decide) (by decide), h.r27]⟩
    (pcN p17 (by decide)) (by omega) (by decide) Listed.at_168 (by decide) (fun _ => Listed.at_16a) (by decide)
  refine ⟨f, ((g0.trans g1 |>.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8
      |>.trans g9 |>.trans g10 |>.trans g11 |>.trans g12 |>.trans g13 |>.trans g14 |>.trans g15 |>.trans g16
      |>.trans g17).done gf).cast (by simp [cmpAcc, add0]) rfl rfl, ⟨fin.pc, fin.sp, fin.saved, rfl⟩, f10, ?_, ?_⟩
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ f.mem (fun _ => rfl), fin.mem, m17,
      Ssz.RISCV64.Bytes.read64_write64, v16]
    by_cases hk : nodeVal m a (branchCount m a.branch) = rootAt m a.root
    · rw [if_pos (key.mpr hk), if_pos hk]; rfl
    · rw [if_neg (fun h' => hk (key.mp h')), if_neg hk]; rfl
  · intro p hs hw
    rw [fin.mem, m17, Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (by unfold Within at hw; bv_omega), M16]
    exact h.out p hs

end Ssz.RISCV64.ssz_verify_merkle_proof
