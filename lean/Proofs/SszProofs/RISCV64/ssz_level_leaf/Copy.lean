import SszProofs.RISCV64.ssz_level_leaf.OpsB
import SszProofs.RISCV64.ssz_level_leaf.Listed

/-! The byte copy loop of a packed leaf (offsets 0x132a to 0x133c): `t4` bytes from `t1` to
`t6`, one `lbu`/`sb` pair per byte, exit to 0x136a when `t4` is 0. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.ssz_verify_merkle_proof.Ops2 (br_t br_f jump)

local notation "ofN" => BitVec.ofNat 64

/-- The memory after copying the first `j` bytes from `src` to `dst`, read from `M`. -/
def cpy (M : Memory) (src dst : Addr) : Nat → Memory
  | 0 => M
  | j + 1 => (cpy M src dst j).write8 (dst + ofN j) (M.read8 (src + ofN j))

/-- The accesses of `r` turns from byte `j`, and the exit. -/
def cpyAcc (base src dst : Addr) : Nat → Nat → List Access
  | _, 0 => [.fetch (base + ofN 0x132a) 4]
  | j, r + 1 => [.fetch (base + ofN 0x132a) 4, .fetch (base + ofN 0x132e) 4, .read (src + ofN j) .byte,
      .fetch (base + ofN 0x1332) 4, .write (dst + ofN j) .byte, .fetch (base + ofN 0x1336) 2,
      .fetch (base + ofN 0x1338) 2, .fetch (base + ofN 0x133a) 2, .fetch (base + ofN 0x133c) 2] ++
      cpyAcc base src dst (j + 1) r

theorem toNat_of' {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem cpy_read_keep (M : Memory) (src dst : Addr) (p : Addr) :
    ∀ j, (∀ i, i < j → p ≠ dst + ofN i) → (cpy M src dst j).read8 p = M.read8 p
  | 0, _ => rfl
  | j + 1, h => by
    show ((cpy M src dst j).write8 (dst + ofN j) _).read8 p = _
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (h j (by omega)), cpy_read_keep M src dst p j (fun i hi => h i (by omega))]

theorem cpy_read_at (M : Memory) (src dst : Addr) {i : Nat} (hi : i < 2 ^ 64) :
    ∀ j, i < j → j ≤ 2 ^ 64 → (cpy M src dst j).read8 (dst + ofN i) = M.read8 (src + ofN i)
  | 0, h, _ => absurd h (by omega)
  | j + 1, h, hj => by
    show ((cpy M src dst j).write8 (dst + ofN j) _).read8 _ = _
    by_cases e : i = j
    · subst e; rw [Crypto.ARM64.Imported.read8_write8, if_pos rfl]
    · have ne : dst + ofN i ≠ dst + ofN j := by
        intro h'
        have := (Ssz.RISCV64.Bytes.addr_eq_iff dst hi (by omega)).mp h'
        exact e this
      rw [Crypto.ARM64.Imported.read8_write8, if_neg ne, cpy_read_at M src dst hi j (by omega) (by omega)]

theorem span_ge' : 0x2400 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

theorem reg_ite {t s : CPU} {d : Reg} {v : Addr} (h : ∀ x, t.reg x = if x = 0 then 0 else if x = d then v else s.reg x)
    {x : Reg} (h0 : x ≠ 0) (hd : x ≠ d) : t.reg x = s.reg x := by rw [h, if_neg h0, if_neg hd]

theorem reg_ite_d {t s : CPU} {d : Reg} {v : Addr} (h : ∀ x, t.reg x = if x = 0 then 0 else if x = d then v else s.reg x)
    (h0 : d ≠ 0) : t.reg d = v := by rw [h, if_neg h0, if_pos rfl]

/-- The copy loop: `r` turns from byte `j`, then the exit. -/
theorem copyLoop {base : Addr} {m0 : Memory} (placed : Placed base m0) (M : Memory) (src dst : Addr) (total : Nat)
    (htot : total ≤ 32)
    (canR : ∀ i, i < total → m0.canRead (src + ofN i) 1 = true)
    (canW : ∀ i, i < total → m0.canWrite (dst + ofN i) 1 = true)
    (disj : ∀ i, i < total → ∀ i', i' < total → src + ofN i ≠ dst + ofN i') :
    ∀ r j (t : CPU), r + j = total → t.pc = base + ofN 0x132a → t.reg 29 = ofN r → t.reg 6 = src + ofN j →
      t.reg 31 = dst + ofN j → t.mem = cpy M src dst j → Auth m0 t.mem →
      ∃ u, Seg base m0 t 0 u 0 (cpyAcc base src dst j r) (7 * r + 1) [] ∧ u.pc = base + ofN 0x136a ∧
        u.mem = cpy M src dst total ∧ (∀ x, x ≠ 6 → x ≠ 29 → x ≠ 30 → x ≠ 31 → u.reg x = t.reg x) := by
  have sg := span_ge'
  intro r
  induction r with
  | zero =>
    intro j t hj pc r29 _ _ tm au
    obtain ⟨u, g, up, ur, um⟩ := br_t (test := .eq) 0 placed au pc (by omega) (by decide) at_5a (M := 0x136a)
      (by decide) (by rw [r29]; simp [Branch.taken, CPU.reg])
    refine ⟨u, g, up, by rw [um, tm]; congr; omega, fun x _ _ _ _ => ur x⟩
  | succ r ih =>
    intro j t hj pc r29 r6 r31 tm au
    have hr : (ofN (r + 1) : Addr) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; rw [toNat_of' (by omega)] at this; simp at this
    obtain ⟨t1, g1, p1, rr1, m1⟩ := br_f (test := .eq) 0 placed au pc (by omega) (by decide) at_5a
      (by rw [r29]; simp [Branch.taken, CPU.reg]; exact hr)
    have a6 : t1.reg 6 + 0x0 = src + ofN j := by rw [rr1, r6]; exact BitVec.add_zero _
    obtain ⟨t2, g2, p2, rr2, m2⟩ := OpsB.lbu 0 placed g1.auth p1 (by omega) (by decide) at_5e
      (by rw [a6]; exact canR j (by omega))
    have a31 : t2.reg 31 + 0x0 = dst + ofN j := by
      rw [reg_ite rr2 (by decide) (by decide), rr1, r31]; exact BitVec.add_zero _
    obtain ⟨t3, g3, p3, rr3, m3⟩ := OpsB.sb 0 placed g2.auth p2 (by omega) (by decide) at_62
      (by rw [a31]; exact canW j (by omega))
    obtain ⟨t4, g4, p4, rr4, m4⟩ := Ssz.RISCV64.Ops.addi 0 placed g3.auth p3 (by omega) (by decide) at_66
    obtain ⟨t5, g5, p5, rr5, m5⟩ := Ssz.RISCV64.Ops.addi 0 placed g4.auth p4 (by omega) (by decide) at_68
    obtain ⟨t6, g6, p6, rr6, m6⟩ := Ssz.RISCV64.Ops.addi 0 placed g5.auth p5 (by omega) (by decide) at_6a
    obtain ⟨t7, g7, p7, rr7, m7⟩ := jump 0 placed g6.auth p6 (by omega) (by decide) at_6c (M := 0x132a) (by decide)
    -- registers after the turn
    have e6 : t7.reg 6 = src + ofN (j + 1) := by
      rw [rr7, rr6, if_neg (by decide), if_neg (by decide), rr5, if_neg (by decide), if_neg (by decide),
        rr4, if_neg (by decide), if_pos rfl, rr3, rr2, if_neg (by decide), if_neg (by decide), rr1, r6,
        BitVec.add_assoc]
      congr 1; rw [BitVec.ofNat_add]; rfl
    have e31 : t7.reg 31 = dst + ofN (j + 1) := by
      rw [rr7, rr6, if_neg (by decide), if_neg (by decide), rr5, if_neg (by decide), if_pos rfl, rr4,
        if_neg (by decide), if_neg (by decide), rr3, rr2, if_neg (by decide), if_neg (by decide), rr1, r31,
        BitVec.add_assoc]
      congr 1; rw [BitVec.ofNat_add]; rfl
    have e29 : t7.reg 29 = ofN r := by
      rw [rr7, rr6, if_neg (by decide), if_pos rfl, rr5, if_neg (by decide), if_neg (by decide), rr4,
        if_neg (by decide), if_neg (by decide), rr3, rr2, if_neg (by decide), if_neg (by decide), rr1, r29]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_of' (by omega), toNat_of' (by omega)]
      show (r + 1 + 18446744073709551615) % 2 ^ 64 = r
      omega
    have em : t7.mem = cpy M src dst (j + 1) := by
      rw [m7, m6, m5, m4, m3, a31, rr2, if_neg (by decide), if_pos rfl, a6, m2, m1, tm]
      show _ = (cpy M src dst j).write8 (dst + ofN j) (M.read8 (src + ofN j))
      congr 1
      rw [cpy_read_keep M src dst _ j (fun i hi => disj j (by omega) i (by omega))]
      apply BitVec.eq_of_toNat_eq
      simp
    obtain ⟨u, gu, up, um, ur⟩ := ih (j + 1) t7 (by omega) p7 e29 e6 e31 em g7.auth
    refine ⟨u, ((((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans gu).cast ?_ ?_ rfl),
      up, um, fun x h6 h29 h30 h31 => ?_⟩
    · rw [a6, a31]; simp [cpyAcc, Ssz.RISCV64.Ops.pc_add]
    · omega
    · rw [ur x h6 h29 h30 h31, rr7, rr6]
      by_cases x0 : x = 0
      · subst x0; simp [CPU.reg]
      · rw [if_neg x0, if_neg h29, rr5, if_neg x0, if_neg h31, rr4, if_neg x0, if_neg h6, rr3, rr2, if_neg x0,
          if_neg h30, rr1]

end Ssz.RISCV64.ssz_level_leaf
