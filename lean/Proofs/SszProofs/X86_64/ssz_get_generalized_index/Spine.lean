import SszProofs.X86_64.ssz_get_generalized_index.List
import SszProofs.X86_64.ssz_hash_pair.Post

/-! The placement of a chunk of a progressive node on its spine (label 65, offsets 499 to 620):
the over flag test, the walk down the spine (`spineWalk`), the bit count, and the splice of the
mixin bit, the `k` one bits, the zero bit and the `d` low bits of the remainder
(`Reference.spineIndex`). The result of the whole step is `spineRes`. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

/-! ## Pure facts -/

/-- The instructions of the walk down the spine from label 66 with `rem` and `d`. -/
def loopLen (rem d : Nat) : Nat :=
  if d < 64 ∧ 2 ^ d ≤ rem then 9 + loopLen (rem - 2 ^ d) (d + 2) else if d < 64 then 6 else 2
termination_by rem
decreasing_by
  have := Nat.two_pow_pos d
  omega

theorem loopLen_stop (rem d : Nat) (h : ¬ (d < 64 ∧ 2 ^ d ≤ rem)) : loopLen rem d = if d < 64 then 6 else 2 := by
  rw [loopLen, if_neg h]

theorem loopLen_step (rem d : Nat) (h : d < 64 ∧ 2 ^ d ≤ rem) : loopLen rem d = 9 + loopLen (rem - 2 ^ d) (d + 2) := by
  conv_lhs => rw [loopLen]
  rw [if_pos h]

theorem spineWalk_stop (rem d : Nat) (h : ¬ (d < 64 ∧ 2 ^ d ≤ rem)) : spineWalk rem d = (rem, d) := by
  rw [spineWalk, if_neg h]

theorem spineWalk_step (rem d : Nat) (h : d < 64 ∧ 2 ^ d ≤ rem) : spineWalk rem d = spineWalk (rem - 2 ^ d) (d + 2) := by
  conv_lhs => rw [spineWalk]
  rw [if_pos h]

theorem loopLen_le (rem : Nat) : ∀ d, d ≤ 64 → d % 2 = 0 → loopLen rem d ≤ 9 * ((64 - d) / 2) + 6 := by
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro d hd he
    by_cases hc : d < 64 ∧ 2 ^ d ≤ rem
    · rw [loopLen_step rem d hc]
      have h2 := ih (rem - 2 ^ d) (by have := Nat.two_pow_pos d; omega) (d + 2) (by omega) (by omega)
      omega
    · rw [loopLen_stop rem d hc]
      split <;> omega

/-- The register `r8` and the over flag after the spine step, as `spineTurn` computes them. -/
def spineRes (idx : Nat) (o : Bool) (leaf : Nat) : Nat × Bool :=
  if o then (idx, true)
  else if Nat.log2 idx + 1 + spineAdded leaf ≤ 64 then (spineIndex idx leaf, false) else (idx, true)

theorem spineTurn_eq (st : GState) (leaf next : Nat) (pk : Bool) :
    spineTurn st leaf next pk = ⟨next, (spineRes st.index st.over leaf).1, pk, (spineRes st.index st.over leaf).2⟩ := by
  unfold spineTurn spineRes
  by_cases ho : st.over = true
  · simp [ho]
  · by_cases hb : Nat.log2 st.index + 1 + spineAdded leaf ≤ 64 <;> simp [ho, hb]

theorem spineRes_lt (idx : Nat) (o : Bool) (leaf : Nat) (hi : idx < 2 ^ 64) (hl : leaf < 2 ^ 64)
    (hpos : o = false → 1 ≤ idx) : (spineRes idx o leaf).1 < 2 ^ 64 := by
  unfold spineRes
  split_ifs with h1 h2
  · exact hi
  · exact (spineIndex_lt_iff (hpos (by simpa using h1)) hl).mpr h2
  · exact hi

theorem spineRes_pos (idx : Nat) (o : Bool) (leaf : Nat) (hi : idx < 2 ^ 64) (hl : leaf < 2 ^ 64)
    (hpos : o = false → 1 ≤ idx) : (spineRes idx o leaf).2 = false → 1 ≤ (spineRes idx o leaf).1 := by
  unfold spineRes
  split_ifs with h1 h2
  · intro h; cases h
  · intro _
    show 1 ≤ spineIndex idx leaf
    have hi1 := hpos (by simpa using h1)
    have hb := spineIndex_bits hi1 hl
    have h2' : 2 ≤ spineAdded leaf := by simp only [spineAdded]; omega
    by_contra hz
    have hz0 : spineIndex idx leaf = 0 := by omega
    rw [hz0] at hb
    simp at hb
    omega
  · intro h; cases h

/-- The data accesses of the spine step (without the next step). -/
def spineAcc (P idx : Nat) (o : Bool) (leaf : Nat) : List DataAccess :=
  [rd (P + 16)] ++ (if o then [] else
    if Nat.log2 idx + 1 + spineAdded leaf ≤ 64 then [wr (P + 24), rd (P + 24)] else [wr (P + 16)])

/-- The instructions of the spine step (without the next step). -/
def spineLen (idx : Nat) (o : Bool) (leaf : Nat) : Nat :=
  2 + (if o then 0 else 1 + loopLen leaf 0 + 7 + (if Nat.log2 idx + 1 + spineAdded leaf ≤ 64 then 13 else 2))

theorem spineLen_le (idx : Nat) (o : Bool) (leaf : Nat) : spineLen idx o leaf ≤ 320 := by
  have h := loopLen_le leaf 0 (by omega) (by omega)
  unfold spineLen
  split_ifs <;> omega

/-! The machine's computation of the splice, step by step, and its value. -/

abbrev sp1 (idx : Nat) : Nat := idx * 2 % 2 ^ 64
abbrev sp2 (idx d : Nat) : Nat := (sp1 idx <<< (d / 2)) % 2 ^ 64
abbrev sp3 (idx d : Nat) : Nat := sp2 idx d ||| (2 ^ (d / 2) - 1)
abbrev sp4 (idx d : Nat) : Nat := sp3 idx d * 2 % 2 ^ 64
abbrev sp5 (idx d : Nat) : Nat := (sp4 idx d <<< d) % 2 ^ 64
abbrev sp6 (idx d rem : Nat) : Nat := sp5 idx d ||| rem

theorem or_pow (a k b : Nat) (hb : b < 2 ^ k) : (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  have := Nat.shiftLeft_add_eq_or_of_lt (i := k) hb a
  rw [Nat.shiftLeft_eq] at this
  exact this.symm

theorem sp6_eq (idx leaf rem d : Nat) (hw : spineWalk leaf 0 = (rem, d)) (hi : 1 ≤ idx) (hl : leaf < 2 ^ 64)
    (hb : Nat.log2 idx + 1 + spineAdded leaf ≤ 64) :
    d ≤ 61 ∧ rem < 2 ^ d ∧ sp6 idx d rem = spineIndex idx leaf := by
  obtain ⟨h1, h2, h3⟩ : rem < 2 ^ d ∧ d ≤ 64 ∧ d % 2 = 0 := by simpa [hw] using spineWalk_rem_lt hl
  have hadd : spineAdded leaf = 2 + d / 2 + d := by unfold spineAdded; simp only [hw]
  have hV : spineIndex idx leaf = ((2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1)) * 2) * 2 ^ d + rem := by
    unfold spineIndex spineAppend; simp only [hw]
  have hlt : spineIndex idx leaf < 2 ^ 64 := (spineIndex_lt_iff hi hl).mpr hb
  rw [hadd] at hb
  have hd61 : d ≤ 61 := by omega
  refine ⟨hd61, h1, ?_⟩
  rw [hV] at hlt ⊢
  have hA : 1 ≤ 2 ^ (d / 2) := Nat.two_pow_pos _
  have hD : 1 ≤ 2 ^ d := Nat.two_pow_pos _
  have e1 : 2 * idx ≤ 2 * idx * 2 ^ (d / 2) := Nat.le_mul_of_pos_right _ hA
  have e2 : (2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1)) * 2 ≤
      ((2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1)) * 2) * 2 ^ d := Nat.le_mul_of_pos_right _ hD
  have s1 : sp1 idx = 2 * idx := by
    unfold sp1; rw [Nat.mul_comm]; exact Nat.mod_eq_of_lt (by omega)
  have s2 : sp2 idx d = 2 * idx * 2 ^ (d / 2) := by
    unfold sp2; rw [s1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : sp3 idx d = 2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1) := by
    unfold sp3; rw [s2]; exact or_pow _ _ _ (by omega)
  have s4 : sp4 idx d = (2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1)) * 2 := by
    unfold sp4; rw [s3]; exact Nat.mod_eq_of_lt (by omega)
  have s5 : sp5 idx d = ((2 * idx * 2 ^ (d / 2) + (2 ^ (d / 2) - 1)) * 2) * 2 ^ d := by
    unfold sp5; rw [s4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  unfold sp6; rw [s5]; exact or_pow _ _ _ h1

theorem shl1_val (n : Nat) (hn : n < 64) : (1 <<< n) % 2 ^ 64 = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)

theorem nv_sub (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem shr1 (x : Nat) (hx : x < 2 ^ 64) : nv x >>> ((1 : BitVec 8).toNat % 64) = nv (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nv_toNat hx, show (1 : BitVec 8).toNat % 64 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, nv_toNat (by omega)]

theorem lea2 (x y : Nat) : nv x + nv y * 1 + 2 = nv (x + y + 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : Val).toNat = 1 := rfl
  have h2 : (2 : Val).toNat = 2 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1, h2]
  omega

theorem lea1 (x y : Nat) : nv x + nv y * 1 + 1 = nv (x + y + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : Val).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

theorem ov_iff (o : Bool) : decide (nv (if o then 1 else 0) = (0 : Val)) = !o := by
  cases o <;> decide

theorem accCmpI (x : Cpu) (w : Val) (r : GPR) : accessOf (cmpI r w) x = [] := by
  simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

/-! ## The instructions -/

def clRdx : Instr := ⟨.shift .shl .q (.reg .rdx) .cl, 3⟩
def subRS : Instr := ⟨.bin .sub .q (.reg .rsi) (.reg .rdx), 3⟩
def addC2 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 2), 4⟩
def cmpOv : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x10}) (.imm 0), 6⟩
def shrOne (r : GPR) : Instr := ⟨.shift .shr .q (.reg r) (.imm8 1), 3⟩
def leaA : Instr := ⟨.lea .q .rdx {base := some .rdx, index := some .rcx, scale := .s1, disp := 2}, 5⟩
def bsrA : Instr := ⟨.bitcnt .bsr .q .rax (.reg .r8), 4⟩
def leaB : Instr := ⟨.lea .q .rax {base := some .rax, index := some .rdx, scale := .s1, disp := 1}, 5⟩
def stOv : Instr := sti .rsp 0x10 1 9
def stSp24 : Instr := st .rsp .rcx 0x18 5
def movEax1 : Instr := movD .rax 1 5
def shlClRax : Instr := ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
def decRax : Instr := ⟨.un .dec .q (.reg .rax), 3⟩
def orRax : Instr := ⟨.bin .or .q (.reg .r8) (.reg .rax), 3⟩
def ldSp24 : Instr := ld .rcx .rsp 0x18 5

theorem sp_l1 : listed gi 499 [cmpOv, jc .ne 0xffffffffffffffed 2] = true := by decide +kernel
theorem sp_l2 : listed gi 507 [xorC] = true := by decide +kernel
theorem sp_l3 : listed gi 509 [cmpI .rcx 0x40, jc .ae 0x16 2] = true := by decide +kernel
theorem sp_l4 : listed gi 515 [movD .rdx 1 5] = true := by decide +kernel
theorem sp_l5 : listed gi 520 [clRdx] = true := by decide +kernel
theorem sp_l6 : listed gi 523 [cmpR .rsi .rdx, jc .b 9 2] = true := by decide +kernel
theorem sp_l7 : listed gi 528 [subRS] = true := by decide +kernel
theorem sp_l8 : listed gi 531 [addC2] = true := by decide +kernel
theorem sp_l9 : listed gi 535 [jm 0xffffffffffffffe4 2] = true := by decide +kernel
theorem sp_m1 : listed gi 537 [movR .rdx .rcx] = true := by decide +kernel
theorem sp_m2 : listed gi 540 [shrOne .rdx] = true := by decide +kernel
theorem sp_m3 : listed gi 543 [leaA] = true := by decide +kernel
theorem sp_m4 : listed gi 548 [bsrA] = true := by decide +kernel
theorem sp_m5 : listed gi 552 [leaB] = true := by decide +kernel
theorem sp_m6 : listed gi 557 [cmpI .rax 0x40, jc .a 0x2c 2] = true := by decide +kernel
theorem sp_o1 : listed gi 563 [stSp24] = true := by decide +kernel
theorem sp_o2 : listed gi 568 [shrOne .rcx] = true := by decide +kernel
theorem sp_o3 : listed gi 571 [shl1I] = true := by decide +kernel
theorem sp_o4 : listed gi 574 [movEax1] = true := by decide +kernel
theorem sp_o5 : listed gi 579 [shlClRax] = true := by decide +kernel
theorem sp_o6 : listed gi 582 [decRax] = true := by decide +kernel
theorem sp_o7 : listed gi 585 [shlClI] = true := by decide +kernel
theorem sp_o8 : listed gi 588 [orRax] = true := by decide +kernel
theorem sp_o9 : listed gi 591 [shl1I] = true := by decide +kernel
theorem sp_o10 : listed gi 594 [ldSp24] = true := by decide +kernel
theorem sp_o11 : listed gi 599 [shlClI] = true := by decide +kernel
theorem sp_o12 : listed gi 602 [orRS] = true := by decide +kernel
theorem sp_o13 : listed gi 605 [jm 0xffffffffffffff89 2] = true := by decide +kernel
theorem sp_v1 : listed gi 607 [stOv] = true := by decide +kernel
theorem sp_v2 : listed gi 616 [jm 0xffffffffffffff7b 5] = true := by decide +kernel

/-- A shift of a register by `CL`, with `rcx` holding a count below 64. -/
theorem shlcl_val (s : Cpu) (x n : Nat) (hn : n < 64) (rcx : s.regs.get .rcx = nv n) (r : GPR)
    (hr : s.regs.get r = nv x) : s.regs.get r <<< clCount s = nv ((x <<< n) % 2 ^ 64) := by
  rw [clCount_eq, rcx, nv_toNat (by omega), Nat.mod_eq_of_lt hn, hr, shl_nv]

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Labels 66 and 67 (offsets 509 to 536): the walk down the spine, `spineWalk`. -/
theorem seg_spineLoop (rem : Nat) : ∀ (d : Nat) (u : Cpu) (k : Nat), Com e m a k u → u.rip = pcAt e.link 509 →
    rem < 2 ^ 64 → d < 2 ^ 64 → u.regs.get .rcx = nv d → u.regs.get .rsi = nv rem →
    ∃ tr t, Piece e u t tr [] (loopLen rem d) ∧ Com e m a k t ∧ t.rip = pcAt e.link 537 ∧
      t.regs.get .rcx = nv (spineWalk rem d).2 ∧ t.regs.get .rsi = nv (spineWalk rem d).1 ∧
      (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem := by
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro d u k c pc hr hd rcx rsi
    have room := h.room.1
    have v := h.adm.valid
    obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 509 (cmpI .rcx 0x40) .ae 0x16 2 sp_l3 537 (by decide)
      (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegImm_step u c.live .rcx 0x40 4)
    rw [accCmpI] at p1
    rw [ae_sub, rcx, nv_toNat hd, show (0x40 : Val).toNat = 64 from rfl] at r1
    have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
    by_cases hd64 : d < 64
    swap
    · have hge : 64 ≤ d := by omega
      simp only [hge, decide_true, if_true] at r1
      have hw : ¬ (d < 64 ∧ 2 ^ d ≤ rem) := fun hh => hd64 hh.1
      refine ⟨tr1, t1, ?_, c1, r1, ?_, ?_, ?_, by rw [m1]⟩
      · have hl : 2 = loopLen rem d := by
          have := loopLen_stop rem d hw
          rw [if_neg hd64] at this
          omega
        rw [← hl]; exact p1
      · rw [spineWalk_stop rem d hw, g1, rcx]
      · rw [spineWalk_stop rem d hw, g1, rsi]
      · intro g _ _ _; rw [g1]
    have hnge : ¬ 64 ≤ d := by omega
    simp only [hnge, decide_false, Bool.false_eq_true, if_false] at r1
    obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 515 (movD .rdx 1 5) sp_l4 t1 r1 l1 (c1.text h) c1.rsp rfl rfl
      (t1.regs.set .rdx (nv 1)) t1.mem
      (by rw [movD, movImmD_step t1 l1, show ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 by decide])
      (by rw [movD, movImmD_step t1 l1]) (by rw [movD, movImmD_step t1 l1]) (by rw [movD, movImmD_step t1 l1]; exact l1)
    rw [movD, acc_movImmD] at p2
    have c2 := c1.set l2 .rdx _ (by simp [comRegs]) g2 m2
    have rcx2 : u2.regs.get .rcx = nv d := by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, rcx]
    have rdx2 : u2.regs.get .rdx = nv 1 := by rw [g2, Regs.get_set_same]
    have cl2 : clCount u2 = d := by rw [clCount_eq, rcx2, nv_toNat hd, Nat.mod_eq_of_lt hd64]
    have hp : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hd64
    obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 520 clRdx sp_l5 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
      (u2.regs.set .rdx (nv (2 ^ d))) u2.mem
      (by rw [clRdx, shlCl_step u2 l2, cl2, rdx2, shl_nv, shl1_val d hd64])
      (by rw [clRdx, shlCl_step u2 l2]) (by rw [clRdx, shlCl_step u2 l2]) (by rw [clRdx, shlCl_step u2 l2]; exact l2)
    rw [clRdx, acc_shift] at p3
    have c3 := c2.set l3 .rdx _ (by simp [comRegs]) g3 m3
    have rsi3 : u3.regs.get .rsi = nv rem := by
      rw [g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1, rsi]
    have rdx3 : u3.regs.get .rdx = nv (2 ^ d) := by rw [g3, Regs.get_set_same]
    obtain ⟨tr4, t4, p4, g4, m4, l4, r4⟩ := flag_jump' e room v 523 (cmpR .rsi .rdx) .b 9 2 sp_l6 537 (by decide)
      (by decide +kernel) u3 rp3 l3 (c3.text h) c3.rsp rfl rfl _ _ (cmpRegReg_step u3 l3 .rsi .rdx 3)
    have acc4 : accessOf (cmpR .rsi .rdx) u3 = [] := by
      simp [accessOf, cmpR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
    rw [acc4] at p4
    rw [b_sub, rsi3, rdx3, nv_toNat hr, nv_toNat hp] at r4
    have c4 := c3.frame (t := t4) l4 (fun g _ => by rw [g4]) m4
    by_cases hlt : rem < 2 ^ d
    · simp only [hlt, decide_true, if_true] at r4
      have hw : ¬ (d < 64 ∧ 2 ^ d ≤ rem) := fun hh => by omega
      refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, t4, ?_, c4, r4, ?_, ?_, ?_, by rw [m4, m3, m2, m1]⟩
      · have hl : 2 + 1 + 1 + 2 = loopLen rem d := by
          have := loopLen_stop rem d hw
          rw [if_pos hd64] at this
          omega
        have hP := ((p1.append p2).append p3).append p4
        rw [hl] at hP
        simpa using hP
      · rw [spineWalk_stop rem d hw, g4, g3, Regs.get_set_ne _ _ _ _ (by decide), rcx2]
      · rw [spineWalk_stop rem d hw, g4, rsi3]
      · intro g h1 h2 h3'
        rw [g4, g3, Regs.get_set_ne _ _ _ _ (Ne.symm h2), g2, Regs.get_set_ne _ _ _ _ (Ne.symm h2), g1]
    have hle : 2 ^ d ≤ rem := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, if_false] at r4
    have rsi4 : t4.regs.get .rsi = nv rem := by rw [g4, rsi3]
    have rdx4 : t4.regs.get .rdx = nv (2 ^ d) := by rw [g4, rdx3]
    obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 528 subRS sp_l7 t4 r4 l4 (c4.text h) c4.rsp rfl rfl
      (t4.regs.set .rsi (nv (rem - 2 ^ d))) t4.mem
      (by rw [subRS, subRR_step t4 l4, rsi4, rdx4, nv_sub rem (2 ^ d) hle hr])
      (by rw [subRS, subRR_step t4 l4]) (by rw [subRS, subRR_step t4 l4]) (by rw [subRS, subRR_step t4 l4]; exact l4)
    rw [subRS, accessOf_binRegReg] at p5
    have c5 := c4.set l5 .rsi _ (by simp [comRegs]) g5 m5
    have rcx5 : u5.regs.get .rcx = nv d := by
      rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, g3, Regs.get_set_ne _ _ _ _ (by decide), rcx2]
    obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 531 addC2 sp_l8 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
      (u5.regs.set .rcx (nv (d + 2))) u5.mem
      (by rw [addC2, addRI_step u5 l5, rcx5, ofNat_add_lit])
      (by rw [addC2, addRI_step u5 l5]) (by rw [addC2, addRI_step u5 l5]) (by rw [addC2, addRI_step u5 l5]; exact l5)
    rw [addC2, accessOf_binRegImm] at p6
    have c6 := c5.set l6 .rcx _ (by simp [comRegs]) g6 m6
    obtain ⟨tr7, t7, p7, g7, m7, l7, r7⟩ := jmp' e room v 535 0xffffffffffffffe4 2 sp_l9 509 (by decide)
      (by decide +kernel) u6 rp6 l6 (c6.text h) c6.rsp
    have c7 := c6.frame (t := t7) l7 (fun g _ => by rw [g7]) m7
    have rcx7 : t7.regs.get .rcx = nv (d + 2) := by rw [g7, g6, Regs.get_set_same]
    have rsi7 : t7.regs.get .rsi = nv (rem - 2 ^ d) := by
      rw [g7, g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_same]
    obtain ⟨tr8, t8, p8, c8, r8, rcx8, rsi8, oth8, m8⟩ := ih (rem - 2 ^ d) (by have := Nat.two_pow_pos d; omega)
      (d + 2) t7 k c7 r7 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr) (by omega) rcx7 rsi7
    have hc : d < 64 ∧ 2 ^ d ≤ rem := ⟨hd64, hle⟩
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8, t8, ?_, c8, r8, ?_, ?_, ?_, ?_⟩
    · have hP := ((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8
      have hl : 2 + 1 + 1 + 2 + 1 + 1 + 1 + loopLen (rem - 2 ^ d) (d + 2) = loopLen rem d := by
        have := loopLen_step rem d hc; omega
      rw [hl] at hP
      simpa using hP
    · rw [spineWalk_step rem d hc]; exact rcx8
    · rw [spineWalk_step rem d hc]; exact rsi8
    · intro g h1 h2 h3'
      rw [oth8 g h1 h2 h3', g7, g6, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g5, Regs.get_set_ne _ _ _ _ (Ne.symm h3'), g4, g3,
        Regs.get_set_ne _ _ _ _ (Ne.symm h2), g2, Regs.get_set_ne _ _ _ _ (Ne.symm h2), g1]
    · rw [m8, m7, m6, m5, m4, m3, m2, m1]

/-- Offsets 563 to 606: the splice of the mixin bit, the `k` one bits, the zero bit and the `d` low
bits of the remainder into the index; the bit count was checked. -/
theorem seg_spineOk {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 563) (idx d rem : Nat)
    (hd : d < 64) (hdk : d / 2 < 64) (hr : rem < 2 ^ 64) (hi : idx < 2 ^ 64)
    (r8 : u.regs.get .r8 = nv idx) (rcx : u.regs.get .rcx = nv d) (rsi : u.regs.get .rsi = nv rem) :
    ∃ tr t, Piece e u t tr [wr (sp e + 24), rd (sp e + 24)] 13 ∧ Com e m a k t ∧ t.rip = pcAt e.link 488 ∧
      t.regs.get .r8 = nv (sp6 idx d rem) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → t.regs.get g = u.regs.get g) ∧
      t.mem = u.mem.writeSize .q (nv (sp e + 24)) (nv d) := by
  have room := h.room.1
  have v := h.adm.valid
  have nz1 : (1 : BitVec 8).toNat % 64 ≠ 0 := by decide
  have hdk' : d / 2 < 2 ^ 64 := by omega
  have hd' : d < 2 ^ 64 := by omega
  have a24 : u.regs.get .rsp + 0x18 = nv (sp e + 24) := by rw [c.rsp]; exact sp_add e 24
  -- 563: store d
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 563 stSp24 sp_o1 u pc c.live (c.text h) c.rsp rfl rfl
    u.regs (u.mem.writeSize .q (nv (sp e + 24)) (nv d)) (by rw [stSp24, st, movStore_step u c.live])
    (by rw [stSp24, st, movStore_step u c.live, a24, rcx]) (by rw [stSp24, st, movStore_step u c.live])
    (by rw [stSp24, st, movStore_step u c.live]; exact c.live)
  rw [stSp24, st, accessOf_store, a24] at p1
  have c1 : Com e m a k u1 := c.store h l1 (fun g _ => by rw [g1]) 24 (by omega) _ m1
  -- 568: k
  have rcx1 : u1.regs.get .rcx = nv d := by rw [g1, rcx]
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 568 (shrOne .rcx) sp_o2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rcx (nv (d / 2))) u1.mem
    (by rw [shrOne, shrI_step u1 l1 _ _ _ nz1, rcx1, shr1 d hd', g1])
    (by rw [shrOne, shrI_step u1 l1 _ _ _ nz1]) (by rw [shrOne, shrI_step u1 l1 _ _ _ nz1])
    (by rw [shrOne, shrI_step u1 l1 _ _ _ nz1]; exact l1)
  rw [shrOne, acc_shift] at p2
  have c2 := c1.set l2 .rcx _ (by simp [comRegs]) g2 m2
  -- 571: the mixin bit
  have r8_2 : u2.regs.get .r8 = nv idx := by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, r8]
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 571 shl1I sp_o3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .r8 (nv (sp1 idx))) u2.mem
    (by rw [shl1I, shlI_step u2 l2 _ _ _ nz1, r8_2, shl1])
    (by rw [shl1I, shlI_step u2 l2 _ _ _ nz1]) (by rw [shl1I, shlI_step u2 l2 _ _ _ nz1])
    (by rw [shl1I, shlI_step u2 l2 _ _ _ nz1]; exact l2)
  rw [shl1I, acc_shift] at p3
  have c3 := c2.set l3 .r8 _ (by simp [comRegs]) g3 m3
  -- 574: rax = 1
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 574 movEax1 sp_o4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rax (nv 1)) u3.mem
    (by rw [movEax1, movD, movImmD_step u3 l3, show ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 by decide])
    (by rw [movEax1, movD, movImmD_step u3 l3]) (by rw [movEax1, movD, movImmD_step u3 l3])
    (by rw [movEax1, movD, movImmD_step u3 l3]; exact l3)
  rw [movEax1, movD, acc_movImmD] at p4
  have c4 := c3.set l4 .rax _ (by simp [comRegs]) g4 m4
  -- 579: rax = 2^k
  have rcx4 : u4.regs.get .rcx = nv (d / 2) := by
    rw [g4, Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_same]
  have rax4 : u4.regs.get .rax = nv 1 := by rw [g4, Regs.get_set_same]
  have cl4 : clCount u4 = d / 2 := by rw [clCount_eq, rcx4, nv_toNat hdk', Nat.mod_eq_of_lt hdk]
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 579 shlClRax sp_o5 u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
    (u4.regs.set .rax (nv (2 ^ (d / 2)))) u4.mem
    (by rw [shlClRax, shlCl_step u4 l4, cl4, rax4, shl_nv, shl1_val _ hdk])
    (by rw [shlClRax, shlCl_step u4 l4]) (by rw [shlClRax, shlCl_step u4 l4])
    (by rw [shlClRax, shlCl_step u4 l4]; exact l4)
  rw [shlClRax, acc_shift] at p5
  have c5 := c4.set l5 .rax _ (by simp [comRegs]) g5 m5
  -- 582: rax = 2^k - 1
  have hpk : 2 ^ (d / 2) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hdk
  have hpk1 : 1 ≤ 2 ^ (d / 2) := Nat.two_pow_pos _
  have rax5 : u5.regs.get .rax = nv (2 ^ (d / 2)) := by rw [g5, Regs.get_set_same]
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 582 decRax sp_o6 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
    (u5.regs.set .rax (nv (2 ^ (d / 2) - 1))) u5.mem
    (by rw [decRax, dec_step u5 l5, rax5, show (1#64 : Val) = nv 1 from rfl, nv_sub _ 1 hpk1 hpk])
    (by rw [decRax, dec_step u5 l5]) (by rw [decRax, dec_step u5 l5]) (by rw [decRax, dec_step u5 l5]; exact l5)
  rw [decRax, acc_dec] at p6
  have c6 := c5.set l6 .rax _ (by simp [comRegs]) g6 m6
  -- 585: shift by k
  have rcx6 : u6.regs.get .rcx = nv (d / 2) := by
    rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), rcx4]
  have r8_6 : u6.regs.get .r8 = nv (sp1 idx) := by
    rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
      Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_same]
  have cl6 : clCount u6 = d / 2 := by rw [clCount_eq, rcx6, nv_toNat hdk', Nat.mod_eq_of_lt hdk]
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e room 585 shlClI sp_o7 u6 rp6 l6 (c6.text h) c6.rsp rfl rfl
    (u6.regs.set .r8 (nv (sp2 idx d))) u6.mem
    (by rw [shlClI, shlCl_step u6 l6, cl6, r8_6, shl_nv])
    (by rw [shlClI, shlCl_step u6 l6]) (by rw [shlClI, shlCl_step u6 l6]) (by rw [shlClI, shlCl_step u6 l6]; exact l6)
  rw [shlClI, acc_shift] at p7
  have c7 := c6.set l7 .r8 _ (by simp [comRegs]) g7 m7
  -- 588: or the ones
  have r8_7 : u7.regs.get .r8 = nv (sp2 idx d) := by rw [g7, Regs.get_set_same]
  have rax7 : u7.regs.get .rax = nv (2 ^ (d / 2) - 1) := by
    rw [g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_same]
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e room 588 orRax sp_o8 u7 rp7 l7 (c7.text h) c7.rsp rfl rfl
    (u7.regs.set .r8 (nv (sp3 idx d))) u7.mem
    (by rw [orRax, orRR_step u7 l7, r8_7, rax7, or_nv _ _ (Nat.mod_lt _ (by decide)) (by omega)])
    (by rw [orRax, orRR_step u7 l7]) (by rw [orRax, orRR_step u7 l7]) (by rw [orRax, orRR_step u7 l7]; exact l7)
  rw [orRax, accessOf_binRegReg] at p8
  have c8 := c7.set l8 .r8 _ (by simp [comRegs]) g8 m8
  -- 591: the zero bit
  have r8_8 : u8.regs.get .r8 = nv (sp3 idx d) := by rw [g8, Regs.get_set_same]
  obtain ⟨tr9, u9, p9, g9, m9, rp9, l9⟩ := one_step e room 591 shl1I sp_o9 u8 rp8 l8 (c8.text h) c8.rsp rfl rfl
    (u8.regs.set .r8 (nv (sp4 idx d))) u8.mem
    (by rw [shl1I, shlI_step u8 l8 _ _ _ nz1, r8_8, shl1])
    (by rw [shl1I, shlI_step u8 l8 _ _ _ nz1]) (by rw [shl1I, shlI_step u8 l8 _ _ _ nz1])
    (by rw [shl1I, shlI_step u8 l8 _ _ _ nz1]; exact l8)
  rw [shl1I, acc_shift] at p9
  have c9 := c8.set l9 .r8 _ (by simp [comRegs]) g9 m9
  -- 594: reload d
  have a24' : u9.regs.get .rsp + 0x18 = nv (sp e + 24) := by rw [c9.rsp]; exact sp_add e 24
  have mem9 : u9.mem = u.mem.writeSize .q (nv (sp e + 24)) (nv d) := by
    rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  have rd24 : u9.mem.readSize .q (u9.regs.get .rsp + 0x18) = nv d := by rw [a24', mem9, load_store]
  obtain ⟨tr10, u10, p10, g10, m10, rp10, l10⟩ := one_step e room 594 ldSp24 sp_o10 u9 rp9 l9 (c9.text h) c9.rsp rfl rfl
    (u9.regs.set .rcx (nv d)) u9.mem (by rw [ldSp24, ld, movLoad_step u9 l9, rd24])
    (by rw [ldSp24, ld, movLoad_step u9 l9]) (by rw [ldSp24, ld, movLoad_step u9 l9])
    (by rw [ldSp24, ld, movLoad_step u9 l9]; exact l9)
  rw [ldSp24, ld, accessOf_load, a24'] at p10
  have c10 := c9.set l10 .rcx _ (by simp [comRegs]) g10 m10
  -- 599: shift by d
  have r8_10 : u10.regs.get .r8 = nv (sp4 idx d) := by
    rw [g10, Regs.get_set_ne _ _ _ _ (by decide), g9, Regs.get_set_same]
  have cl10 : clCount u10 = d := by rw [clCount_eq, g10, Regs.get_set_same, nv_toNat hd', Nat.mod_eq_of_lt hd]
  obtain ⟨tr11, u11, p11, g11, m11, rp11, l11⟩ := one_step e room 599 shlClI sp_o11 u10 rp10 l10 (c10.text h) c10.rsp
    rfl rfl (u10.regs.set .r8 (nv (sp5 idx d))) u10.mem
    (by rw [shlClI, shlCl_step u10 l10, cl10, r8_10, shl_nv])
    (by rw [shlClI, shlCl_step u10 l10]) (by rw [shlClI, shlCl_step u10 l10])
    (by rw [shlClI, shlCl_step u10 l10]; exact l10)
  rw [shlClI, acc_shift] at p11
  have c11 := c10.set l11 .r8 _ (by simp [comRegs]) g11 m11
  -- 602: or the remainder
  have r8_11 : u11.regs.get .r8 = nv (sp5 idx d) := by rw [g11, Regs.get_set_same]
  have rsi11 : u11.regs.get .rsi = nv rem := by
    rw [g11, Regs.get_set_ne _ _ _ _ (by decide), g10, Regs.get_set_ne _ _ _ _ (by decide), g9,
      Regs.get_set_ne _ _ _ _ (by decide), g8, Regs.get_set_ne _ _ _ _ (by decide), g7,
      Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5,
      Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1, rsi]
  obtain ⟨tr12, u12, p12, g12, m12, rp12, l12⟩ := one_step e room 602 orRS sp_o12 u11 rp11 l11 (c11.text h) c11.rsp
    rfl rfl (u11.regs.set .r8 (nv (sp6 idx d rem))) u11.mem
    (by rw [orRS, orRR_step u11 l11, r8_11, rsi11, or_nv _ _ (Nat.mod_lt _ (by decide)) hr])
    (by rw [orRS, orRR_step u11 l11]) (by rw [orRS, orRR_step u11 l11]) (by rw [orRS, orRR_step u11 l11]; exact l11)
  rw [orRS, accessOf_binRegReg] at p12
  have c12 := c11.set l12 .r8 _ (by simp [comRegs]) g12 m12
  obtain ⟨tr13, t13, p13, g13, m13, l13, r13⟩ := jmp' e room v 605 0xffffffffffffff89 2 sp_o13 488 (by decide)
    (by decide +kernel) u12 rp12 l12 (c12.text h) c12.rsp
  have c13 := c12.frame (t := t13) l13 (fun g _ => by rw [g13]) m13
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10 ++ tr11 ++ tr12 ++ tr13, t13, ?_, c13, r13,
    by rw [g13, g12, Regs.get_set_same], ?_, ?_⟩
  · have hP := (((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append
      p9).append p10).append p11).append p12).append p13
    simpa [wr, rd] using hP
  · intro g h1 h2 h3
    rw [g13, g12, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g11, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g10,
      Regs.get_set_ne _ _ _ _ (Ne.symm h2), g9, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g8,
      Regs.get_set_ne _ _ _ _ (Ne.symm h3), g7, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g6,
      Regs.get_set_ne _ _ _ _ (Ne.symm h1), g5, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g4,
      Regs.get_set_ne _ _ _ _ (Ne.symm h1), g3, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g2,
      Regs.get_set_ne _ _ _ _ (Ne.symm h2), g1]
  · rw [m13, m12, m11, m10, mem9]

/-- Label 65 (offset 499): the spine step, to label 53 (offset 488). -/
theorem seg_spine {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 499) (idx leaf : Nat) (o : Bool)
    (hi : idx < 2 ^ 64) (hpos : o = false → 1 ≤ idx) (hl : leaf < 2 ^ 64)
    (r8 : u.regs.get .r8 = nv idx) (rsi : u.regs.get .rsi = nv leaf)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0)) :
    ∃ tr t, Piece e u t tr (spineAcc (sp e) idx o leaf) (spineLen idx o leaf) ∧ Com e m a k t ∧
      t.rip = pcAt e.link 488 ∧ t.regs.get .r8 = nv (spineRes idx o leaf).1 ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .r8 → t.regs.get g = u.regs.get g) ∧
      t.mem.readSize .q (nv (sp e + 16)) = nv (if (spineRes idx o leaf).2 then 1 else 0) := by
  have rm := h.room
  have room := h.room.1
  have v := h.adm.valid
  have a16 : nv (sp e) + 0x10 = nv (sp e + 16) := sp_add e 16
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 499 cmpOv .ne 0xffffffffffffffed 2 sp_l1 488 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpMI_step u c.live .rsp 0x10 0 6)
  rw [cmpOv, acc_cmpMI, c.rsp, a16] at p1
  rw [ne_sub, c.rsp, a16, flag, ov_iff] at r1
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  cases o
  swap
  · -- the over flag is set: nothing changes
    simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at r1
    refine ⟨tr1, t1, ?_, c1, r1, by rw [g1, r8]; simp [spineRes], ?_, ?_⟩
    · simpa [spineAcc, spineLen, rd] using p1
    · intro g _ _ _ _ _; rw [g1]
    · rw [m1, flag]; simp [spineRes]
  have hidx1 : 1 ≤ idx := hpos rfl
  simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at r1
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 507 xorC sp_l2 t1 r1 l1 (c1.text h) c1.rsp rfl rfl
    (t1.regs.set .rcx 0) t1.mem (by rw [xorC, zeroD_step t1 l1]) (by rw [xorC, zeroD_step t1 l1])
    (by rw [xorC, zeroD_step t1 l1]) (by rw [xorC, zeroD_step t1 l1]; exact l1)
  have acc2 : accessOf xorC t1 = [] := by
    simp [accessOf, xorC, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc2] at p2
  have c2 := c1.set l2 .rcx _ (by simp [comRegs]) g2 m2
  have rcx2 : u2.regs.get .rcx = nv 0 := by rw [g2, Regs.get_set_same]; rfl
  have rsi2 : u2.regs.get .rsi = nv leaf := by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, rsi]
  obtain ⟨tr3, t3, p3, c3, rp3, rcx3, rsi3, oth3, m3⟩ := seg_spineLoop h leaf 0 u2 k c2 rp2 hl (by decide) rcx2 rsi2
  obtain ⟨rem, d, hw⟩ : ∃ rem d, spineWalk leaf 0 = (rem, d) := ⟨(spineWalk leaf 0).1, (spineWalk leaf 0).2, rfl⟩
  rw [hw] at rcx3 rsi3
  change t3.regs.get .rcx = nv d at rcx3
  change t3.regs.get .rsi = nv rem at rsi3
  obtain ⟨hrem, hd64, hdev⟩ : rem < 2 ^ d ∧ d ≤ 64 ∧ d % 2 = 0 := by simpa [hw] using spineWalk_rem_lt hl
  have hadd : spineAdded leaf = 2 + d / 2 + d := by unfold spineAdded; simp only [hw]
  have hr64 : rem < 2 ^ 64 := by
    have : 2 ^ d ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hd64
    omega
  have nz1 : (1 : BitVec 8).toNat % 64 ≠ 0 := by decide
  have hd' : d < 2 ^ 64 := by omega
  -- 537: rdx = d
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 537 (movR .rdx .rcx) sp_m1 t3 rp3 c3.live (c3.text h) c3.rsp rfl rfl
    (t3.regs.set .rdx (nv d)) t3.mem (by rw [movR, movReg_step t3 c3.live, rcx3])
    (by rw [movR, movReg_step t3 c3.live]) (by rw [movR, movReg_step t3 c3.live])
    (by rw [movR, movReg_step t3 c3.live]; exact c3.live)
  rw [movR, accessOf_movReg] at p4
  have c4 := c3.set l4 .rdx _ (by simp [comRegs]) g4 m4
  -- 540: rdx = d / 2
  have rdx4 : u4.regs.get .rdx = nv d := by rw [g4, Regs.get_set_same]
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 540 (shrOne .rdx) sp_m2 u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
    (u4.regs.set .rdx (nv (d / 2))) u4.mem
    (by rw [shrOne, shrI_step u4 l4 _ _ _ nz1, rdx4, shr1 d hd'])
    (by rw [shrOne, shrI_step u4 l4 _ _ _ nz1]) (by rw [shrOne, shrI_step u4 l4 _ _ _ nz1])
    (by rw [shrOne, shrI_step u4 l4 _ _ _ nz1]; exact l4)
  rw [shrOne, acc_shift] at p5
  have c5 := c4.set l5 .rdx _ (by simp [comRegs]) g5 m5
  -- 543: rdx = d / 2 + d + 2
  have rdx5 : u5.regs.get .rdx = nv (d / 2) := by rw [g5, Regs.get_set_same]
  have rcx5 : u5.regs.get .rcx = nv d := by rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), rcx3]
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 543 leaA sp_m3 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
    (u5.regs.set .rdx (nv (d / 2 + d + 2))) u5.mem
    (by rw [leaA, leaIdx_step u5 l5, rdx5, rcx5, lea2])
    (by rw [leaA, leaIdx_step u5 l5]) (by rw [leaA, leaIdx_step u5 l5]) (by rw [leaA, leaIdx_step u5 l5]; exact l5)
  rw [leaA, accessOf_lea] at p6
  have c6 := c5.set l6 .rdx _ (by simp [comRegs]) g6 m6
  -- 548: rax = log2 idx
  have r8_3 : t3.regs.get .r8 = nv idx := by
    rw [oth3 _ (by decide) (by decide) (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1, r8]
  have r8_6 : u6.regs.get .r8 = nv idx := by
    rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
      Regs.get_set_ne _ _ _ _ (by decide), r8_3]
  have nzidx : nv idx ≠ 0 := by
    intro hz; have := congrArg BitVec.toNat hz; rw [nv_toNat hi] at this; simp at this; omega
  have hlog : Nat.log2 idx < 64 := (Nat.log2_lt (n := idx) (by omega) (k := 64)).mpr hi
  have bs := bsr_step u6 l6 .rax .r8 4 (by rw [r8_6]; exact nzidx)
  rw [r8_6, bsr_index _ nzidx, nv_toNat hi] at bs
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e room 548 bsrA sp_m4 u6 rp6 l6 (c6.text h) c6.rsp rfl rfl
    (u6.regs.set .rax (nv (Nat.log2 idx))) u6.mem (by rw [bsrA, bs]) (by rw [bsrA, bs]) (by rw [bsrA, bs])
    (by rw [bsrA, bs]; exact l6)
  rw [bsrA, acc_bsr] at p7
  have c7 := c6.set l7 .rax _ (by simp [comRegs]) g7 m7
  -- 552: rax = log2 idx + (d / 2 + d + 2) + 1
  have rdx7 : u7.regs.get .rdx = nv (d / 2 + d + 2) := by
    rw [g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_same]
  have rax7 : u7.regs.get .rax = nv (Nat.log2 idx) := by rw [g7, Regs.get_set_same]
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e room 552 leaB sp_m5 u7 rp7 l7 (c7.text h) c7.rsp rfl rfl
    (u7.regs.set .rax (nv (Nat.log2 idx + (d / 2 + d + 2) + 1))) u7.mem
    (by rw [leaB, leaIdx_step u7 l7, rax7, rdx7, lea1])
    (by rw [leaB, leaIdx_step u7 l7]) (by rw [leaB, leaIdx_step u7 l7]) (by rw [leaB, leaIdx_step u7 l7]; exact l7)
  rw [leaB, accessOf_lea] at p8
  have c8 := c7.set l8 .rax _ (by simp [comRegs]) g8 m8
  -- 557: compare with 64
  have hbits : Nat.log2 idx + (d / 2 + d + 2) + 1 < 2 ^ 64 := by omega
  have rax8 : u8.regs.get .rax = nv (Nat.log2 idx + (d / 2 + d + 2) + 1) := by rw [g8, Regs.get_set_same]
  obtain ⟨tr9, t9, p9, g9, m9, l9, r9⟩ := flag_jump' e room v 557 (cmpI .rax 0x40) .a 0x2c 2 sp_m6 607 (by decide)
    (by decide +kernel) u8 rp8 l8 (c8.text h) c8.rsp rfl rfl _ _ (cmpRegImm_step u8 l8 .rax 0x40 4)
  rw [accCmpI] at p9
  rw [a_sub, rax8, nv_toNat hbits, show (0x40 : Val).toNat = 64 from rfl] at r9
  have c9 := c8.frame (t := t9) l9 (fun g _ => by rw [g9]) m9
  have memT : t9.mem = u.mem := by rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  have r8_9' : t9.regs.get .r8 = nv idx := by
    rw [g9, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
      Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
      Regs.get_set_ne _ _ _ _ (by decide), r8_3]
  by_cases hb : Nat.log2 idx + 1 + spineAdded leaf ≤ 64
  · -- the bits fit: splice
    have hnj : ¬ 64 < Nat.log2 idx + (d / 2 + d + 2) + 1 := by rw [hadd] at hb; omega
    simp only [hnj, decide_false, Bool.false_eq_true, if_false] at r9
    obtain ⟨hd61, -, hv⟩ := sp6_eq idx leaf rem d hw hidx1 hl hb
    have rcx9 : t9.regs.get .rcx = nv d := by
      rw [g9, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
        Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
        Regs.get_set_ne _ _ _ _ (by decide), rcx3]
    have rsi9 : t9.regs.get .rsi = nv rem := by
      rw [g9, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
        Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
        Regs.get_set_ne _ _ _ _ (by decide), rsi3]
    have r8_9 := r8_9'
    obtain ⟨tr10, t10, p10, c10, r10, r8_10, oth10, m10⟩ := seg_spineOk h c9 r9 idx d rem (by omega) (by omega) hr64 hi
      r8_9 rcx9 rsi9
    have hsr : spineRes idx false leaf = (spineIndex idx leaf, false) := by simp [spineRes, hb]
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10, t10, ?_, c10, r10, ?_, ?_, ?_⟩
    · have hP := ((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append
        p9).append p10
      have hl2 : 2 + 1 + loopLen leaf 0 + 1 + 1 + 1 + 1 + 1 + 2 + 13 = spineLen idx false leaf := by
        simp only [spineLen, hb, if_true, Bool.false_eq_true, if_false]; omega
      rw [hl2] at hP
      simpa [spineAcc, hb, rd, wr] using hP
    · rw [r8_10, hsr, hv]
    · intro g h1 h2 h3 h4 h5
      rw [oth10 g h1 h2 h5, g9, g8, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g7, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g6,
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), g5, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g4,
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), oth3 g h2 h3 h4, g2, Regs.get_set_ne _ _ _ _ (Ne.symm h2), g1]
    · rw [m10, Ssz.X86_64.ssz_hash_pair.load_through _ _ _ (by simp only [sp]; omega) (by simp only [sp]; omega)
        (by omega), memT, flag, hsr] <;> rfl
  · -- more than 64 bits: the flag is set
    have hj : 64 < Nat.log2 idx + (d / 2 + d + 2) + 1 := by rw [hadd] at hb; omega
    simp only [hj, decide_true, if_true] at r9
    have a16' : t9.regs.get .rsp + 0x10 = nv (sp e + 16) := by rw [c9.rsp]; exact a16
    obtain ⟨tr10, u10, p10, g10, m10, rp10, l10⟩ := one_step e room 607 stOv sp_v1 t9 r9 l9 (c9.text h) c9.rsp rfl rfl
      t9.regs (t9.mem.writeSize .q (nv (sp e + 16)) 1) (by rw [stOv, sti, stImm_step t9 l9])
      (by rw [stOv, sti, stImm_step t9 l9, a16']) (by rw [stOv, sti, stImm_step t9 l9])
      (by rw [stOv, sti, stImm_step t9 l9]; exact l9)
    rw [stOv, sti, acc_stImm, a16'] at p10
    have c10 : Com e m a k u10 := c9.store h l10 (fun g _ => by rw [g10]) 16 (by omega) _ m10
    obtain ⟨tr11, t11, p11, g11, m11, l11, r11⟩ := jmp' e room v 616 0xffffffffffffff7b 5 sp_v2 488 (by decide)
      (by decide +kernel) u10 rp10 l10 (c10.text h) c10.rsp
    have c11 := c10.frame (t := t11) l11 (fun g _ => by rw [g11]) m11
    have hsr : spineRes idx false leaf = (idx, true) := by simp [spineRes, hb]
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10 ++ tr11, t11, ?_, c11, r11, ?_, ?_, ?_⟩
    · have hP := (((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append
        p9).append p10).append p11
      have hl2 : 2 + 1 + loopLen leaf 0 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 = spineLen idx false leaf := by
        simp only [spineLen, hb, if_false, Bool.false_eq_true]; omega
      rw [hl2] at hP
      simpa [spineAcc, hb, rd, wr] using hP
    · rw [hsr, g11, g10, r8_9']
    · intro g h1 h2 h3 h4 h5
      rw [g11, g10, g9, g8, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g7, Regs.get_set_ne _ _ _ _ (Ne.symm h1), g6,
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), g5, Regs.get_set_ne _ _ _ _ (Ne.symm h3), g4,
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), oth3 g h2 h3 h4, g2, Regs.get_set_ne _ _ _ _ (Ne.symm h2), g1]
    · rw [m11, m10, load_store, hsr]; rfl

end

end Ssz.X86_64.ssz_get_generalized_index
