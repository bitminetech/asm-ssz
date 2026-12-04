import SszProofs.X86_64.ssz_active_fields_word.Kit

/-! The straight blocks of `ssz_active_fields_word`: the four zero stores, the start (record
pointer and count), and one turn of the loop at label 1 (13 instructions). -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)


section
variable {link : Link} {t : Cpu} {R : Regs} {M : Mem}

/-- The memory after the four zero stores. -/
def MZ (R : Regs) (M : Mem) : Mem :=
  (((M.writeSize .q (R.get .rdx + 0) 0).writeSize .q (R.get .rdx + 8) 0).writeSize .q (R.get .rdx + 0x10) 0).writeSize .q
    (R.get .rdx + 0x18) 0

/-- Offsets 0 to 23: `out` := 32 zero bytes. -/
theorem zero4 (tt : To link t 0 R M) :
    ∃ u, Seg link t u 4 [⟨true, R.get .rdx + 0, 8⟩, ⟨true, R.get .rdx + 8, 8⟩, ⟨true, R.get .rdx + 0x10, 8⟩,
      ⟨true, R.get .rdx + 0x18, 8⟩] ∧ To link u 31 R (MZ R M) := by
  obtain ⟨u1, k1, t1⟩ := tt.storeI 0 0 (by decide) 7 l0
  obtain ⟨u2, k2, t2⟩ := t1.storeI 8 0 (by decide) 8 l7
  obtain ⟨u3, k3, t3⟩ := t2.storeI 0x10 0 (by decide) 8 l15
  obtain ⟨u4, k4, t4⟩ := t3.storeI 0x18 0 (by decide) 8 l23
  exact ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), t4⟩

/-- The registers after the start: `r8` := `length`, `rax` := the first field record. -/
def RS (R : Regs) (M : Mem) : Regs :=
  ((R.set .r8 (M.readSize .q (R.get .rsi + 8))).set .rax
    ((M.readSize .q (R.get .rsi + 0x10)) <<< 5 + M.readSize .q (R.get .rdi + 8)))

/-- Offsets 31 to 43: the field count and the address of the first field record. -/
theorem start (tt : To link t 31 R M) :
    ∃ u, Seg link t u 4 [⟨false, R.get .rsi + 8, 8⟩, ⟨false, R.get .rsi + 0x10, 8⟩, ⟨false, R.get .rdi + 8, 8⟩] ∧
      To link u 47 (RS R M) M := by
  obtain ⟨u1, k1, t1⟩ := tt.load .r8 .rsi 8 4 l31 (by simp) (by decide)
  obtain ⟨u2, k2, t2⟩ := t1.load .rax .rsi 0x10 4 l35 (by simp) (by decide)
  have e3 := shlRI_step u2 t2.ok.live .rax 5 4 (by decide)
  obtain ⟨u3, k3, t3⟩ := t2.reg (shlI .rax 5) l39 rfl rfl [] (accessOf_shl _ _ _ _) .rax
    ((M.readSize .q (R.get .rsi + 0x10)) <<< 5) (by simp) (by decide)
    (by rw [shlI, e3, t2.regs]; simp [Regs.get_set_ne]) (by rw [shlI, e3]) (by rw [shlI, e3])
    (by rw [shlI, e3]; exact t2.ok.live)
  have e4 := addRMd_step u3 t3.ok.live .rax .rdi 8 4
  obtain ⟨u4, k4, t4⟩ := t3.reg (addM .rax .rdi 8) l43 rfl rfl [⟨false, R.get .rdi + 8, 8⟩]
    (by rw [addM, accessOf_addRMd, t3.regs]; simp [Regs.get_set_ne]) .rax
    ((M.readSize .q (R.get .rsi + 0x10)) <<< 5 + M.readSize .q (R.get .rdi + 8)) (by simp) (by decide)
    (by rw [addM, e4, t3.regs, t3.mem]; simp [Regs.get_set_ne]) (by rw [addM, e4]) (by rw [addM, e4])
    (by rw [addM, e4]; exact t3.ok.live)
  refine ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp [Regs.get_set_ne]), ?_⟩
  unfold RS
  rwa [Regs.set_set_same] at t4

/-- The flags word of the field record at RAX. -/
abbrev fl (R : Regs) (M : Mem) : Val := M.readSize .q (R.get .rax + 0x18)

/-- The memory after the byte `or` of layout position `p` into the word at `out`. -/
def orBit (M : Mem) (out p : Val) : Mem :=
  M.writeSize .b (out + (p >>> 3))
    ((M.readSize .b (out + (p >>> 3)) ||| (((1 : Val) <<< (p.toNat % 8)) &&& Size.b.mask)) &&& Size.b.mask)

/-- The three accesses of one turn: the flags word, then the byte read and written. -/
def accTurn (R : Regs) (M : Mem) : List DataAccess :=
  [⟨false, R.get .rax + 0x18, 8⟩, ⟨false, R.get .rdx + (fl R M >>> 8 >>> 3), 1⟩,
   ⟨true, R.get .rdx + (fl R M >>> 8 >>> 3), 1⟩]

/-- The value `and $7, %ecx` leaves for a flags word shifted by 8: the position modulo 8. -/
def andv (p : Val) : Val := p &&& Size.d.mask &&& (7 &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask

theorem and7_eq (x : Val) : andv x = x &&& 7 := by
  unfold andv
  have h : Size.d.mask = 0xffffffff#64 := rfl
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  have h7 : (7 : Val).getLsbD i = decide (i < 3) := by
    interval_cases i <;> decide
  have hf : (0xffffffff#64).getLsbD i = decide (i < 32) := by
    interval_cases i <;> decide
  rw [h7, hf]
  by_cases h3 : i < 3
  · have : i < 32 := by omega
    simp [h3, this]
  · simp [h3]

theorem and7_toNat (x : Val) : (x &&& 7).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

theorem andv_toNat (x : Val) : (andv x).toNat = x.toNat % 8 := by
  rw [and7_eq, and7_toNat]

theorem shl_bit (c : Nat) (hc : c < 8) :
    ((1 : Val) &&& Size.d.mask) <<< c &&& Size.d.mask &&& Size.d.mask = (1 : Val) <<< c := by
  interval_cases c <;> decide

theorem cnt_eq (x : Val) (hx : x.toNat < 8) :
    Flags.shiftCount .d (BitVec.setWidth 8 x &&& BitVec.setWidth 8 Size.b.mask) = x.toNat := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 8 ∧ x = BitVec.ofNat 64 n := ⟨x.toNat, hx, by simp⟩
  interval_cases n <;> decide

/-- The registers after offset 76 (the bit of the position is in R10, its byte index in R9). -/
def R9s (R : Regs) (M : Mem) : Regs :=
  (((((((R.set .rcx (fl R M)).set .rcx (fl R M >>> 8)).set .r9 (fl R M >>> 8)).set .r9 (fl R M >>> 8 >>> 3)).set .rcx
    (andv (fl R M >>> 8))).set .r10 1).set .r10 ((1 : Val) <<< ((fl R M >>> 8).toNat % 8)))

theorem R9s_other (R : Regs) (M : Mem) (g : GPR) (h1 : g ≠ .rcx) (h2 : g ≠ .r9) (h3 : g ≠ .r10) :
    (R9s R M).get g = R.get g := by
  simp only [R9s, Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2),
    Regs.get_set_ne _ _ _ _ (Ne.symm h3)]

theorem R9s_r9 (R : Regs) (M : Mem) : (R9s R M).get .r9 = fl R M >>> 8 >>> 3 := by
  simp [R9s, Regs.get_set_ne]

theorem R9s_r10 (R : Regs) (M : Mem) : (R9s R M).get .r10 = (1 : Val) <<< ((fl R M >>> 8).toNat % 8) := by
  simp [R9s, Regs.get_set_ne]

/-- One turn of the loop at label 1 (offsets 47 to 90): a record is left, its position's bit is set. -/
theorem turn (tt : To link t 47 R M) (nz : R.get .r8 ≠ 0) (hp : (fl R M >>> 8 >>> 3).toNat < 32) :
    ∃ u R', Seg link t u 13 (accTurn R M) ∧ To link u 47 R' (orBit M (R.get .rdx) (fl R M >>> 8)) ∧
      R'.get .rax = R.get .rax + 0x20 ∧ R'.get .r8 = R.get .r8 - 1 ∧
      (∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .rcx → g ≠ .r9 → g ≠ .r10 → R'.get g = R.get g) := by
  obtain ⟨u1, k1, t1, z1⟩ := tt.test .r8 l47
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x28 2 l50 (by simp [Cc.eval, z1]; exact nz)
  obtain ⟨u3, k3, t3⟩ := t2.load .rcx .rax 0x18 4 l52 (by simp) (by decide)
  have e4 := shrRI_step u3 t3.ok.live .rcx 8 4 (by decide)
  obtain ⟨u4, k4, t4⟩ := t3.reg (shrI .rcx 8) l56 rfl rfl [] (accessOf_shift _ _ _ _) .rcx
    (fl R M >>> 8) (by simp) (by decide)
    (by rw [shrI, e4, t3.regs]; simp [fl]) (by rw [shrI, e4]) (by rw [shrI, e4])
    (by rw [shrI, e4]; exact t3.ok.live)
  have e5 := movReg_step u4 t4.ok.live .r9 .rcx 3
  obtain ⟨u5, k5, t5⟩ := t4.reg (movR .r9 .rcx) l60 rfl rfl [] (accessOf_movReg _ _ _ _) .r9
    (fl R M >>> 8) (by simp) (by decide)
    (by rw [movR, e5, t4.regs]; simp [fl]) (by rw [movR, e5]) (by rw [movR, e5])
    (by rw [movR, e5]; exact t4.ok.live)
  have e6 := shrRI_step u5 t5.ok.live .r9 3 4 (by decide)
  obtain ⟨u6, k6, t6⟩ := t5.reg (shrI .r9 3) l63 rfl rfl [] (accessOf_shift _ _ _ _) .r9
    (fl R M >>> 8 >>> 3) (by simp) (by decide)
    (by rw [shrI, e6, t5.regs]; simp [fl]) (by rw [shrI, e6]) (by rw [shrI, e6])
    (by rw [shrI, e6]; exact t5.ok.live)
  have e7 := andDI_facts u6 t6.ok.live .rcx 7 3
  obtain ⟨u7, k7, t7⟩ := t6.reg (andD .rcx 7) l67 rfl rfl [] (accessOf_andD _ _ _ _) .rcx
    (andv (fl R M >>> 8)) (by simp) (by decide)
    (by rw [andD, e7.1, t6.regs]; simp [andv, Regs.get_set_ne]) (by rw [andD, e7.2.1]) (by rw [andD, e7.2.2.1])
    (by rw [andD]; exact e7.2.2.2)
  have m1 : (1 : Val) &&& Size.d.mask &&& Size.d.mask = 1 := by decide
  have e8 := movImmDr_facts u7 t7.ok.live .r10 1 6
  obtain ⟨u8, k8, t8⟩ := t7.reg (movImmD .r10 1) l70 rfl rfl [] (accessOf_movImmDr _ _ _ _) .r10 (1 : Val)
    (by simp) (by decide)
    (by rw [movImmD, e8.1, t7.regs, m1]) (by rw [movImmD, e8.2.1]) (by rw [movImmD, e8.2.2.1])
    (by rw [movImmD]; exact e8.2.2.2)
  have e9 := shlClD_facts u8 t8.ok.live .r10 3
  have r8c : u8.regs.get .rcx = andv (fl R M >>> 8) := by rw [t8.regs]; simp [Regs.get_set_ne]
  have r8a : u8.regs.get .r10 = 1 := by rw [t8.regs]; simp
  have c7 : (andv (fl R M >>> 8)).toNat < 8 := by rw [andv_toNat]; exact Nat.mod_lt _ (by decide)
  have sc : Flags.shiftCount .d (BitVec.setWidth 8 (u8.regs.get .rcx) &&& BitVec.setWidth 8 Size.b.mask) =
      (fl R M >>> 8).toNat % 8 := by
    rw [r8c, cnt_eq _ c7, andv_toNat]
  obtain ⟨u9, k9, t9⟩ := t8.reg (shlClD .r10) l76 rfl rfl [] (accessOf_shlCl _ _ _) .r10
    ((1 : Val) <<< ((fl R M >>> 8).toNat % 8)) (by simp) (by decide)
    (by
      rw [shlClD, e9.1, sc, r8a, shl_bit _ (Nat.mod_lt _ (by decide)), t8.regs])
    (by rw [shlClD, e9.2.1]) (by rw [shlClD, e9.2.2.1]) (by rw [shlClD]; exact e9.2.2.2)
  have t9' : To link u9 79 (R9s R M) M := t9
  obtain ⟨u10, k10, t10⟩ := t9'.orByte l79 (by rw [R9s_r9]; exact hp)
  have e11 := addRI_step u10 t10.ok.live .rax 0x20 4
  obtain ⟨u11, k11, t11⟩ := t10.reg (addI .rax 0x20) l83 rfl rfl [] (accessOf_binRegImm _ _ _ _ _ _) .rax
    ((R9s R M).get .rax + 0x20) (by simp) (by decide)
    (by rw [addI, e11, t10.regs]; first | done | rfl | simp [Regs.get_set_ne]) (by rw [addI, e11]) (by rw [addI, e11])
    (by rw [addI, e11]; exact t10.ok.live)
  have e12 := dec_step u11 t11.ok.live .r8 3
  obtain ⟨u12, k12, t12⟩ := t11.reg (decR .r8) l87 rfl rfl [] (accessOf_dec _ _ _) .r8
    (((R9s R M).set .rax ((R9s R M).get .rax + 0x20)).get .r8 - 1#64)
    (by simp) (by decide)
    (by rw [decR, e12, t11.regs]; first | done | rfl | simp [Regs.get_set_ne]) (by rw [decR, e12]) (by rw [decR, e12])
    (by rw [decR, e12]; exact t11.ok.live)
  obtain ⟨u13, k13, t13⟩ := t12.jmp 0xffffffffffffffd3 2 l90 47 (by decide) (by decide)
  have hmem : M.writeSize .b ((R9s R M).get .rdx + (R9s R M).get .r9)
      ((M.readSize .b ((R9s R M).get .rdx + (R9s R M).get .r9) |||
        (((R9s R M).get .r10) &&& Size.b.mask)) &&& Size.b.mask) =
      orBit M (R.get .rdx) (fl R M >>> 8) := by
    rw [R9s_other R M .rdx (by decide) (by decide) (by decide), R9s_r9, R9s_r10]
    rfl
  rw [hmem] at t13
  refine ⟨u13, _, ((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans
    k10).trans k11).trans k12).trans k13).congr rfl ?_, t13, ?_, ?_, ?_⟩
  · simp [accTurn, fl, R9s_other R M .rdx (by decide) (by decide) (by decide), R9s_r9, Regs.get_set_ne]
  · simp [Regs.get_set_ne, R9s_other R M .rax (by decide) (by decide) (by decide)]
  · simp [Regs.get_set_ne, R9s_other R M .r8 (by decide) (by decide) (by decide)]
  · intro g h1 h2 h3 h4 h5
    simp [Regs.get_set_ne, h1, h2, Ne.symm h1, Ne.symm h2, R9s_other R M g h3 h4 h5]

end

end Ssz.X86_64.ssz_active_fields_word
