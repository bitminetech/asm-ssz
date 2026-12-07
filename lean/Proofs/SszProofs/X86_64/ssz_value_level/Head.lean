import SszProofs.X86_64.ssz_value_level.Blocks

/-! The prologue and labels 1 and 10 of `ssz_value_level`. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

section
variable {link : Link} {t : Cpu} {R : Regs} {M : Mem}

/-- The registers after the five loads and `xor %edx, %edx`. -/
def RP (R : Regs) (M : Mem) : Regs :=
  (((((R.set .r8 (M.readSize .q (R.get .rdx + 0))).set .r9 (M.readSize .q (R.get .rdx + 8))).set .r10
    (M.readSize .q (R.get .rdx + 0x10))).set .r11 (M.readSize .q (R.get .rsi + 0))).set .rax
    (M.readSize .q (R.get .rsi + 0x38))).set .rdx 0

def AP (R : Regs) : List DataAccess :=
  [⟨false, R.get .rdx + 0, 8⟩, ⟨false, R.get .rdx + 8, 8⟩, ⟨false, R.get .rdx + 0x10, 8⟩, ⟨false, R.get .rsi + 0, 8⟩,
   ⟨false, R.get .rsi + 0x38, 8⟩]

/-- The chunk count the prologue loads. -/
abbrev chunksV (R : Regs) (M : Mem) : Val := M.readSize .q (R.get .rsi + 0x38)

theorem pro_head (tt : To link t 0 R M) :
    ∃ u, Seg link t u 7 (AP R) ∧ To link u 24 ((RP R M).set .rax (chunksV R M - 1)) M ∧
      ∃ f, u.flags = Flags.sub .q (chunksV R M) 1 f := by
  obtain ⟨u1, k1, t1⟩ := tt.load .r8 .rdx 0 3 l0 (by simp) (by decide)
  obtain ⟨u2, k2, t2⟩ := t1.load .r9 .rdx 8 4 l3 (by simp) (by decide)
  obtain ⟨u3, k3, t3⟩ := t2.load .r10 .rdx 0x10 4 l7 (by simp) (by decide)
  obtain ⟨u4, k4, t4⟩ := t3.load .r11 .rsi 0 3 l11 (by simp) (by decide)
  obtain ⟨u5, k5, t5⟩ := t4.load .rax .rsi 0x38 4 l14 (by simp) (by decide)
  have e6 := zeroD_step u5 t5.ok.live .rdx 2
  obtain ⟨u6, k6, t6⟩ := t5.reg (zeroD .rdx) l18 rfl rfl [] (accessOf_binRegReg _ _ _ _ _ _) .rdx 0 (by simp) (by decide)
    (by rw [zeroD, e6]) (by rw [zeroD, e6]) (by rw [zeroD, e6]) (by rw [zeroD, e6]; exact t5.ok.live)
  have e7 := subRI_step u6 t6.ok.live .rax 1 4
  obtain ⟨u7, k7, t7, f7⟩ := t6.regF (subI .rax 1) l20 rfl rfl [] (accessOf_binRegImm _ _ _ _ _ _) .rax
    (chunksV R M - 1) (by simp) (by decide) (by rw [subI, e7, t6.regs]; simp [Regs.get_set_ne, chunksV])
    (by rw [subI, e7]) (by rw [subI, e7]) (by rw [subI, e7]; exact t6.ok.live) _ (by rw [subI, e7])
  refine ⟨u7, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).congr rfl ?_, ?_,
    ⟨u6.flags, by rw [f7, t6.regs]; simp [Regs.get_set_ne, chunksV]⟩⟩
  · simp [AP, Regs.get_set_ne]
  · convert t7 using 2 <;>
      simp (config := {decide := true}) [RP, chunksV, zeroD, subI, Regs.get_set_ne]

/-- The prologue for 0 or 1 chunks: depth 0. -/
theorem pro_zero (tt : To link t 0 R M) (h : (chunksV R M).toNat ≤ 1) :
    ∃ u, Seg link t u 8 (AP R) ∧ To link u 33 ((RP R M).set .rax (chunksV R M - 1)) M := by
  obtain ⟨u1, k1, t1, f, f1⟩ := pro_head tt
  obtain ⟨u2, k2, t2⟩ := t1.taken .be 7 2 l24 33 (by decide) (by decide)
    (by rw [f1, be_sub]; exact decide_eq_true h)
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- The depth for more than one chunk: `bsr(chunks − 1) + 1`. -/
def depthV (R : Regs) (M : Mem) : Val := BitVec.ofNat 64 (Nat.log2 (chunksV R M - 1).toNat) + 1

/-- The prologue for 2 or more chunks. -/
theorem pro_bsr (tt : To link t 0 R M) (h : 1 < (chunksV R M).toNat) :
    ∃ u, Seg link t u 10 (AP R) ∧ To link u 33 (((RP R M).set .rax (chunksV R M - 1)).set .rdx (depthV R M)) M := by
  obtain ⟨u1, k1, t1, f, f1⟩ := pro_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .be 7 2 l24 (by rw [f1, be_sub]; exact decide_eq_false (by have : (1 : Val).toNat = 1 := rfl; omega))
  have nz : u2.regs.get .rax ≠ 0 := by
    rw [t2.regs, Regs.get_set_same]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub] at this
    simp at this
    omega
  have e3 := bsr_step u2 t2.ok.live .rdx .rax 4 nz
  obtain ⟨u3, k3, t3⟩ := t2.reg (bsrI .rdx .rax) l26 rfl rfl [] (accessOf_bsr _ _ _ _) .rdx
    (BitVec.ofNat 64 (Nat.log2 (chunksV R M - 1).toNat)) (by simp) (by decide)
    (by rw [bsrI, e3, bsr_index _ nz, t2.regs, Regs.get_set_same]) (by rw [bsrI, e3]) (by rw [bsrI, e3])
    (by rw [bsrI, e3]; exact t2.ok.live)
  have e4 := inc_step u3 t3.ok.live .rdx 3
  obtain ⟨u4, k4, t4⟩ := t3.reg (incI .rdx) l30 rfl rfl [] (accessOf_inc _ _ _) .rdx (depthV R M) (by simp)
    (by decide) (by rw [incI, e4, t3.regs, Regs.get_set_same]; rfl) (by rw [incI, e4]) (by rw [incI, e4])
    (by rw [incI, e4]; exact t3.ok.live)
  refine ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), ?_⟩
  rwa [Regs.set_set_same] at t4

/-- The memory after label 1's six stores: `depth` := RDX, `mixin`, `length`, `c`, `walk_i`, `walk_v` := 0. -/
def WP (R : Regs) (M : Mem) : Mem :=
  (((((M.writeSize .q (R.get .rcx + 0x28) (R.get .rdx)).writeSize .q (R.get .rcx + 0x30) 0).writeSize .q
    (R.get .rcx + 0x38) 0).writeSize .q (R.get .rcx + 0x20) 0).writeSize .q (R.get .rcx + 0x40) 0).writeSize .q
    (R.get .rcx + 0x48) 0

def A1 (R : Regs) : List DataAccess :=
  [⟨true, R.get .rcx + 0x28, 8⟩, ⟨true, R.get .rcx + 0x30, 8⟩, ⟨true, R.get .rcx + 0x38, 8⟩,
   ⟨true, R.get .rcx + 0x20, 8⟩, ⟨true, R.get .rcx + 0x40, 8⟩, ⟨true, R.get .rcx + 0x48, 8⟩]

theorem at1_head (tt : To link t 33 R M) :
    ∃ u, Seg link t u 7 (A1 R) ∧ To link u 80 R (WP R M) ∧ u.flags.zf = decide (R.get .r10 = 0) := by
  obtain ⟨u1, k1, t1⟩ := tt.store .rdx 0x28 (by decide) 4 l33
  obtain ⟨u2, k2, t2⟩ := t1.storeI 0x30 0 (by decide) 8 l37
  obtain ⟨u3, k3, t3⟩ := t2.storeI 0x38 0 (by decide) 8 l45
  obtain ⟨u4, k4, t4⟩ := t3.storeI 0x20 0 (by decide) 8 l53
  obtain ⟨u5, k5, t5⟩ := t4.storeI 0x40 0 (by decide) 8 l61
  obtain ⟨u6, k6, t6⟩ := t5.storeI 0x48 0 (by decide) 8 l69
  obtain ⟨u7, k7, t7, z7⟩ := t6.test .r10 l77
  exact ⟨u7, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).congr rfl (by simp [A1]), t7, z7⟩

/-- Label 1, `SSZ_FORM_PLACE`: on to label 10. -/
theorem at1_place (tt : To link t 33 R M) (h : R.get .r10 = 0) :
    ∃ u, Seg link t u 8 (A1 R) ∧ To link u 101 R (WP R M) := by
  obtain ⟨u1, k1, t1, z1⟩ := at1_head tt
  obtain ⟨u2, k2, t2⟩ := t1.taken .e 0x13 2 l80 101 (by decide) (by decide) (by simp [Cc.eval, z1, h])
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- Label 1, not `SSZ_FORM_PLACE`, a container: on to label 40. -/
theorem at1_cont (tt : To link t 33 R M) (h : R.get .r10 ≠ 0) (hk : R.get .r11 = 9) :
    ∃ u, Seg link t u 10 (A1 R) ∧ To link u 337 R (WP R M) := by
  obtain ⟨u1, k1, t1, z1⟩ := at1_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x13 2 l80 (by show u1.flags.zf = false; rw [z1]; exact decide_eq_false h)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 9 l82
  obtain ⟨u4, k4, t4⟩ := t3.taken .e 0xf5 6 l86 337 (by decide) (by decide) (by rw [f3, e_sub, hk]; rfl)
  exact ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), t4⟩

/-- Label 1, not `SSZ_FORM_PLACE`, another kind: R9 := R8, R8 := R8 + 8, on to label 20. -/
theorem at1_part (tt : To link t 33 R M) (h : R.get .r10 ≠ 0) (hk : R.get .r11 ≠ 9) :
    ∃ u, Seg link t u 13 (A1 R) ∧ To link u 147 ((R.set .r9 (R.get .r8)).set .r8 (R.get .r8 + 8)) (WP R M) := by
  obtain ⟨u1, k1, t1, z1⟩ := at1_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x13 2 l80 (by show u1.flags.zf = false; rw [z1]; exact decide_eq_false h)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 9 l82
  obtain ⟨u4, k4, t4⟩ := t3.fall .e 0xf5 6 l86 (by rw [f3, e_sub, decide_eq_false hk])
  have e5 := movReg_step u4 t4.ok.live .r9 .r8 3
  obtain ⟨u5, k5, t5⟩ := t4.reg (movR .r9 .r8) l92 rfl rfl [] (accessOf_movReg _ _ _ _) .r9 (R.get .r8)
    (by simp) (by decide) (by rw [movR, e5, t4.regs]) (by rw [movR, e5]) (by rw [movR, e5])
    (by rw [movR, e5]; exact t4.ok.live)
  have e6 := addRI_step u5 t5.ok.live .r8 8 4
  obtain ⟨u6, k6, t6⟩ := t5.reg (addI .r8 8) l95 rfl rfl [] (accessOf_binRegImm _ _ _ _ _ _) .r8 (R.get .r8 + 8)
    (by simp) (by decide) (by rw [addI, e6, t5.regs]; simp [Regs.get_set_ne]) (by rw [addI, e6]) (by rw [addI, e6])
    (by rw [addI, e6]; exact t5.ok.live)
  obtain ⟨u7, k7, t7⟩ := t6.jmp 0x2e 2 l99 147 (by decide) (by decide)
  exact ⟨u7, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).congr rfl (by simp), t7⟩

/-- Label 10: load `ssz_size`, test it. -/
theorem at10_head (tt : To link t 101 R M) :
    ∃ u, Seg link t u 2 [⟨false, R.get .rsi + 0x18, 8⟩] ∧
      To link u 108 (R.set .rax (M.readSize .q (R.get .rsi + 0x18))) M ∧
      u.flags.zf = decide (M.readSize .q (R.get .rsi + 0x18) = 0) := by
  obtain ⟨u1, k1, t1⟩ := tt.load .rax .rsi 0x18 4 l101 (by simp) (by decide)
  obtain ⟨u2, k2, t2, z2⟩ := t1.test .rax l105
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2, by rw [z2, Regs.get_set_same]⟩

/-- Label 10, `ssz_size` 0: a `PartRef` at R8, offsets from R9; on to label 20. -/
theorem at10_part (tt : To link t 101 R M) (h : M.readSize .q (R.get .rsi + 0x18) = 0) :
    ∃ u, Seg link t u 3 [⟨false, R.get .rsi + 0x18, 8⟩] ∧ To link u 147 (R.set .rax 0) M := by
  obtain ⟨u1, k1, t1, z1⟩ := at10_head tt
  rw [h] at t1 z1
  obtain ⟨u2, k2, t2⟩ := t1.taken .e 0x25 2 l108 147 (by decide) (by decide) (by simp [Cc.eval, z1])
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- Label 10, fixed size, a container: on to label 40. -/
theorem at10_cont (tt : To link t 101 R M) (h : M.readSize .q (R.get .rsi + 0x18) ≠ 0) (hk : R.get .r11 = 9) :
    ∃ u, Seg link t u 5 [⟨false, R.get .rsi + 0x18, 8⟩] ∧
      To link u 337 (R.set .rax (M.readSize .q (R.get .rsi + 0x18))) M := by
  obtain ⟨u1, k1, t1, z1⟩ := at10_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x25 2 l108 (by show u1.flags.zf = false; rw [z1]; exact decide_eq_false h)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 9 l110
  obtain ⟨u4, k4, t4⟩ := t3.taken .e 0xd9 6 l114 337 (by decide) (by decide)
    (by rw [f3, e_sub, Regs.get_set_ne _ _ _ _ (by decide), hk]; rfl)
  exact ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), t4⟩

/-- Label 10, fixed size, neither container nor vector: `ssz_size` packed bytes at R8; on to label 50. -/
theorem at10_flat (tt : To link t 101 R M) (h : M.readSize .q (R.get .rsi + 0x18) ≠ 0) (h9 : R.get .r11 ≠ 9)
    (h7 : R.get .r11 ≠ 7) :
    ∃ u, Seg link t u 7 [⟨false, R.get .rsi + 0x18, 8⟩] ∧
      To link u 428 (R.set .rax (M.readSize .q (R.get .rsi + 0x18))) M := by
  obtain ⟨u1, k1, t1, z1⟩ := at10_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x25 2 l108 (by show u1.flags.zf = false; rw [z1]; exact decide_eq_false h)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 9 l110
  obtain ⟨u4, k4, t4⟩ := t3.fall .e 0xd9 6 l114
    (by rw [f3, e_sub, Regs.get_set_ne _ _ _ _ (by decide), decide_eq_false h9])
  obtain ⟨u5, k5, t5, f5⟩ := t4.cmpImm .r11 7 l120
  obtain ⟨u6, k6, t6⟩ := t5.taken .ne 0x12a 6 l124 428 (by decide) (by decide)
    (by rw [f5, ne_sub, Regs.get_set_ne _ _ _ _ (by decide), decide_eq_false h7]; rfl)
  exact ⟨u6, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).congr rfl (by simp), t6⟩

/-- Label 10, a vector of fixed size: RDX := element node, R10 := `length`; on to label 30. -/
theorem at10_vec (tt : To link t 101 R M) (h : M.readSize .q (R.get .rsi + 0x18) ≠ 0) (hk : R.get .r11 = 7) :
    ∃ u, Seg link t u 12 [⟨false, R.get .rsi + 0x18, 8⟩, ⟨false, R.get .rsi + 0x10, 8⟩, ⟨false, R.get .rdi + 0, 8⟩,
        ⟨false, R.get .rsi + 8, 8⟩] ∧
      To link u 256 (((R.set .rax (M.readSize .q (R.get .rsi + 0x18))).set .rdx (elemAddr R M)).set .r10
        (M.readSize .q (R.get .rsi + 8))) M := by
  obtain ⟨u1, k1, t1, z1⟩ := at10_head tt
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0x25 2 l108 (by show u1.flags.zf = false; rw [z1]; exact decide_eq_false h)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 9 l110
  obtain ⟨u4, k4, t4⟩ := t3.fall .e 0xd9 6 l114
    (by rw [f3, e_sub, Regs.get_set_ne _ _ _ _ (by decide), hk]; rfl)
  obtain ⟨u5, k5, t5, f5⟩ := t4.cmpImm .r11 7 l120
  obtain ⟨u6, k6, t6⟩ := t5.fall .ne 0x12a 6 l124 (by rw [f5, ne_sub, Regs.get_set_ne _ _ _ _ (by decide), hk]; rfl)
  obtain ⟨u7, k7, t7⟩ := t6.load .rdx .rsi 0x10 4 l130 (by simp) (by decide)
  obtain ⟨l8, m8, p8, ms8⟩ := imul3_facts u7 t7.ok.live .rdx .rdx 0x48 4
  obtain ⟨u8, k8, t8⟩ := t7.reg (imul3 .rdx .rdx 0x48) l134 rfl rfl [] (accessOf_imulr _ _ _ _ _) .rdx
    (M.readSize .q (R.get .rsi + 0x10) * 0x48) (by simp) (by decide)
    (by rw [imul3, l8, t7.regs]; simp [Regs.get_set_ne]) m8 p8 ms8
  have e9 := addRM_step u8 t8.ok.live .rdx .rdi 3
  obtain ⟨u9, k9, t9⟩ := t8.reg (addM .rdx .rdi) l138 rfl rfl [⟨false, R.get .rdi + 0, 8⟩]
    (by rw [addM, accessOf_addRM, t8.regs]; simp [Regs.get_set_ne]) .rdx (elemAddr R M) (by simp) (by decide)
    (by rw [addM, e9, t8.regs, t8.mem]; simp [elemAddr, Regs.get_set_ne]) (by rw [addM, e9]) (by rw [addM, e9])
    (by rw [addM, e9]; exact t8.ok.live)
  obtain ⟨u10, k10, t10⟩ := t9.load .r10 .rsi 8 4 l141 (by simp) (by decide)
  obtain ⟨u11, k11, t11⟩ := t10.jmp 0x6d 2 l145 256 (by decide) (by decide)
  refine ⟨u11, ((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans
    k10).trans k11).congr rfl (by simp [Regs.get_set_ne]), ?_⟩
  convert t11 using 2 <;> simp (config := {decide := true}) [Regs.get_set_ne]

end

end Ssz.X86_64.ssz_value_level
