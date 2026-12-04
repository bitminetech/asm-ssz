import SszProofs.X86_64.ssz_value_level.Mid

/-! Labels 20 to 23 of `ssz_value_level`: the `PartRef` and the kinds with a part. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

section
variable {link : Link} {t : Cpu} {R : Regs} {M : Mem}

/-- The element node address `ctx.nodes + 72 × element` from RSI's node and RDI's `Ctx`. -/
def elemAddr (R : Regs) (M : Mem) : Val :=
  M.readSize .q (R.get .rsi + 0x10) * 0x48 + M.readSize .q (R.get .rdi + 0)

/-- Label 23 (offset 245): RDX := the element node address. -/
theorem at23 (tt : To link t 245 R M) :
    ∃ u, Seg link t u 3 [⟨false, R.get .rsi + 0x10, 8⟩, ⟨false, R.get .rdi + 0, 8⟩] ∧
      To link u 256 (R.set .rdx (elemAddr R M)) M := by
  obtain ⟨u1, k1, t1⟩ := tt.load .rdx .rsi 0x10 4 l245 (by simp) (by decide)
  obtain ⟨l2, m2, p2, ms2⟩ := imul3_facts u1 t1.ok.live .rdx .rdx 0x48 4
  obtain ⟨u2, k2, t2⟩ := t1.reg (imul3 .rdx .rdx 0x48) l249 rfl rfl [] (accessOf_imulr _ _ _ _ _) .rdx
    (M.readSize .q (R.get .rsi + 0x10) * 0x48) (by simp) (by decide) (by rw [imul3, l2, t1.regs]; try simp) m2 p2 ms2
  have e3 := addRM_step u2 t2.ok.live .rdx .rdi 3
  obtain ⟨u3, k3, t3⟩ := t2.reg (addM .rdx .rdi) l253 rfl rfl [⟨false, R.get .rdi + 0, 8⟩]
    (by rw [addM, accessOf_addRM, t2.regs]; simp [Regs.get_set_ne]) .rdx (elemAddr R M) (by simp) (by decide)
    (by rw [addM, e3, t2.regs, t2.mem]; simp [elemAddr, Regs.get_set_ne]) (by rw [addM, e3]) (by rw [addM, e3])
    (by rw [addM, e3]; exact t2.ok.live)
  refine ⟨u3, ((k1.trans k2).trans k3).congr rfl (by simp), ?_⟩
  rwa [Regs.set_set_same, Regs.set_set_same] at t3

/-- Label 22 (offset 227), a `List`: `length` := R10, `mixin` := 1, on to label 23. -/
theorem at22_list (tt : To link t 227 R M) (hk : R.get .r11 = 8) :
    ∃ u, Seg link t u 4 [⟨true, R.get .rcx + 0x38, 8⟩, ⟨true, R.get .rcx + 0x30, 8⟩] ∧
      To link u 245 R ((M.writeSize .q (R.get .rcx + 0x38) (R.get .r10)).writeSize .q (R.get .rcx + 0x30) 1) := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 8 l227
  obtain ⟨u2, k2, t2⟩ := t1.fall .ne 0xc 2 l231 (by rw [f1, ne_sub, hk]; rfl)
  obtain ⟨u3, k3, t3⟩ := t2.store .r10 0x38 (by decide) 4 l233
  obtain ⟨u4, k4, t4⟩ := t3.storeI 0x30 1 (by decide) 8 l237
  exact ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), t4⟩

/-- Label 22, another kind: on to label 23. -/
theorem at22_other (tt : To link t 227 R M) (hk : R.get .r11 ≠ 8) :
    ∃ u, Seg link t u 2 [] ∧ To link u 245 R M := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 8 l227
  obtain ⟨u2, k2, t2⟩ := t1.taken .ne 0xc 2 l231 245 (by decide) (by decide) (by rw [f1, ne_sub, decide_eq_false hk]; rfl)
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- Label 21 (offset 196), a `BitList`: `length` := R10, `mixin` := 1, RAX := (R10 + 7) >> 3, on to label 50. -/
theorem at21_bits (tt : To link t 196 R M) (hk : R.get .r11 = 6) :
    ∃ u, Seg link t u 7 [⟨true, R.get .rcx + 0x38, 8⟩, ⟨true, R.get .rcx + 0x30, 8⟩] ∧
      To link u 428 (R.set .rax ((R.get .r10 + 7) >>> 3))
        ((M.writeSize .q (R.get .rcx + 0x38) (R.get .r10)).writeSize .q (R.get .rcx + 0x30) 1) := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 6 l196
  obtain ⟨u2, k2, t2⟩ := t1.fall .ne 0x19 2 l200 (by rw [f1, ne_sub, hk]; rfl)
  obtain ⟨u3, k3, t3⟩ := t2.store .r10 0x38 (by decide) 4 l202
  obtain ⟨u4, k4, t4⟩ := t3.storeI 0x30 1 (by decide) 8 l206
  have e5 := lea_step u4 t4.ok.live .rax .r10 7 4
  obtain ⟨u5, k5, t5⟩ := t4.reg (leaI .rax .r10 7) l214 rfl rfl [] (accessOf_lea _ _ _ _) .rax (R.get .r10 + 7)
    (by simp) (by decide) (by rw [leaI, e5, t4.regs]) (by rw [leaI, e5]) (by rw [leaI, e5]) (by rw [leaI, e5]; exact t4.ok.live)
  have e6 := shrRI_step u5 t5.ok.live .rax 3 4 (by decide)
  obtain ⟨u6, k6, t6⟩ := t5.reg (shrI .rax 3) l218 rfl rfl [] (accessOf_shift _ _ _ _) .rax ((R.get .r10 + 7) >>> 3)
    (by simp) (by decide) (by rw [shrI, e6, t5.regs]; simp) (by rw [shrI, e6]) (by rw [shrI, e6]) (by rw [shrI, e6]; exact t5.ok.live)
  obtain ⟨u7, k7, t7⟩ := t6.jmp 0xc9 5 l222 428 (by decide) (by decide)
  refine ⟨u7, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).congr rfl (by simp), ?_⟩
  rwa [Regs.set_set_same] at t7

/-- Label 21, another kind: on to label 22. -/
theorem at21_other (tt : To link t 196 R M) (hk : R.get .r11 ≠ 6) :
    ∃ u, Seg link t u 2 [] ∧ To link u 227 R M := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 6 l196
  obtain ⟨u2, k2, t2⟩ := t1.taken .ne 0x19 2 l200 227 (by decide) (by decide) (by rw [f1, ne_sub, decide_eq_false hk]; rfl)
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- The registers after the `PartRef` loads of label 20. -/
def R20 (R : Regs) (M : Mem) : Regs :=
  (((R.set .rax (M.readSize .q (R.get .r8 + 0))).set .rax (M.readSize .q (R.get .r8 + 0) + R.get .r9)).set .r10
    (M.readSize .q (R.get .r8 + 8))).set .r8 (M.readSize .q (R.get .r8 + 0) + R.get .r9)

/-- Label 20 (offset 147): the part at R9 + `offset`, `count` entries, from the `PartRef` at R8. -/
theorem at20 (tt : To link t 147 R M) :
    ∃ u, Seg link t u 4 [⟨false, R.get .r8 + 0, 8⟩, ⟨false, R.get .r8 + 8, 8⟩] ∧ To link u 160 (R20 R M) M := by
  obtain ⟨u1, k1, t1⟩ := tt.load .rax .r8 0 3 l147 (by simp) (by decide)
  have e2 := addRR_step u1 t1.ok.live .rax .r9 3
  obtain ⟨u2, k2, t2⟩ := t1.reg (addR .rax .r9) l150 rfl rfl [] (accessOf_binRegReg _ _ _ _ _ _) .rax
    (M.readSize .q (R.get .r8 + 0) + R.get .r9) (by simp) (by decide) (by rw [addR, e2, t1.regs]; simp)
    (by rw [addR, e2]) (by rw [addR, e2]) (by rw [addR, e2]; exact t1.ok.live)
  obtain ⟨u3, k3, t3⟩ := t2.load .r10 .r8 8 4 l153 (by simp) (by decide)
  have e4 := movReg_step u3 t3.ok.live .r8 .rax 3
  obtain ⟨u4, k4, t4⟩ := t3.reg (movR .r8 .rax) l157 rfl rfl [] (accessOf_movReg _ _ _ _) .r8
    (M.readSize .q (R.get .r8 + 0) + R.get .r9) (by simp) (by decide) (by rw [movR, e4, t3.regs]; simp)
    (by rw [movR, e4]) (by rw [movR, e4]) (by rw [movR, e4]; exact t3.ok.live)
  refine ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl ?_, ?_⟩
  · simp [Regs.get_set_ne]
  · have : ((((R.set .rax (M.readSize .q (R.get .r8 + 0))).set .rax (M.readSize .q (R.get .r8 + 0) + R.get .r9)).set
        .r10 (M.readSize .q (((R.set .rax (M.readSize .q (R.get .r8 + 0))).set .rax
          (M.readSize .q (R.get .r8 + 0) + R.get .r9)).get .r8 + 8))).set .r8
        (M.readSize .q (R.get .r8 + 0) + R.get .r9)) = R20 R M := by
      simp [R20, Regs.get_set_ne]
    rw [← this]; exact t4

/-- Offset 160, a container: on to label 40. -/
theorem at160_cont (tt : To link t 160 R M) (hk : R.get .r11 = 9) :
    ∃ u, Seg link t u 2 [] ∧ To link u 337 R M := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 9 l160
  obtain ⟨u2, k2, t2⟩ := t1.taken .e 0xa7 6 l164 337 (by decide) (by decide) (by rw [f1, e_sub, hk]; rfl)
  exact ⟨u2, (k1.trans k2).congr rfl (by simp), t2⟩

/-- Offset 160, a `ByteList`: `length` := R10, `mixin` := 1, RAX := R10, on to label 50. -/
theorem at160_bytes (tt : To link t 160 R M) (hk : R.get .r11 = 4) :
    ∃ u, Seg link t u 8 [⟨true, R.get .rcx + 0x38, 8⟩, ⟨true, R.get .rcx + 0x30, 8⟩] ∧
      To link u 428 (R.set .rax (R.get .r10))
        ((M.writeSize .q (R.get .rcx + 0x38) (R.get .r10)).writeSize .q (R.get .rcx + 0x30) 1) := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 9 l160
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0xa7 6 l164 (by rw [f1, e_sub, hk]; rfl)
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 4 l170
  obtain ⟨u4, k4, t4⟩ := t3.fall .ne 0x14 2 l174 (by rw [f3, ne_sub, hk]; rfl)
  obtain ⟨u5, k5, t5⟩ := t4.store .r10 0x38 (by decide) 4 l176
  obtain ⟨u6, k6, t6⟩ := t5.storeI 0x30 1 (by decide) 8 l180
  have e7 := movReg_step u6 t6.ok.live .rax .r10 3
  obtain ⟨u7, k7, t7⟩ := t6.reg (movR .rax .r10) l188 rfl rfl [] (accessOf_movReg _ _ _ _) .rax (R.get .r10)
    (by simp) (by decide) (by rw [movR, e7, t6.regs]) (by rw [movR, e7]) (by rw [movR, e7]) (by rw [movR, e7]; exact t6.ok.live)
  obtain ⟨u8, k8, t8⟩ := t7.jmp 0xe8 5 l191 428 (by decide) (by decide)
  exact ⟨u8, (((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).congr rfl (by simp), t8⟩

/-- Offset 160, a `List` or a `Vector`: on to label 21. -/
theorem at160_other (tt : To link t 160 R M) (h9 : R.get .r11 ≠ 9) (h4 : R.get .r11 ≠ 4) :
    ∃ u, Seg link t u 4 [] ∧ To link u 196 R M := by
  obtain ⟨u1, k1, t1, f1⟩ := tt.cmpImm .r11 9 l160
  obtain ⟨u2, k2, t2⟩ := t1.fall .e 0xa7 6 l164 (by rw [f1, e_sub, decide_eq_false h9])
  obtain ⟨u3, k3, t3, f3⟩ := t2.cmpImm .r11 4 l170
  obtain ⟨u4, k4, t4⟩ := t3.taken .ne 0x14 2 l174 196 (by decide) (by decide) (by rw [f3, ne_sub, decide_eq_false h4]; rfl)
  exact ⟨u4, (((k1.trans k2).trans k3).trans k4).congr rfl (by simp), t4⟩

end

end Ssz.X86_64.ssz_value_level
