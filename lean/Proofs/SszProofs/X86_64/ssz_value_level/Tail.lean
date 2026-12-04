import SszProofs.X86_64.ssz_value_level.Fin

/-! Labels 90 and 50 of `ssz_value_level`: the status and return, and the packed
level. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- The facts every state of the routine keeps: live, the text loaded, a valid
placement, and the 96 bytes from RCX apart from the text. -/
structure Ok (link : Link) (s : Cpu) : Prop where
  live : s.ms = none
  text : TextLoaded link s.mem
  valid : link.Valid
  tx : ∀ d : Val, d.toNat + 8 ≤ 96 → TextApart link (s.regs.get .rcx + d)

theorem Ok.next {link : Link} {s t : Cpu} (h : Ok link s) (live : t.ms = none) (mem : t.mem = s.mem)
    (rcx : t.regs.get .rcx = s.regs.get .rcx) : Ok link t :=
  ⟨live, mem ▸ h.text, h.valid, rcx ▸ h.tx⟩

theorem Ok.store {link : Link} {s t : Cpu} (h : Ok link s) (live : t.ms = none) (d : Val) (hd : d.toNat + 8 ≤ 96)
    (v : Val) (mem : t.mem = s.mem.writeSize .q (s.regs.get .rcx + d) v)
    (rcx : t.regs.get .rcx = s.regs.get .rcx) : Ok link t :=
  ⟨live, by rw [mem]; exact h.text.store (h.tx d hd), h.valid, rcx ▸ h.tx⟩

/-- Label 90: `xor %eax, %eax; ret`. -/
theorem at90 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 455)
    (can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 2 [⟨false, s.regs.get .rsp, 8⟩] s.mem := by
  have st := zeroD_step s ok.live .rax 2
  have sv := set_saved s.regs .rax 0 (by simp)
  have h := Fin.cons 455 (zeroD .rax) l455 pc ok.live ok.text rfl rfl (by rw [zeroD, st]; exact sv.1)
    (by rw [zeroD, st]; exact sv.2)
    (by
      rw [zeroD, st]
      exact Fin.ret (by rw [pc, pc_next]) ok.live ok.text (by simpa [sv.1] using can) (by simp))
  simpa [zeroD, accessOf_binRegReg, sv.1] using h

/-- The memory label 50 leaves. -/
def M50 (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .rcx + 0) 0).writeSize .q (s.regs.get .rcx + 0x10) (s.regs.get .r8)).writeSize .q
    (s.regs.get .rcx + 0x18) (s.regs.get .rax)).writeSize .q (s.regs.get .rcx + 8) ((s.regs.get .rax + 0x1f) >>> 5)

def A50 (s : Cpu) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨true, s.regs.get .rcx + 0x10, 8⟩, ⟨true, s.regs.get .rcx + 0x18, 8⟩,
   ⟨true, s.regs.get .rcx + 8, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 50: the packed level, `a` := R8, `b` := RAX, `count` := ceil(RAX / 32). -/
theorem at50 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 428)
    (can : canonical ((M50 s).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 8 (A50 s) (M50 s) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (stI .rcx 0 0 7) s t s.regs (s.mem.writeSize .q (s.regs.get .rcx + 0) 0) :=
    ⟨_, Abs.of (stImm_step s live .rcx 0 0 7) rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.store a1.ms 0 (by decide) 0 a1.mem (by rw [a1.regs])
  obtain ⟨s2, a2⟩ : ∃ t, Abs (stR .rcx .r8 0x10 4) s1 t s1.regs
      (s1.mem.writeSize .q (s1.regs.get .rcx + 0x10) (s1.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s1 a1.ms .r8 .rcx 0x10 4) rfl rfl rfl a1.ms⟩
  have o2 : Ok link s2 := o1.store a2.ms 0x10 (by decide) _ a2.mem (by rw [a2.regs])
  obtain ⟨s3, a3⟩ : ∃ t, Abs (stR .rcx .rax 0x18 4) s2 t s2.regs
      (s2.mem.writeSize .q (s2.regs.get .rcx + 0x18) (s2.regs.get .rax)) :=
    ⟨_, Abs.of (movStore_step s2 a2.ms .rax .rcx 0x18 4) rfl rfl rfl a2.ms⟩
  have o3 : Ok link s3 := o2.store a3.ms 0x18 (by decide) _ a3.mem (by rw [a3.regs])
  obtain ⟨s4, a4⟩ : ∃ t, Abs (addI .rax 0x1f) s3 t (s3.regs.set .rax (s3.regs.get .rax + 0x1f)) s3.mem :=
    ⟨_, Abs.of (addRI_step s3 a3.ms .rax 0x1f 4) rfl rfl rfl a3.ms⟩
  have v4 := set_saved s3.regs .rax (s3.regs.get .rax + 0x1f) (by simp)
  have o4 : Ok link s4 := o3.next a4.ms a4.mem (by rw [a4.regs]; simp [Regs.get_set_ne])
  obtain ⟨s5, a5⟩ : ∃ t, Abs (shrI .rax 5) s4 t (s4.regs.set .rax (s4.regs.get .rax >>> 5)) s4.mem :=
    ⟨_, Abs.of (shrRI_step s4 a4.ms .rax 5 4 (by decide)) rfl rfl rfl a4.ms⟩
  have v5 := set_saved s4.regs .rax (s4.regs.get .rax >>> 5) (by simp)
  have o5 : Ok link s5 := o4.next a5.ms a5.mem (by rw [a5.regs]; simp [Regs.get_set_ne])
  obtain ⟨s6, a6⟩ : ∃ t, Abs (stR .rcx .rax 8 4) s5 t s5.regs
      (s5.mem.writeSize .q (s5.regs.get .rcx + 8) (s5.regs.get .rax)) :=
    ⟨_, Abs.of (movStore_step s5 a5.ms .rax .rcx 8 4) rfl rfl rfl a5.ms⟩
  have o6 : Ok link s6 := o5.store a6.ms 8 (by decide) _ a6.mem (by rw [a6.regs])
  -- register and memory facts along the block
  have g1 : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [a1.regs]
  have g2 : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [a2.regs, g1]
  have g3 : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [a3.regs, g2]
  have g4 : ∀ g, g ≠ .rax → s4.regs.get g = s.regs.get g := fun g hg => by
    rw [a4.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g3]
  have x4 : s4.regs.get .rax = s.regs.get .rax + 0x1f := by rw [a4.regs]; simp [g3]
  have g5 : ∀ g, g ≠ .rax → s5.regs.get g = s.regs.get g := fun g hg => by
    rw [a5.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g4 g hg]
  have x5 : s5.regs.get .rax = (s.regs.get .rax + 0x1f) >>> 5 := by rw [a5.regs]; simp [x4]
  have m6 : s6.mem = M50 s := by
    rw [a6.mem, a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]
    simp only [x5, g5 .rcx (by decide), g3, g2, g1, M50]
  have q1 : s1.rip = pcAt link 435 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 439 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 443 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 447 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 451 := by rw [a5.rip, q4, pc_next]; rfl
  have q6 : s6.rip = pcAt link 455 := by rw [a6.rip, q5, pc_next]; rfl
  have sp6 : s6.regs.get .rsp = s.regs.get .rsp := by rw [a6.regs, g5 .rsp (by decide)]
  have t6 := at90 o6 q6 (by rw [sp6, m6]; exact can)
  rw [m6] at t6
  have t5 := Fin.abs 451 l451 q5 o5.live o5.text rfl rfl a6 (keep_saved _).1 (keep_saved _).2 t6
  have t4 := Fin.abs 447 l447 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2 t5
  have t3 := Fin.abs 443 l443 q3 o3.live o3.text rfl rfl a4 v4.1 v4.2 t4
  have t2 := Fin.abs 439 l439 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 435 l435 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 428 l428 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  refine t0.congr rfl ?_
  simp only [stI, stR, addI, shrI, accessOf_stImm, accessOf_store, accessOf_binRegImm, accessOf_shift, A50,
    List.cons_append, List.nil_append, sp6, g1, g2, g3, g4 .rcx (by decide), g5 .rcx (by decide)]

/-- The memory label 40 leaves: `mode` := 3, `count` := `v`, `a` := RSI, `b` := R8. -/
def M40 (s : Cpu) (v : Val) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .rcx + 0) 3).writeSize .q (s.regs.get .rcx + 8) v).writeSize .q
    (s.regs.get .rcx + 0x10) (s.regs.get .rsi)).writeSize .q (s.regs.get .rcx + 0x18) (s.regs.get .r8)

def A40 (s : Cpu) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨false, s.regs.get .rsi + 8, 8⟩, ⟨true, s.regs.get .rcx + 8, 8⟩,
   ⟨true, s.regs.get .rcx + 0x10, 8⟩, ⟨true, s.regs.get .rcx + 0x18, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 40 after the depth test: the fields level of the container node RSI at R8; `v` is its field count. -/
theorem at40b {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 344) (v : Val)
    (hv : (s.mem.writeSize .q (s.regs.get .rcx + 0) 3).readSize .q (s.regs.get .rsi + 8) = v)
    (can : canonical ((M40 s v).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 8 (A40 s) (M40 s v) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (stI .rcx 0 3 7) s t s.regs (s.mem.writeSize .q (s.regs.get .rcx + 0) 3) :=
    ⟨_, Abs.of (stImm_step s live .rcx 0 3 7) rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.store a1.ms 0 (by decide) 3 a1.mem (by rw [a1.regs])
  obtain ⟨s2, a2⟩ : ∃ t, Abs (ld .rax .rsi 8 4) s1 t (s1.regs.set .rax (s1.mem.readSize .q (s1.regs.get .rsi + 8))) s1.mem :=
    ⟨_, Abs.of (movLoad_step s1 a1.ms .rax .rsi 8 4) rfl rfl rfl a1.ms⟩
  have v2 := set_saved s1.regs .rax (s1.mem.readSize .q (s1.regs.get .rsi + 8)) (by simp)
  have o2 : Ok link s2 := o1.next a2.ms a2.mem (by rw [a2.regs]; simp [Regs.get_set_ne])
  obtain ⟨s3, a3⟩ : ∃ t, Abs (stR .rcx .rax 8 4) s2 t s2.regs
      (s2.mem.writeSize .q (s2.regs.get .rcx + 8) (s2.regs.get .rax)) :=
    ⟨_, Abs.of (movStore_step s2 a2.ms .rax .rcx 8 4) rfl rfl rfl a2.ms⟩
  have o3 : Ok link s3 := o2.store a3.ms 8 (by decide) _ a3.mem (by rw [a3.regs])
  obtain ⟨s4, a4⟩ : ∃ t, Abs (stR .rcx .rsi 0x10 4) s3 t s3.regs
      (s3.mem.writeSize .q (s3.regs.get .rcx + 0x10) (s3.regs.get .rsi)) :=
    ⟨_, Abs.of (movStore_step s3 a3.ms .rsi .rcx 0x10 4) rfl rfl rfl a3.ms⟩
  have o4 : Ok link s4 := o3.store a4.ms 0x10 (by decide) _ a4.mem (by rw [a4.regs])
  obtain ⟨s5, a5⟩ : ∃ t, Abs (stR .rcx .r8 0x18 4) s4 t s4.regs
      (s4.mem.writeSize .q (s4.regs.get .rcx + 0x18) (s4.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s4 a4.ms .r8 .rcx 0x18 4) rfl rfl rfl a4.ms⟩
  have o5 : Ok link s5 := o4.store a5.ms 0x18 (by decide) _ a5.mem (by rw [a5.regs])
  have g1 : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [a1.regs]
  have g2 : ∀ g, g ≠ .rax → s2.regs.get g = s.regs.get g := fun g hg => by
    rw [a2.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g1]
  have x2 : s2.regs.get .rax = v := by rw [a2.regs, Regs.get_set_same, a1.mem, g1]; exact hv
  have g3 : ∀ g, g ≠ .rax → s3.regs.get g = s.regs.get g := fun g hg => by rw [a3.regs, g2 g hg]
  have g4 : ∀ g, g ≠ .rax → s4.regs.get g = s.regs.get g := fun g hg => by rw [a4.regs, g3 g hg]
  have g5 : ∀ g, g ≠ .rax → s5.regs.get g = s.regs.get g := fun g hg => by rw [a5.regs, g4 g hg]
  have m5 : s5.mem = M40 s v := by
    rw [a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]
    simp only [x2, g2 _ (show GPR.rcx ≠ .rax by decide), g3 _ (show GPR.rcx ≠ .rax by decide),
      g4 _ (show GPR.rcx ≠ .rax by decide), g3 _ (show GPR.rsi ≠ .rax by decide),
      g4 _ (show GPR.r8 ≠ .rax by decide), M40]
  have q1 : s1.rip = pcAt link 351 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 355 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 359 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 363 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 367 := by rw [a5.rip, q4, pc_next]; rfl
  have sp5 : s5.regs.get .rsp = s.regs.get .rsp := g5 .rsp (by decide)
  have j5 := Seg.jmp o5.valid 367 0x56 2 l367 455 (by decide) (by decide) q5 o5.live o5.text
  have o6 : Ok link {s5 with rip := pcAt link 455} := o5.next o5.live rfl rfl
  have t6 := at90 o6 rfl (by show canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true; rw [sp5, m5]; exact can)
  have t5 := j5.fin t6
  have t4 := Fin.abs 363 l363 q4 o4.live o4.text rfl rfl a5 (keep_saved _).1 (keep_saved _).2 t5
  have t3 := Fin.abs 359 l359 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 355 l355 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 351 l351 q1 o1.live o1.text rfl rfl a2 v2.1 v2.2 t2
  have t0 := Fin.abs 344 l344 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s5 with rip := pcAt link 455} : Cpu).mem = M40 s v from m5] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, ld, accessOf_stImm, accessOf_store, accessOf_load, A40, List.cons_append, List.nil_append,
    List.append_nil, g1, g2 _ (show GPR.rcx ≠ .rax by decide), g3 _ (show GPR.rcx ≠ .rax by decide),
    g4 _ (show GPR.rcx ≠ .rax by decide)]
  rw [show ({s5 with rip := pcAt link 455} : Cpu).regs.get .rsp = s.regs.get .rsp from sp5]

/-- Label 40: `cmpq $64, depth(%rcx)`; a depth other than 64 is the fields level. -/
theorem at40 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 337) (v : Val)
    (hd : s.mem.readSize .q (s.regs.get .rcx + 0x28) ≠ 0x40)
    (hv : (s.mem.writeSize .q (s.regs.get .rcx + 0) 3).readSize .q (s.regs.get .rsi + 8) = v)
    (can : canonical ((M40 s v).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 10 (⟨false, s.regs.get .rcx + 0x28, 8⟩ :: A40 s) (M40 s v) := by
  have live := ok.live
  have e1 := cmpMd_step s live .rcx 0x28 0x40 5
  obtain ⟨s1, a1⟩ : ∃ t, Abs (cmpMD .rcx 0x28 0x40) s t s.regs s.mem := ⟨_, Abs.of e1 rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.next a1.ms a1.mem (by rw [a1.regs])
  have q1 : s1.rip = pcAt link 342 := by rw [a1.rip, pc, pc_next]; rfl
  have fl : Cc.e.eval s1.flags = false := by
    rw [← a1.step, cmpMD, e1, e_sub]; exact decide_eq_false hd
  have k1 := Seg.abs 337 l337 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2
  have j := Seg.fall 342 .e 0x19 2 l342 q1 o1.live o1.text fl
  have o2 : Ok link {s1 with rip := pcAt link (342 + 2)} := o1.next o1.live rfl rfl
  have hv' : (s1.mem.writeSize .q (s1.regs.get .rcx + 0) 3).readSize .q (s1.regs.get .rsi + 8) = v := by
    rw [a1.mem, a1.regs]; exact hv
  have t := at40b (s := {s1 with rip := pcAt link (342 + 2)}) o2 rfl v hv'
    (by simp only [M40, a1.mem, a1.regs]; exact can)
  have r := (k1.fin (j.fin t))
  have e : M40 {s1 with rip := pcAt link (342 + 2)} v = M40 s v := by simp only [M40, a1.mem, a1.regs]
  rw [e] at r
  refine r.congr rfl ?_
  simp only [cmpMD, accessOf_cmpMd, A40, a1.mem, a1.regs, List.nil_append, List.cons_append]

/-- The memory label 41 leaves: `mode` := 4, `count` := `c`, `a` := RSI, `b` := R8, `mixin` := 2. -/
def M41 (s : Cpu) (c : Val) : Mem :=
  (((((s.mem.writeSize .q (s.regs.get .rcx + 0) 4).writeSize .q (s.regs.get .rcx + 8) c).writeSize .q
    (s.regs.get .rcx + 0x10) (s.regs.get .rsi)).writeSize .q (s.regs.get .rcx + 0x18) (s.regs.get .r8)).writeSize .q
    (s.regs.get .rcx + 0x30) 2)

/-- The address of the flags of the last field record: `((length + element − 1) << 5) + fields + 0x18`. -/
def flagsAddr (len el fp : Val) : Val := (len + el - 1) <<< 5 + fp + 0x18

def A41 (s : Cpu) (len el fp : Val) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨false, s.regs.get .rsi + 8, 8⟩, ⟨false, s.regs.get .rsi + 0x10, 8⟩,
   ⟨false, s.regs.get .rdi + 8, 8⟩, ⟨false, flagsAddr len el fp, 8⟩, ⟨true, s.regs.get .rcx + 8, 8⟩,
   ⟨true, s.regs.get .rcx + 0x10, 8⟩, ⟨true, s.regs.get .rcx + 0x18, 8⟩, ⟨true, s.regs.get .rcx + 0x30, 8⟩,
   ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 41: the positions level of the progressive container node RSI at R8. `len` is its field count,
`el` its first field record, `fp` the `fields` pointer of the `Ctx`, `fl` the flags of the last field record;
`count` := (`fl` >> 8) + 1. -/
theorem at41 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 369) (len el fp fl : Val)
    (hlen : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rsi + 8) = len)
    (hel : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rsi + 0x10) = el)
    (hfp : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rdi + 8) = fp)
    (hfl : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (flagsAddr len el fp) = fl)
    (can : canonical ((M41 s ((fl >>> 8) + 1)).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 16 (A41 s len el fp) (M41 s ((fl >>> 8) + 1)) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (stI .rcx 0 4 7) s t s.regs (s.mem.writeSize .q (s.regs.get .rcx + 0) 4) :=
    ⟨_, Abs.of (stImm_step s live .rcx 0 4 7) rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.store a1.ms 0 (by decide) 4 a1.mem (by rw [a1.regs])
  obtain ⟨s2, a2⟩ : ∃ t, Abs (ld .rax .rsi 8 4) s1 t (s1.regs.set .rax (s1.mem.readSize .q (s1.regs.get .rsi + 8))) s1.mem :=
    ⟨_, Abs.of (movLoad_step s1 a1.ms .rax .rsi 8 4) rfl rfl rfl a1.ms⟩
  have v2 := set_saved s1.regs .rax (s1.mem.readSize .q (s1.regs.get .rsi + 8)) (by simp)
  have o2 : Ok link s2 := o1.next a2.ms a2.mem (by rw [a2.regs]; simp [Regs.get_set_ne])
  have g1 : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [a1.regs]
  have g2 : ∀ g, g ≠ .rax → s2.regs.get g = s.regs.get g := fun g hg => by
    rw [a2.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g1]
  have x2 : s2.regs.get .rax = len := by rw [a2.regs, Regs.get_set_same, g1, a1.mem]; exact hlen
  obtain ⟨s3, a3⟩ : ∃ t, Abs (addMD .rax .rsi 0x10) s2 t
      (s2.regs.set .rax (s2.regs.get .rax + s2.mem.readSize .q (s2.regs.get .rsi + 0x10))) s2.mem :=
    ⟨_, Abs.of (addRMd_step s2 a2.ms .rax .rsi 0x10 4) rfl rfl rfl a2.ms⟩
  have v3 := set_saved s2.regs .rax (s2.regs.get .rax + s2.mem.readSize .q (s2.regs.get .rsi + 0x10)) (by simp)
  have o3 : Ok link s3 := o2.next a3.ms a3.mem (by rw [a3.regs]; simp [Regs.get_set_ne])
  have g3 : ∀ g, g ≠ .rax → s3.regs.get g = s.regs.get g := fun g hg => by
    rw [a3.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g2 g hg]
  have x3 : s3.regs.get .rax = len + el := by
    rw [a3.regs, Regs.get_set_same, x2, a2.mem, g2 .rsi (by decide), a1.mem]; rw [hel]
  obtain ⟨s4, a4⟩ : ∃ t, Abs (decI .rax) s3 t (s3.regs.set .rax (s3.regs.get .rax - 1#64)) s3.mem :=
    ⟨_, Abs.of (dec_step s3 a3.ms .rax 3) rfl rfl rfl a3.ms⟩
  have v4 := set_saved s3.regs .rax (s3.regs.get .rax - 1#64) (by simp)
  have o4 : Ok link s4 := o3.next a4.ms a4.mem (by rw [a4.regs]; simp [Regs.get_set_ne])
  have g4 : ∀ g, g ≠ .rax → s4.regs.get g = s.regs.get g := fun g hg => by
    rw [a4.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g3 g hg]
  have x4 : s4.regs.get .rax = len + el - 1 := by rw [a4.regs, Regs.get_set_same, x3]; rfl
  obtain ⟨s5, a5⟩ : ∃ t, Abs (shlI .rax 5) s4 t (s4.regs.set .rax (s4.regs.get .rax <<< 5)) s4.mem :=
    ⟨_, Abs.of (shlRI_step s4 a4.ms .rax 5 4 (by decide)) rfl rfl rfl a4.ms⟩
  have v5 := set_saved s4.regs .rax (s4.regs.get .rax <<< 5) (by simp)
  have o5 : Ok link s5 := o4.next a5.ms a5.mem (by rw [a5.regs]; simp [Regs.get_set_ne])
  have g5 : ∀ g, g ≠ .rax → s5.regs.get g = s.regs.get g := fun g hg => by
    rw [a5.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g4 g hg]
  have x5 : s5.regs.get .rax = (len + el - 1) <<< 5 := by rw [a5.regs, Regs.get_set_same, x4]
  obtain ⟨s6, a6⟩ : ∃ t, Abs (addMD .rax .rdi 8) s5 t
      (s5.regs.set .rax (s5.regs.get .rax + s5.mem.readSize .q (s5.regs.get .rdi + 8))) s5.mem :=
    ⟨_, Abs.of (addRMd_step s5 a5.ms .rax .rdi 8 4) rfl rfl rfl a5.ms⟩
  have v6 := set_saved s5.regs .rax (s5.regs.get .rax + s5.mem.readSize .q (s5.regs.get .rdi + 8)) (by simp)
  have o6 : Ok link s6 := o5.next a6.ms a6.mem (by rw [a6.regs]; simp [Regs.get_set_ne])
  have g6 : ∀ g, g ≠ .rax → s6.regs.get g = s.regs.get g := fun g hg => by
    rw [a6.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g5 g hg]
  have m5 : s5.mem = s1.mem := by rw [a5.mem, a4.mem, a3.mem, a2.mem]
  have x6 : s6.regs.get .rax = (len + el - 1) <<< 5 + fp := by
    rw [a6.regs, Regs.get_set_same, x5, m5, g5 .rdi (by decide), a1.mem, hfp]
  obtain ⟨s7, a7⟩ : ∃ t, Abs (ld .rax .rax 0x18 4) s6 t
      (s6.regs.set .rax (s6.mem.readSize .q (s6.regs.get .rax + 0x18))) s6.mem :=
    ⟨_, Abs.of (movLoad_step s6 a6.ms .rax .rax 0x18 4) rfl rfl rfl a6.ms⟩
  have v7 := set_saved s6.regs .rax (s6.mem.readSize .q (s6.regs.get .rax + 0x18)) (by simp)
  have o7 : Ok link s7 := o6.next a7.ms a7.mem (by rw [a7.regs]; simp [Regs.get_set_ne])
  have g7 : ∀ g, g ≠ .rax → s7.regs.get g = s.regs.get g := fun g hg => by
    rw [a7.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g6 g hg]
  have m6 : s6.mem = s1.mem := by rw [a6.mem, m5]
  have x7 : s7.regs.get .rax = fl := by
    rw [a7.regs, Regs.get_set_same, x6, m6, a1.mem]
    have : (len + el - 1) <<< 5 + fp + 0x18 = flagsAddr len el fp := rfl
    rw [this, hfl]
  obtain ⟨s8, a8⟩ : ∃ t, Abs (shrI .rax 8) s7 t (s7.regs.set .rax (s7.regs.get .rax >>> 8)) s7.mem :=
    ⟨_, Abs.of (shrRI_step s7 a7.ms .rax 8 4 (by decide)) rfl rfl rfl a7.ms⟩
  have v8 := set_saved s7.regs .rax (s7.regs.get .rax >>> 8) (by simp)
  have o8 : Ok link s8 := o7.next a8.ms a8.mem (by rw [a8.regs]; simp [Regs.get_set_ne])
  have g8 : ∀ g, g ≠ .rax → s8.regs.get g = s.regs.get g := fun g hg => by
    rw [a8.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g7 g hg]
  have x8 : s8.regs.get .rax = fl >>> 8 := by rw [a8.regs, Regs.get_set_same, x7]
  obtain ⟨s9, a9⟩ : ∃ t, Abs (incI .rax) s8 t (s8.regs.set .rax (s8.regs.get .rax + 1#64)) s8.mem :=
    ⟨_, Abs.of (inc_step s8 a8.ms .rax 3) rfl rfl rfl a8.ms⟩
  have v9 := set_saved s8.regs .rax (s8.regs.get .rax + 1#64) (by simp)
  have o9 : Ok link s9 := o8.next a9.ms a9.mem (by rw [a9.regs]; simp [Regs.get_set_ne])
  have g9 : ∀ g, g ≠ .rax → s9.regs.get g = s.regs.get g := fun g hg => by
    rw [a9.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g8 g hg]
  have x9 : s9.regs.get .rax = (fl >>> 8) + 1 := by rw [a9.regs, Regs.get_set_same, x8]; rfl
  obtain ⟨s10, a10⟩ : ∃ t, Abs (stR .rcx .rax 8 4) s9 t s9.regs
      (s9.mem.writeSize .q (s9.regs.get .rcx + 8) (s9.regs.get .rax)) :=
    ⟨_, Abs.of (movStore_step s9 a9.ms .rax .rcx 8 4) rfl rfl rfl a9.ms⟩
  have o10 : Ok link s10 := o9.store a10.ms 8 (by decide) _ a10.mem (by rw [a10.regs])
  obtain ⟨s11, a11⟩ : ∃ t, Abs (stR .rcx .rsi 0x10 4) s10 t s10.regs
      (s10.mem.writeSize .q (s10.regs.get .rcx + 0x10) (s10.regs.get .rsi)) :=
    ⟨_, Abs.of (movStore_step s10 a10.ms .rsi .rcx 0x10 4) rfl rfl rfl a10.ms⟩
  have o11 : Ok link s11 := o10.store a11.ms 0x10 (by decide) _ a11.mem (by rw [a11.regs])
  obtain ⟨s12, a12⟩ : ∃ t, Abs (stR .rcx .r8 0x18 4) s11 t s11.regs
      (s11.mem.writeSize .q (s11.regs.get .rcx + 0x18) (s11.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s11 a11.ms .r8 .rcx 0x18 4) rfl rfl rfl a11.ms⟩
  have o12 : Ok link s12 := o11.store a12.ms 0x18 (by decide) _ a12.mem (by rw [a12.regs])
  obtain ⟨s13, a13⟩ : ∃ t, Abs (stI .rcx 0x30 2 8) s12 t s12.regs
      (s12.mem.writeSize .q (s12.regs.get .rcx + 0x30) 2) :=
    ⟨_, Abs.of (stImm_step s12 a12.ms .rcx 0x30 2 8) rfl rfl rfl a12.ms⟩
  have o13 : Ok link s13 := o12.store a13.ms 0x30 (by decide) 2 a13.mem (by rw [a13.regs])
  have r10 : ∀ g, s10.regs.get g = s9.regs.get g := fun g => by rw [a10.regs]
  have r11 : ∀ g, s11.regs.get g = s9.regs.get g := fun g => by rw [a11.regs, r10]
  have r12 : ∀ g, s12.regs.get g = s9.regs.get g := fun g => by rw [a12.regs, r11]
  have r13 : ∀ g, s13.regs.get g = s9.regs.get g := fun g => by rw [a13.regs, r12]
  have c9 := g9 .rcx (by decide)
  have si9 := g9 .rsi (by decide)
  have r89 := g9 .r8 (by decide)
  have sp9 := g9 .rsp (by decide)
  have m13 : s13.mem = M41 s ((fl >>> 8) + 1) := by
    simp only [M41, a13.mem, a12.mem, a11.mem, a10.mem, a9.mem, a8.mem, a7.mem, a6.mem, a5.mem, a4.mem, a3.mem,
      a2.mem, a1.mem, r10, r11, r12, c9, si9, r89, x9]
  have q1 : s1.rip = pcAt link 376 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 380 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 384 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 387 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 391 := by rw [a5.rip, q4, pc_next]; rfl
  have q6 : s6.rip = pcAt link 395 := by rw [a6.rip, q5, pc_next]; rfl
  have q7 : s7.rip = pcAt link 399 := by rw [a7.rip, q6, pc_next]; rfl
  have q8 : s8.rip = pcAt link 403 := by rw [a8.rip, q7, pc_next]; rfl
  have q9 : s9.rip = pcAt link 406 := by rw [a9.rip, q8, pc_next]; rfl
  have q10 : s10.rip = pcAt link 410 := by rw [a10.rip, q9, pc_next]; rfl
  have q11 : s11.rip = pcAt link 414 := by rw [a11.rip, q10, pc_next]; rfl
  have q12 : s12.rip = pcAt link 418 := by rw [a12.rip, q11, pc_next]; rfl
  have q13 : s13.rip = pcAt link 426 := by rw [a13.rip, q12, pc_next]; rfl
  have sp13 : s13.regs.get .rsp = s.regs.get .rsp := by rw [r13, sp9]
  have j13 := Seg.jmp o13.valid 426 0x1b 2 l426 455 (by decide) (by decide) q13 o13.live o13.text
  have o14 : Ok link {s13 with rip := pcAt link 455} := o13.next o13.live rfl rfl
  have t14 := at90 o14 rfl (by
    show canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true
    rw [sp13, m13]; exact can)
  have t13 := j13.fin t14
  have t12 := Fin.abs 418 l418 q12 o12.live o12.text rfl rfl a13 (keep_saved _).1 (keep_saved _).2 t13
  have t11 := Fin.abs 414 l414 q11 o11.live o11.text rfl rfl a12 (keep_saved _).1 (keep_saved _).2 t12
  have t10 := Fin.abs 410 l410 q10 o10.live o10.text rfl rfl a11 (keep_saved _).1 (keep_saved _).2 t11
  have t9 := Fin.abs 406 l406 q9 o9.live o9.text rfl rfl a10 (keep_saved _).1 (keep_saved _).2 t10
  have t8 := Fin.abs 403 l403 q8 o8.live o8.text rfl rfl a9 v9.1 v9.2 t9
  have t7 := Fin.abs 399 l399 q7 o7.live o7.text rfl rfl a8 v8.1 v8.2 t8
  have t6 := Fin.abs 395 l395 q6 o6.live o6.text rfl rfl a7 v7.1 v7.2 t7
  have t5 := Fin.abs 391 l391 q5 o5.live o5.text rfl rfl a6 v6.1 v6.2 t6
  have t4 := Fin.abs 387 l387 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2 t5
  have t3 := Fin.abs 384 l384 q3 o3.live o3.text rfl rfl a4 v4.1 v4.2 t4
  have t2 := Fin.abs 380 l380 q2 o2.live o2.text rfl rfl a3 v3.1 v3.2 t3
  have t1 := Fin.abs 376 l376 q1 o1.live o1.text rfl rfl a2 v2.1 v2.2 t2
  have t0 := Fin.abs 369 l369 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s13 with rip := pcAt link 455} : Cpu).mem = M41 s ((fl >>> 8) + 1) from m13] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, ld, addMD, decI, shlI, shrI, incI, accessOf_stImm, accessOf_store, accessOf_load, accessOf_addRMd,
    accessOf_dec, accessOf_shl, accessOf_shift, accessOf_inc, A41, flagsAddr, List.cons_append, List.nil_append, List.append_nil,
    g1, g2 _ (show GPR.rsi ≠ .rax by decide), g5 _ (show GPR.rdi ≠ .rax by decide), x6, r10, r11, r12, c9, si9, r89]
  rw [show ({s13 with rip := pcAt link 455} : Cpu).regs.get .rsp = s.regs.get .rsp from sp13]

/-- Label 40 with depth 64: the positions level of a progressive container (`cmpq`, the taken `je`, label 41). -/
theorem at40p {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 337) (len el fp fl : Val)
    (hd : s.mem.readSize .q (s.regs.get .rcx + 0x28) = 0x40)
    (hlen : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rsi + 8) = len)
    (hel : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rsi + 0x10) = el)
    (hfp : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (s.regs.get .rdi + 8) = fp)
    (hfl : (s.mem.writeSize .q (s.regs.get .rcx + 0) 4).readSize .q (flagsAddr len el fp) = fl)
    (can : canonical ((M41 s ((fl >>> 8) + 1)).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 18 (⟨false, s.regs.get .rcx + 0x28, 8⟩ :: A41 s len el fp) (M41 s ((fl >>> 8) + 1)) := by
  have live := ok.live
  have e1 := cmpMd_step s live .rcx 0x28 0x40 5
  obtain ⟨s1, a1⟩ : ∃ t, Abs (cmpMD .rcx 0x28 0x40) s t s.regs s.mem := ⟨_, Abs.of e1 rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.next a1.ms a1.mem (by rw [a1.regs])
  have q1 : s1.rip = pcAt link 342 := by rw [a1.rip, pc, pc_next]; rfl
  have fl' : Cc.e.eval s1.flags = true := by
    rw [← a1.step, cmpMD, e1, e_sub]; exact decide_eq_true hd
  have k1 := Seg.abs 337 l337 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2
  have j := Seg.taken o1.valid 342 .e 0x19 2 l342 369 (by decide) (by decide) q1 o1.live o1.text fl'
  have o2 : Ok link {s1 with rip := pcAt link 369} := o1.next o1.live rfl rfl
  have t := at41 (s := {s1 with rip := pcAt link 369}) o2 rfl len el fp fl
    (by simp only [a1.mem, a1.regs]; exact hlen) (by simp only [a1.mem, a1.regs]; exact hel)
    (by simp only [a1.mem, a1.regs]; exact hfp) (by simp only [a1.mem, a1.regs]; exact hfl)
    (by simp only [M41, a1.mem, a1.regs]; exact can)
  have r := (k1.fin (j.fin t))
  have e : M41 {s1 with rip := pcAt link 369} ((fl >>> 8) + 1) = M41 s ((fl >>> 8) + 1) := by
    simp only [M41, a1.mem, a1.regs]
  rw [e] at r
  refine r.congr rfl ?_
  simp only [cmpMD, accessOf_cmpMd, A41, a1.mem, a1.regs, List.nil_append, List.cons_append]

/-- The memory label 32 leaves: `mode` := 1 (fixed), `count` := R10, `a` := RDX, `b` := R8, `c` := `v`. -/
def M32a (s : Cpu) : Mem :=
  (((s.mem.writeSize .q (s.regs.get .rcx + 0) 1).writeSize .q (s.regs.get .rcx + 8) (s.regs.get .r10)).writeSize .q
    (s.regs.get .rcx + 0x10) (s.regs.get .rdx)).writeSize .q (s.regs.get .rcx + 0x18) (s.regs.get .r8)

def M32 (s : Cpu) (v : Val) : Mem := (M32a s).writeSize .q (s.regs.get .rcx + 0x20) v

def A32 (s : Cpu) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨true, s.regs.get .rcx + 8, 8⟩, ⟨true, s.regs.get .rcx + 0x10, 8⟩,
   ⟨true, s.regs.get .rcx + 0x18, 8⟩, ⟨false, s.regs.get .rdx + 0x20, 8⟩, ⟨true, s.regs.get .rcx + 0x20, 8⟩,
   ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 32: the fixed-size elements level; `v` is the element's `mem_size`. -/
theorem at32 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 280) (v : Val)
    (hv : (M32a s).readSize .q (s.regs.get .rdx + 0x20) = v)
    (can : canonical ((M32 s v).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 9 (A32 s) (M32 s v) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (stI .rcx 0 1 7) s t s.regs (s.mem.writeSize .q (s.regs.get .rcx + 0) 1) :=
    ⟨_, Abs.of (stImm_step s live .rcx 0 1 7) rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.store a1.ms 0 (by decide) 1 a1.mem (by rw [a1.regs])
  obtain ⟨s2, a2⟩ : ∃ t, Abs (stR .rcx .r10 8 4) s1 t s1.regs
      (s1.mem.writeSize .q (s1.regs.get .rcx + 8) (s1.regs.get .r10)) :=
    ⟨_, Abs.of (movStore_step s1 a1.ms .r10 .rcx 8 4) rfl rfl rfl a1.ms⟩
  have o2 : Ok link s2 := o1.store a2.ms 8 (by decide) _ a2.mem (by rw [a2.regs])
  obtain ⟨s3, a3⟩ : ∃ t, Abs (stR .rcx .rdx 0x10 4) s2 t s2.regs
      (s2.mem.writeSize .q (s2.regs.get .rcx + 0x10) (s2.regs.get .rdx)) :=
    ⟨_, Abs.of (movStore_step s2 a2.ms .rdx .rcx 0x10 4) rfl rfl rfl a2.ms⟩
  have o3 : Ok link s3 := o2.store a3.ms 0x10 (by decide) _ a3.mem (by rw [a3.regs])
  obtain ⟨s4, a4⟩ : ∃ t, Abs (stR .rcx .r8 0x18 4) s3 t s3.regs
      (s3.mem.writeSize .q (s3.regs.get .rcx + 0x18) (s3.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s3 a3.ms .r8 .rcx 0x18 4) rfl rfl rfl a3.ms⟩
  have o4 : Ok link s4 := o3.store a4.ms 0x18 (by decide) _ a4.mem (by rw [a4.regs])
  obtain ⟨s5, a5⟩ : ∃ t, Abs (ld .rax .rdx 0x20 4) s4 t (s4.regs.set .rax (s4.mem.readSize .q (s4.regs.get .rdx + 0x20))) s4.mem :=
    ⟨_, Abs.of (movLoad_step s4 a4.ms .rax .rdx 0x20 4) rfl rfl rfl a4.ms⟩
  have v5 := set_saved s4.regs .rax (s4.mem.readSize .q (s4.regs.get .rdx + 0x20)) (by simp)
  have o5 : Ok link s5 := o4.next a5.ms a5.mem (by rw [a5.regs]; simp [Regs.get_set_ne])
  obtain ⟨s6, a6⟩ : ∃ t, Abs (stR .rcx .rax 0x20 4) s5 t s5.regs
      (s5.mem.writeSize .q (s5.regs.get .rcx + 0x20) (s5.regs.get .rax)) :=
    ⟨_, Abs.of (movStore_step s5 a5.ms .rax .rcx 0x20 4) rfl rfl rfl a5.ms⟩
  have o6 : Ok link s6 := o5.store a6.ms 0x20 (by decide) _ a6.mem (by rw [a6.regs])
  have g1 : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [a1.regs]
  have g2 : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [a2.regs, g1]
  have g3 : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [a3.regs, g2]
  have g4 : ∀ g, s4.regs.get g = s.regs.get g := fun g => by rw [a4.regs, g3]
  have m4 : s4.mem = M32a s := by
    rw [a4.mem, a3.mem, a2.mem, a1.mem]; simp only [g1, g2, g3, M32a]
  have g5 : ∀ g, g ≠ .rax → s5.regs.get g = s.regs.get g := fun g hg => by
    rw [a5.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g4]
  have x5 : s5.regs.get .rax = v := by rw [a5.regs, Regs.get_set_same, m4, g4]; exact hv
  have g6 : ∀ g, g ≠ .rax → s6.regs.get g = s.regs.get g := fun g hg => by rw [a6.regs, g5 g hg]
  have m6 : s6.mem = M32 s v := by
    rw [a6.mem, a5.mem, m4, x5, g5 _ (show GPR.rcx ≠ .rax by decide)]; rfl
  have q1 : s1.rip = pcAt link 287 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 291 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 295 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 299 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 303 := by rw [a5.rip, q4, pc_next]; rfl
  have q6 : s6.rip = pcAt link 307 := by rw [a6.rip, q5, pc_next]; rfl
  have sp6 : s6.regs.get .rsp = s.regs.get .rsp := g6 .rsp (by decide)
  have j6 := Seg.jmp o6.valid 307 0x8f 5 l307 455 (by decide) (by decide) q6 o6.live o6.text
  have o7 : Ok link {s6 with rip := pcAt link 455} := o6.next o6.live rfl rfl
  have t7 := at90 o7 rfl (by show canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true; rw [sp6, m6]; exact can)
  have t6 := j6.fin t7
  have t5 := Fin.abs 303 l303 q5 o5.live o5.text rfl rfl a6 (keep_saved _).1 (keep_saved _).2 t6
  have t4 := Fin.abs 299 l299 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2 t5
  have t3 := Fin.abs 295 l295 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 291 l291 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 287 l287 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 280 l280 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s6 with rip := pcAt link 455} : Cpu).mem = M32 s v from m6] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, ld, accessOf_stImm, accessOf_store, accessOf_load, A32, List.cons_append, List.nil_append,
    List.append_nil, g1, g2, g3, g4, g5 _ (show GPR.rcx ≠ .rax by decide)]
  rw [show ({s6 with rip := pcAt link 455} : Cpu).regs.get .rsp = s.regs.get .rsp from sp6]

/-- The memory label 35 leaves: `mode` := 2 (variable), `count` := R10, `a` := RDX, `b` := `walk_v` := R8. -/
def M35 (s : Cpu) : Mem :=
  ((((s.mem.writeSize .q (s.regs.get .rcx + 0) 2).writeSize .q (s.regs.get .rcx + 8) (s.regs.get .r10)).writeSize .q
    (s.regs.get .rcx + 0x10) (s.regs.get .rdx)).writeSize .q (s.regs.get .rcx + 0x18) (s.regs.get .r8)).writeSize .q
    (s.regs.get .rcx + 0x48) (s.regs.get .r8)

def A35 (s : Cpu) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨true, s.regs.get .rcx + 8, 8⟩, ⟨true, s.regs.get .rcx + 0x10, 8⟩,
   ⟨true, s.regs.get .rcx + 0x18, 8⟩, ⟨true, s.regs.get .rcx + 0x48, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 35: the variable-size elements level. -/
theorem at35 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 312)
    (can : canonical ((M35 s).readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 8 (A35 s) (M35 s) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (stI .rcx 0 2 7) s t s.regs (s.mem.writeSize .q (s.regs.get .rcx + 0) 2) :=
    ⟨_, Abs.of (stImm_step s live .rcx 0 2 7) rfl rfl rfl live⟩
  have o1 : Ok link s1 := ok.store a1.ms 0 (by decide) 2 a1.mem (by rw [a1.regs])
  obtain ⟨s2, a2⟩ : ∃ t, Abs (stR .rcx .r10 8 4) s1 t s1.regs
      (s1.mem.writeSize .q (s1.regs.get .rcx + 8) (s1.regs.get .r10)) :=
    ⟨_, Abs.of (movStore_step s1 a1.ms .r10 .rcx 8 4) rfl rfl rfl a1.ms⟩
  have o2 : Ok link s2 := o1.store a2.ms 8 (by decide) _ a2.mem (by rw [a2.regs])
  obtain ⟨s3, a3⟩ : ∃ t, Abs (stR .rcx .rdx 0x10 4) s2 t s2.regs
      (s2.mem.writeSize .q (s2.regs.get .rcx + 0x10) (s2.regs.get .rdx)) :=
    ⟨_, Abs.of (movStore_step s2 a2.ms .rdx .rcx 0x10 4) rfl rfl rfl a2.ms⟩
  have o3 : Ok link s3 := o2.store a3.ms 0x10 (by decide) _ a3.mem (by rw [a3.regs])
  obtain ⟨s4, a4⟩ : ∃ t, Abs (stR .rcx .r8 0x18 4) s3 t s3.regs
      (s3.mem.writeSize .q (s3.regs.get .rcx + 0x18) (s3.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s3 a3.ms .r8 .rcx 0x18 4) rfl rfl rfl a3.ms⟩
  have o4 : Ok link s4 := o3.store a4.ms 0x18 (by decide) _ a4.mem (by rw [a4.regs])
  obtain ⟨s5, a5⟩ : ∃ t, Abs (stR .rcx .r8 0x48 4) s4 t s4.regs
      (s4.mem.writeSize .q (s4.regs.get .rcx + 0x48) (s4.regs.get .r8)) :=
    ⟨_, Abs.of (movStore_step s4 a4.ms .r8 .rcx 0x48 4) rfl rfl rfl a4.ms⟩
  have o5 : Ok link s5 := o4.store a5.ms 0x48 (by decide) _ a5.mem (by rw [a5.regs])
  have g1 : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [a1.regs]
  have g2 : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [a2.regs, g1]
  have g3 : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [a3.regs, g2]
  have g4 : ∀ g, s4.regs.get g = s.regs.get g := fun g => by rw [a4.regs, g3]
  have g5 : ∀ g, s5.regs.get g = s.regs.get g := fun g => by rw [a5.regs, g4]
  have m5 : s5.mem = M35 s := by
    rw [a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]; simp only [g1, g2, g3, g4, M35]
  have q1 : s1.rip = pcAt link 319 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 323 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 327 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 331 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 335 := by rw [a5.rip, q4, pc_next]; rfl
  have j5 := Seg.jmp o5.valid 335 0x76 2 l335 455 (by decide) (by decide) q5 o5.live o5.text
  have o6 : Ok link {s5 with rip := pcAt link 455} := o5.next o5.live rfl rfl
  have t6 := at90 o6 rfl (by show canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true; rw [g5, m5]; exact can)
  have t5 := j5.fin t6
  have t4 := Fin.abs 331 l331 q4 o4.live o4.text rfl rfl a5 (keep_saved _).1 (keep_saved _).2 t5
  have t3 := Fin.abs 327 l327 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 323 l323 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 319 l319 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 312 l312 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s5 with rip := pcAt link 455} : Cpu).mem = M35 s from m5] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, accessOf_stImm, accessOf_store, A35, List.cons_append, List.nil_append,
    List.append_nil, g1, g2, g3, g4]
  rw [show ({s5 with rip := pcAt link 455} : Cpu).regs.get .rsp = s.regs.get .rsp from g5 .rsp]

end Ssz.X86_64.ssz_value_level
