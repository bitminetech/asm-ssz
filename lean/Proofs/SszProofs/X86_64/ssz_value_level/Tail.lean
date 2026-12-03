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
theorem at90 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 383)
    (can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 2 [⟨false, s.regs.get .rsp, 8⟩] s.mem := by
  have st := zeroD_step s ok.live .rax 2
  have sv := set_saved s.regs .rax 0 (by simp)
  have h := Fin.cons 383 (zeroD .rax) l383 pc ok.live ok.text rfl rfl (by rw [zeroD, st]; exact sv.1)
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
theorem at50 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 356)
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
  have q1 : s1.rip = pcAt link 363 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 367 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 371 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 375 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 379 := by rw [a5.rip, q4, pc_next]; rfl
  have q6 : s6.rip = pcAt link 383 := by rw [a6.rip, q5, pc_next]; rfl
  have sp6 : s6.regs.get .rsp = s.regs.get .rsp := by rw [a6.regs, g5 .rsp (by decide)]
  have t6 := at90 o6 q6 (by rw [sp6, m6]; exact can)
  rw [m6] at t6
  have t5 := Fin.abs 379 l379 q5 o5.live o5.text rfl rfl a6 (keep_saved _).1 (keep_saved _).2 t6
  have t4 := Fin.abs 375 l375 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2 t5
  have t3 := Fin.abs 371 l371 q3 o3.live o3.text rfl rfl a4 v4.1 v4.2 t4
  have t2 := Fin.abs 367 l367 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 363 l363 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 356 l356 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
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

/-- Label 40: the fields level of the container node RSI at R8; `v` is its field count. -/
theorem at40 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 331) (v : Val)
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
  have q1 : s1.rip = pcAt link 338 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 342 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 346 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 350 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 354 := by rw [a5.rip, q4, pc_next]; rfl
  have sp5 : s5.regs.get .rsp = s.regs.get .rsp := g5 .rsp (by decide)
  have j5 := Seg.jmp o5.valid 354 0x1b 2 l354 383 (by decide) (by decide) q5 o5.live o5.text
  have o6 : Ok link {s5 with rip := pcAt link 383} := o5.next o5.live rfl rfl
  have t6 := at90 o6 rfl (by show canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true; rw [sp5, m5]; exact can)
  have t5 := j5.fin t6
  have t4 := Fin.abs 350 l350 q4 o4.live o4.text rfl rfl a5 (keep_saved _).1 (keep_saved _).2 t5
  have t3 := Fin.abs 346 l346 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 342 l342 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 338 l338 q1 o1.live o1.text rfl rfl a2 v2.1 v2.2 t2
  have t0 := Fin.abs 331 l331 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s5 with rip := pcAt link 383} : Cpu).mem = M40 s v from m5] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, ld, accessOf_stImm, accessOf_store, accessOf_load, A40, List.cons_append, List.nil_append,
    List.append_nil, g1, g2 _ (show GPR.rcx ≠ .rax by decide), g3 _ (show GPR.rcx ≠ .rax by decide),
    g4 _ (show GPR.rcx ≠ .rax by decide)]
  rw [show ({s5 with rip := pcAt link 383} : Cpu).regs.get .rsp = s.regs.get .rsp from sp5]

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
theorem at32 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 277) (v : Val)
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
  have q1 : s1.rip = pcAt link 284 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 288 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 292 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 296 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 300 := by rw [a5.rip, q4, pc_next]; rfl
  have q6 : s6.rip = pcAt link 304 := by rw [a6.rip, q5, pc_next]; rfl
  have sp6 : s6.regs.get .rsp = s.regs.get .rsp := g6 .rsp (by decide)
  have j6 := Seg.jmp o6.valid 304 0x4d 2 l304 383 (by decide) (by decide) q6 o6.live o6.text
  have o7 : Ok link {s6 with rip := pcAt link 383} := o6.next o6.live rfl rfl
  have t7 := at90 o7 rfl (by show canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true; rw [sp6, m6]; exact can)
  have t6 := j6.fin t7
  have t5 := Fin.abs 300 l300 q5 o5.live o5.text rfl rfl a6 (keep_saved _).1 (keep_saved _).2 t6
  have t4 := Fin.abs 296 l296 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2 t5
  have t3 := Fin.abs 292 l292 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 288 l288 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 284 l284 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 277 l277 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s6 with rip := pcAt link 383} : Cpu).mem = M32 s v from m6] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, ld, accessOf_stImm, accessOf_store, accessOf_load, A32, List.cons_append, List.nil_append,
    List.append_nil, g1, g2, g3, g4, g5 _ (show GPR.rcx ≠ .rax by decide)]
  rw [show ({s6 with rip := pcAt link 383} : Cpu).regs.get .rsp = s.regs.get .rsp from sp6]

/-- The memory label 35 leaves: `mode` := 2 (variable), `count` := R10, `a` := RDX, `b` := `walk_v` := R8. -/
def M35 (s : Cpu) : Mem :=
  ((((s.mem.writeSize .q (s.regs.get .rcx + 0) 2).writeSize .q (s.regs.get .rcx + 8) (s.regs.get .r10)).writeSize .q
    (s.regs.get .rcx + 0x10) (s.regs.get .rdx)).writeSize .q (s.regs.get .rcx + 0x18) (s.regs.get .r8)).writeSize .q
    (s.regs.get .rcx + 0x48) (s.regs.get .r8)

def A35 (s : Cpu) : List DataAccess :=
  [⟨true, s.regs.get .rcx + 0, 8⟩, ⟨true, s.regs.get .rcx + 8, 8⟩, ⟨true, s.regs.get .rcx + 0x10, 8⟩,
   ⟨true, s.regs.get .rcx + 0x18, 8⟩, ⟨true, s.regs.get .rcx + 0x48, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]

/-- Label 35: the variable-size elements level. -/
theorem at35 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 306)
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
  have q1 : s1.rip = pcAt link 313 := by rw [a1.rip, pc, pc_next]; rfl
  have q2 : s2.rip = pcAt link 317 := by rw [a2.rip, q1, pc_next]; rfl
  have q3 : s3.rip = pcAt link 321 := by rw [a3.rip, q2, pc_next]; rfl
  have q4 : s4.rip = pcAt link 325 := by rw [a4.rip, q3, pc_next]; rfl
  have q5 : s5.rip = pcAt link 329 := by rw [a5.rip, q4, pc_next]; rfl
  have j5 := Seg.jmp o5.valid 329 0x34 2 l329 383 (by decide) (by decide) q5 o5.live o5.text
  have o6 : Ok link {s5 with rip := pcAt link 383} := o5.next o5.live rfl rfl
  have t6 := at90 o6 rfl (by show canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true; rw [g5, m5]; exact can)
  have t5 := j5.fin t6
  have t4 := Fin.abs 325 l325 q4 o4.live o4.text rfl rfl a5 (keep_saved _).1 (keep_saved _).2 t5
  have t3 := Fin.abs 321 l321 q3 o3.live o3.text rfl rfl a4 (keep_saved _).1 (keep_saved _).2 t4
  have t2 := Fin.abs 317 l317 q2 o2.live o2.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2 t3
  have t1 := Fin.abs 313 l313 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2 t2
  have t0 := Fin.abs 306 l306 pc live ok.text rfl rfl a1 (keep_saved _).1 (keep_saved _).2 t1
  rw [show ({s5 with rip := pcAt link 383} : Cpu).mem = M35 s from m5] at t0
  refine t0.congr rfl ?_
  simp only [stI, stR, accessOf_stImm, accessOf_store, A35, List.cons_append, List.nil_append,
    List.append_nil, g1, g2, g3, g4]
  rw [show ({s5 with rip := pcAt link 383} : Cpu).regs.get .rsp = s.regs.get .rsp from g5 .rsp]

end Ssz.X86_64.ssz_value_level
