import SszProofs.X86_64.ssz_value_level.Tail

/-! Label 30 of `ssz_value_level`: the elements of node RDX, three outcomes. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- A block's end state: the routine facts, at offset `j`, registers `R`, memory `M`. -/
structure To (link : Link) (t : Cpu) (j : Nat) (R : Regs) (M : Mem) : Prop where
  ok : Ok link t
  pc : t.rip = pcAt link j
  regs : t.regs = R
  mem : t.mem = M

theorem To.jump {link : Link} {t : Cpu} {j T : Nat} {R : Regs} {M : Mem} (h : To link t j R M) :
    To link {t with rip := pcAt link T} T R M := ⟨h.ok.next h.ok.live rfl rfl, rfl, h.regs, h.mem⟩

/-! ## One instruction from a `To` state -/

section Kit
variable {link : Link} {t : Cpu} {j : Nat} {R : Regs} {M : Mem}

/-- A load into a scratch register. -/
theorem To.load (tt : To link t j R M) (dst base : GPR) (d : Val) (len : Nat) (ok : listed vl j [ld dst base d len] = true)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rcx) :
    ∃ u, Seg link t u 1 [⟨false, R.get base + d, 8⟩] ∧
      To link u (j + len) (R.set dst (M.readSize .q (R.get base + d))) M := by
  have live := tt.ok.live
  have e := movLoad_step t live dst base d len
  obtain ⟨u, a⟩ : ∃ w, Abs (ld dst base d len) t w (t.regs.set dst (t.mem.readSize .q (t.regs.get base + d))) t.mem :=
    ⟨_, Abs.of e rfl rfl rfl live⟩
  have v := set_saved t.regs dst (t.mem.readSize .q (t.regs.get base + d)) hd
  have k := Seg.abs j ok tt.pc live tt.ok.text rfl rfl a v.1 v.2
  refine ⟨u, k.congr rfl (by simp [ld, accessOf_load, tt.regs]), tt.ok.next a.ms a.mem ?_, ?_, ?_, ?_⟩
  · rw [a.regs, Regs.get_set_ne _ _ _ _ hc]
  · rw [a.rip, tt.pc, pc_next]; rfl
  · rw [a.regs, tt.regs, tt.mem]
  · rw [a.mem, tt.mem]

/-- A store of a register at RCX + `d`. -/
theorem To.store (tt : To link t j R M) (src : GPR) (d : Val) (hd : d.toNat + 8 ≤ 96) (len : Nat)
    (ok : listed vl j [stR .rcx src d len] = true) :
    ∃ u, Seg link t u 1 [⟨true, R.get .rcx + d, 8⟩] ∧
      To link u (j + len) R (M.writeSize .q (R.get .rcx + d) (R.get src)) := by
  have live := tt.ok.live
  have e := movStore_step t live src .rcx d len
  obtain ⟨u, a⟩ : ∃ w, Abs (stR .rcx src d len) t w t.regs (t.mem.writeSize .q (t.regs.get .rcx + d) (t.regs.get src)) :=
    ⟨_, Abs.of e rfl rfl rfl live⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text rfl rfl a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k.congr rfl (by simp [stR, accessOf_store, tt.regs]), tt.ok.store a.ms d hd _ a.mem (by rw [a.regs]), ?_,
    ?_, ?_⟩
  · rw [a.rip, tt.pc, pc_next]; rfl
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem, tt.regs]

/-- A store of an immediate at RCX + `d`. -/
theorem To.storeI (tt : To link t j R M) (d v : Val) (hd : d.toNat + 8 ≤ 96) (len : Nat)
    (ok : listed vl j [stI .rcx d v len] = true) :
    ∃ u, Seg link t u 1 [⟨true, R.get .rcx + d, 8⟩] ∧
      To link u (j + len) R (M.writeSize .q (R.get .rcx + d) v) := by
  have live := tt.ok.live
  have e := stImm_step t live .rcx d v len
  obtain ⟨u, a⟩ : ∃ w, Abs (stI .rcx d v len) t w t.regs (t.mem.writeSize .q (t.regs.get .rcx + d) v) :=
    ⟨_, Abs.of e rfl rfl rfl live⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text rfl rfl a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k.congr rfl (by simp [stI, accessOf_stImm, tt.regs]), tt.ok.store a.ms d hd _ a.mem (by rw [a.regs]), ?_,
    ?_, ?_⟩
  · rw [a.rip, tt.pc, pc_next]; rfl
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem, tt.regs]

/-- An instruction that writes one scratch register (not RCX) with value `v`, with accesses `Acc`. -/
theorem To.reg (tt : To link t j R M) (i : Instr) (ok : listed vl j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (Acc : List DataAccess) (acc : accessOf i t = Acc) (dst : GPR) (v : Val)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rcx)
    (regs : (X86.step i t).regs = t.regs.set dst v) (mem : (X86.step i t).mem = t.mem)
    (rip : (X86.step i t).rip = t.rip + BitVec.ofNat 64 i.len) (ms : (X86.step i t).ms = none) :
    ∃ u, Seg link t u 1 Acc ∧ To link u (j + i.len) (R.set dst v) M := by
  have live := tt.ok.live
  obtain ⟨u, a⟩ : ∃ w, Abs i t w (t.regs.set dst v) t.mem := ⟨_, Abs.of rfl regs mem rip ms⟩
  have vs := set_saved t.regs dst v hd
  have k := Seg.abs j ok tt.pc live tt.ok.text r c a vs.1 vs.2
  refine ⟨u, k.congr rfl acc, tt.ok.next a.ms a.mem ?_, ?_, ?_, ?_⟩
  · rw [a.regs, Regs.get_set_ne _ _ _ _ hc]
  · rw [a.rip, tt.pc, pc_next]
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem]

/-- `To.reg` that also gives the flags. -/
theorem To.regF (tt : To link t j R M) (i : Instr) (ok : listed vl j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (Acc : List DataAccess) (acc : accessOf i t = Acc) (dst : GPR) (v : Val)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rcx)
    (regs : (X86.step i t).regs = t.regs.set dst v) (mem : (X86.step i t).mem = t.mem)
    (rip : (X86.step i t).rip = t.rip + BitVec.ofNat 64 i.len) (ms : (X86.step i t).ms = none) (F : Flags)
    (fl : (X86.step i t).flags = F) :
    ∃ u, Seg link t u 1 Acc ∧ To link u (j + i.len) (R.set dst v) M ∧ u.flags = F := by
  have live := tt.ok.live
  obtain ⟨u, a⟩ : ∃ w, Abs i t w (t.regs.set dst v) t.mem := ⟨_, Abs.of rfl regs mem rip ms⟩
  have vs := set_saved t.regs dst v hd
  have k := Seg.abs j ok tt.pc live tt.ok.text r c a vs.1 vs.2
  refine ⟨u, k.congr rfl acc, ⟨tt.ok.next a.ms a.mem ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [a.regs, Regs.get_set_ne _ _ _ _ hc]
  · rw [a.rip, tt.pc, pc_next]
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem]
  · rw [← a.step, fl]

/-- An instruction that writes only the flags (and draws oracle bits), with accesses `acc`. -/
theorem To.flag (tt : To link t j R M) (i : Instr) (ok : listed vl j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (F : Flags) (O : Oracle)
    (st : X86.step i t = {t with rip := t.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O}) :
    ∃ u, Seg link t u 1 (accessOf i t) ∧ To link u (j + i.len) R M ∧ u.flags = F := by
  have live := tt.ok.live
  obtain ⟨u, a⟩ : ∃ w, Abs i t w t.regs t.mem := ⟨_, Abs.of st rfl rfl rfl live⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text r c a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k, ⟨tt.ok.next a.ms a.mem (by rw [a.regs]), ?_, by rw [a.regs, tt.regs], by rw [a.mem, tt.mem]⟩, ?_⟩
  · rw [a.rip, tt.pc, pc_next]
  · rw [← a.step, st]

theorem To.taken (tt : To link t j R M) (c : Cc) (d : Val) (len : Nat) (ok : listed vl j [jc c d len] = true)
    (T : Nat) (hT : T < 386)
    (target : BitVec.ofNat 64 (vl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (vl.offset + T))
    (holds : c.eval t.flags = true) :
    ∃ u, Seg link t u 1 [] ∧ To link u T R M :=
  ⟨_, Seg.taken tt.ok.valid j c d len ok T hT target tt.pc tt.ok.live tt.ok.text holds, tt.jump⟩

theorem To.fall (tt : To link t j R M) (c : Cc) (d : Val) (len : Nat) (ok : listed vl j [jc c d len] = true)
    (holds : c.eval t.flags = false) :
    ∃ u, Seg link t u 1 [] ∧ To link u (j + len) R M :=
  ⟨_, Seg.fall j c d len ok tt.pc tt.ok.live tt.ok.text holds, tt.jump⟩

theorem To.jmp (tt : To link t j R M) (d : Val) (len : Nat) (ok : listed vl j [jm d len] = true)
    (T : Nat) (hT : T < 386)
    (target : BitVec.ofNat 64 (vl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (vl.offset + T)) :
    ∃ u, Seg link t u 1 [] ∧ To link u T R M :=
  ⟨_, Seg.jmp tt.ok.valid j d len ok T hT target tt.pc tt.ok.live tt.ok.text, tt.jump⟩

/-- `cmp $imm, %r` then a conditional jump: the flags of `r − imm`. -/
theorem To.cmpImm (tt : To link t j R M) (g : GPR) (v : Val) (ok : listed vl j [cmpI g v] = true) :
    ∃ u, Seg link t u 1 [] ∧ To link u (j + 4) R M ∧ u.flags = Flags.sub .q (R.get g) v t.flags := by
  obtain ⟨u, k, tu, f⟩ := tt.flag (cmpI g v) ok rfl rfl _ _ (cmpRegImm_step t tt.ok.live g v 4)
  exact ⟨u, k.congr rfl (by simp [cmpI, accessOf_binRegImm]), tu, by rw [f, tt.regs]⟩

/-- `test %r, %r`. -/
theorem To.test (tt : To link t j R M) (g : GPR) (ok : listed vl j [testR g] = true) :
    ∃ u, Seg link t u 1 [] ∧ To link u (j + 3) R M ∧ u.flags.zf = decide (R.get g = 0) := by
  obtain ⟨u, k, tu, f⟩ := tt.flag (testR g) ok rfl rfl _ _ (testRR_step t tt.ok.live g 3)
  exact ⟨u, k.congr rfl (by simp [testR, accessOf_binRegReg]), tu, by rw [f, logic_zf, tt.regs]⟩

end Kit

/-- The common start of label 30: load the element's `ssz_size`, test it. -/
theorem at30_head {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 256) :
    ∃ t, Seg link s t 2 [⟨false, s.regs.get .rdx + 0x18, 8⟩] ∧
      To link t 263 (s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdx + 0x18))) s.mem ∧
      t.flags.zf = decide (s.mem.readSize .q (s.regs.get .rdx + 0x18) = 0) := by
  have live := ok.live
  obtain ⟨s1, a1⟩ : ∃ t, Abs (ld .rax .rdx 0x18 4) s t (s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdx + 0x18))) s.mem :=
    ⟨_, Abs.of (movLoad_step s live .rax .rdx 0x18 4) rfl rfl rfl live⟩
  have v1 := set_saved s.regs .rax (s.mem.readSize .q (s.regs.get .rdx + 0x18)) (by simp)
  have o1 : Ok link s1 := ok.next a1.ms a1.mem (by rw [a1.regs]; simp [Regs.get_set_ne])
  have q1 : s1.rip = pcAt link 260 := by rw [a1.rip, pc, pc_next]; rfl
  have e2 := testRR_step s1 a1.ms .rax 3
  obtain ⟨s2, a2⟩ : ∃ t, Abs (testR .rax) s1 t s1.regs s1.mem := ⟨_, Abs.of e2 rfl rfl rfl a1.ms⟩
  have o2 : Ok link s2 := o1.next a2.ms a2.mem (by rw [a2.regs])
  have q2 : s2.rip = pcAt link 263 := by rw [a2.rip, q1, pc_next]; rfl
  have k1 := Seg.abs 256 l256 pc live ok.text rfl rfl a1 v1.1 v1.2
  have k2 := Seg.abs 260 l260 q1 o1.live o1.text rfl rfl a2 (keep_saved _).1 (keep_saved _).2
  refine ⟨s2, ?_, ⟨o2, q2, by rw [a2.regs, a1.regs], by rw [a2.mem, a1.mem]⟩, ?_⟩
  · have := k1.trans k2
    simpa [ld, testR, accessOf_load, accessOf_binRegReg] using this
  · rw [← a2.step, testR, e2, logic_zf, a1.regs, Regs.get_set_same]

/-- Label 30, `ssz_size` 0: on tt label 35. -/
theorem at30_var {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 256)
    (hz : s.mem.readSize .q (s.regs.get .rdx + 0x18) = 0) :
    ∃ t, Seg link s t 3 [⟨false, s.regs.get .rdx + 0x18, 8⟩] ∧ To link t 306 (s.regs.set .rax 0) s.mem := by
  obtain ⟨t, k, tt, zf⟩ := at30_head ok pc
  rw [hz] at tt zf
  have j := Seg.taken tt.ok.valid 263 .e 0x29 2 l263 306 (by decide) (by decide) tt.pc tt.ok.live tt.ok.text
    (by simp [Cc.eval, zf])
  exact ⟨_, (k.trans j).congr rfl (by simp), tt.jump⟩

/-- Label 30, `ssz_size` not 0, kind above `Boolean`: on tt label 32. -/
theorem at30_fixed {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 256) (es : Val)
    (hes : s.mem.readSize .q (s.regs.get .rdx + 0x18) = es) (hnz : es ≠ 0)
    (hk : 2 < (s.mem.readSize .q (s.regs.get .rdx + 0)).toNat) :
    ∃ t, Seg link s t 5 [⟨false, s.regs.get .rdx + 0x18, 8⟩, ⟨false, s.regs.get .rdx + 0, 8⟩] ∧
      To link t 277 (s.regs.set .rax es) s.mem := by
  obtain ⟨t, k, tt, zf⟩ := at30_head ok pc
  rw [hes] at tt zf
  have j := Seg.fall 263 .e 0x29 2 l263 tt.pc tt.ok.live tt.ok.text (by show t.flags.zf = false; rw [zf]; exact decide_eq_false hnz)
  have to1 : To link {t with rip := pcAt link 265} 265 (s.regs.set .rax es) s.mem := tt.jump
  generalize u1e : ({t with rip := pcAt link (263 + 2)} : Cpu) = u1 at j
  have hu1 : u1 = {t with rip := pcAt link 265} := u1e.symm
  rw [← hu1] at to1
  have e3 := cmpMI_step u1 to1.ok.live .rdx 2 4
  obtain ⟨u2, a3⟩ : ∃ w, Abs (cmpMI .rdx 2) u1 w u1.regs u1.mem := ⟨_, Abs.of e3 rfl rfl rfl to1.ok.live⟩
  have k3 := Seg.abs 265 l265 to1.pc to1.ok.live to1.ok.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2
  have o3 : Ok link u2 := to1.ok.next a3.ms a3.mem (by rw [a3.regs])
  have q3 : u2.rip = pcAt link 269 := by rw [a3.rip, to1.pc, pc_next]; rfl
  have fl : Cc.a.eval u2.flags = true := by
    rw [← a3.step, cmpMI, e3, a_sub, to1.mem, to1.regs, Regs.get_set_ne _ _ _ _ (by decide)]
    simpa using hk
  have j4 := Seg.taken o3.valid 269 .a 6 2 l269 277 (by decide) (by decide) q3 o3.live o3.text fl
  refine ⟨_, ((k.trans j).trans (k3.trans j4)).congr rfl ?_, ⟨o3.next o3.live rfl rfl, rfl, ?_, ?_⟩⟩
  · simp only [cmpMI, accessOf_cmpMI, to1.regs, List.nil_append, List.cons_append, List.append_nil]
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
  · show u2.regs = _; rw [a3.regs, to1.regs]
  · show u2.mem = _; rw [a3.mem, to1.mem]

/-- Label 30, `ssz_size` not 0, kind at most `Boolean`: `count × ssz_size` packed bytes, on tt label 50. -/
theorem at30_packed {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 256) (es : Val)
    (hes : s.mem.readSize .q (s.regs.get .rdx + 0x18) = es) (hnz : es ≠ 0)
    (hk : (s.mem.readSize .q (s.regs.get .rdx + 0)).toNat ≤ 2) :
    ∃ t, Seg link s t 7 [⟨false, s.regs.get .rdx + 0x18, 8⟩, ⟨false, s.regs.get .rdx + 0, 8⟩] ∧
      To link t 356 (s.regs.set .rax (es * s.regs.get .r10)) s.mem := by
  obtain ⟨t, k, tt, zf⟩ := at30_head ok pc
  rw [hes] at tt zf
  have j := Seg.fall 263 .e 0x29 2 l263 tt.pc tt.ok.live tt.ok.text (by show t.flags.zf = false; rw [zf]; exact decide_eq_false hnz)
  have to1 : To link {t with rip := pcAt link 265} 265 (s.regs.set .rax es) s.mem := tt.jump
  generalize u1e : ({t with rip := pcAt link (263 + 2)} : Cpu) = u1 at j
  have hu1 : u1 = {t with rip := pcAt link 265} := u1e.symm
  rw [← hu1] at to1
  have e3 := cmpMI_step u1 to1.ok.live .rdx 2 4
  obtain ⟨u2, a3⟩ : ∃ w, Abs (cmpMI .rdx 2) u1 w u1.regs u1.mem := ⟨_, Abs.of e3 rfl rfl rfl to1.ok.live⟩
  have k3 := Seg.abs 265 l265 to1.pc to1.ok.live to1.ok.text rfl rfl a3 (keep_saved _).1 (keep_saved _).2
  have o3 : Ok link u2 := to1.ok.next a3.ms a3.mem (by rw [a3.regs])
  have q3 : u2.rip = pcAt link 269 := by rw [a3.rip, to1.pc, pc_next]; rfl
  have fl : Cc.a.eval u2.flags = false := by
    rw [← a3.step, cmpMI, e3, a_sub, to1.mem, to1.regs, Regs.get_set_ne _ _ _ _ (by decide)]
    simpa using hk
  have j4 := Seg.fall 269 .a 6 2 l269 q3 o3.live o3.text fl
  generalize u3e : ({u2 with rip := pcAt link (269 + 2)} : Cpu) = u3 at j4
  have o4 : Ok link u3 := by rw [← u3e]; exact o3.next o3.live rfl rfl
  have q4 : u3.rip = pcAt link 271 := by rw [← u3e]
  have r4 : u3.regs = s.regs.set .rax es := by rw [← u3e]; show u2.regs = _; rw [a3.regs, to1.regs]
  have m4 : u3.mem = s.mem := by rw [← u3e]; show u2.mem = _; rw [a3.mem, to1.mem]
  obtain ⟨l5, m5, p5, ms5⟩ := imul2_facts u3 o4.live .rax .r10 4
  obtain ⟨u4, a5⟩ : ∃ w, Abs (imul2 .rax .r10) u3 w (u3.regs.set .rax (u3.regs.get .rax * u3.regs.get .r10)) u3.mem :=
    ⟨_, Abs.of rfl l5 m5 p5 ms5⟩
  have v5 := set_saved u3.regs .rax (u3.regs.get .rax * u3.regs.get .r10) (by simp)
  have k5 := Seg.abs 271 l271 q4 o4.live o4.text rfl rfl a5 v5.1 v5.2
  have o5 : Ok link u4 := o4.next a5.ms a5.mem (by rw [a5.regs]; simp [Regs.get_set_ne])
  have q5 : u4.rip = pcAt link 275 := by rw [a5.rip, q4, pc_next]; rfl
  have j6 := Seg.jmp o5.valid 275 0x4f 2 l275 356 (by decide) (by decide) q5 o5.live o5.text
  refine ⟨_, ((k.trans j).trans ((k3.trans j4).trans (k5.trans j6))).congr rfl ?_,
    ⟨o5.next o5.live rfl rfl, rfl, ?_, ?_⟩⟩
  · simp only [cmpMI, imul2, accessOf_cmpMI, accessOf_imulr, to1.regs, List.nil_append, List.cons_append, List.append_nil]
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
  · show u4.regs = _
    rw [a5.regs, r4]; simp [Regs.get_set_ne]
  · show u4.mem = _; rw [a5.mem, m4]

end Ssz.X86_64.ssz_value_level
