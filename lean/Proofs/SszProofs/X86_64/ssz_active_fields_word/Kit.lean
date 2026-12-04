import SszProofs.X86_64.ssz_active_fields_word.Fin

/-! The routine facts `Ok` of `ssz_active_fields_word`, the end state `To` of a block, and
one-instruction kits over them. RDX (`out`) is never written: every store is at RDX + `d`. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_value_level (logic_zf)

/-- A one-byte store at `a` whose byte is not a text byte. -/
def TextApart1 (link : Link) (a : Val) : Prop :=
  ∀ p : Val, (p - link.base).toNat < textSize → 1 ≤ (p - a).toNat

theorem textLoaded_storeB {link : Link} {m : Mem} {a v : Val} (apart : TextApart1 link a)
    (h : TextLoaded link m) : TextLoaded link (m.writeSize .b a v) := by
  intro r member j hj
  have e : (m.writeSize .b a v).read (link.base + BitVec.ofNat 64 (r.offset + j)) =
      m.read (link.base + BitVec.ofNat 64 (r.offset + j)) :=
    writeN_read_outside m a v _ 1 (apart _ (text_delta member hj))
  rw [e]; exact h r member j hj

/-- The facts every state of the routine keeps: live, the text loaded, a valid placement,
and the 32 bytes from RDX apart from the text (as 8-byte stores and as byte stores). -/
structure Ok (link : Link) (s : Cpu) : Prop where
  live : s.ms = none
  text : TextLoaded link s.mem
  valid : link.Valid
  tx8 : ∀ d : Val, d.toNat + 8 ≤ 32 → TextApart link (s.regs.get .rdx + d)
  tx1 : ∀ d : Val, d.toNat < 32 → TextApart1 link (s.regs.get .rdx + d)

theorem Ok.next {link : Link} {s t : Cpu} (h : Ok link s) (live : t.ms = none) (mem : t.mem = s.mem)
    (rdx : t.regs.get .rdx = s.regs.get .rdx) : Ok link t :=
  ⟨live, mem ▸ h.text, h.valid, rdx ▸ h.tx8, rdx ▸ h.tx1⟩

theorem Ok.store {link : Link} {s t : Cpu} (h : Ok link s) (live : t.ms = none) (d : Val) (hd : d.toNat + 8 ≤ 32)
    (v : Val) (mem : t.mem = s.mem.writeSize .q (s.regs.get .rdx + d) v)
    (rdx : t.regs.get .rdx = s.regs.get .rdx) : Ok link t :=
  ⟨live, by rw [mem]; exact h.text.store (h.tx8 d hd), h.valid, rdx ▸ h.tx8, rdx ▸ h.tx1⟩

theorem Ok.storeB {link : Link} {s t : Cpu} (h : Ok link s) (live : t.ms = none) (d : Val) (hd : d.toNat < 32)
    (v : Val) (mem : t.mem = s.mem.writeSize .b (s.regs.get .rdx + d) v)
    (rdx : t.regs.get .rdx = s.regs.get .rdx) : Ok link t :=
  ⟨live, by rw [mem]; exact textLoaded_storeB (h.tx1 d hd) h.text, h.valid, rdx ▸ h.tx8, rdx ▸ h.tx1⟩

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
theorem To.load (tt : To link t j R M) (dst base : GPR) (d : Val) (len : Nat) (ok : listed af j [ld dst base d len] = true)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rdx) :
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

/-- A store of an immediate at RDX + `d`. -/
theorem To.storeI (tt : To link t j R M) (d v : Val) (hd : d.toNat + 8 ≤ 32) (len : Nat)
    (ok : listed af j [stI .rdx d v len] = true) :
    ∃ u, Seg link t u 1 [⟨true, R.get .rdx + d, 8⟩] ∧
      To link u (j + len) R (M.writeSize .q (R.get .rdx + d) v) := by
  have live := tt.ok.live
  have e := stImm_step t live .rdx d v len
  obtain ⟨u, a⟩ : ∃ w, Abs (stI .rdx d v len) t w t.regs (t.mem.writeSize .q (t.regs.get .rdx + d) v) :=
    ⟨_, Abs.of e rfl rfl rfl live⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text rfl rfl a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k.congr rfl (by simp [stI, accessOf_stImm, tt.regs]), tt.ok.store a.ms d hd _ a.mem (by rw [a.regs]), ?_,
    ?_, ?_⟩
  · rw [a.rip, tt.pc, pc_next]; rfl
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem, tt.regs]

/-- An instruction that writes one scratch register (not RDX) with value `v`, with accesses `Acc`. -/
theorem To.reg (tt : To link t j R M) (i : Instr) (ok : listed af j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (Acc : List DataAccess) (acc : accessOf i t = Acc) (dst : GPR) (v : Val)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rdx)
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
theorem To.regF (tt : To link t j R M) (i : Instr) (ok : listed af j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (Acc : List DataAccess) (acc : accessOf i t = Acc) (dst : GPR) (v : Val)
    (hd : dst ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) (hc : dst ≠ .rdx)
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
theorem To.flag (tt : To link t j R M) (i : Instr) (ok : listed af j [i] = true) (r : Crypto.X86_64.isReturn i = false)
    (c : isCall i = false) (F : Flags) (O : Oracle)
    (st : X86.step i t = {t with rip := t.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O}) :
    ∃ u, Seg link t u 1 (accessOf i t) ∧ To link u (j + i.len) R M ∧ u.flags = F := by
  have live := tt.ok.live
  obtain ⟨u, a⟩ : ∃ w, Abs i t w t.regs t.mem := ⟨_, Abs.of st rfl rfl rfl live⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text r c a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k, ⟨tt.ok.next a.ms a.mem (by rw [a.regs]), ?_, by rw [a.regs, tt.regs], by rw [a.mem, tt.mem]⟩, ?_⟩
  · rw [a.rip, tt.pc, pc_next]
  · rw [← a.step, st]

/-- The byte `or` of R10 into the byte at RDX + R9 (the index is below 32). -/
theorem To.orByte (tt : To link t j R M) (ok : listed af j [orB .rdx .r9 .r10] = true) (hd : (R.get .r9).toNat < 32) :
    ∃ u, Seg link t u 1 [⟨false, R.get .rdx + R.get .r9, 1⟩, ⟨true, R.get .rdx + R.get .r9, 1⟩] ∧
      To link u (j + 4) R (M.writeSize .b (R.get .rdx + R.get .r9)
        ((M.readSize .b (R.get .rdx + R.get .r9) ||| R.get .r10 &&& Size.b.mask) &&& Size.b.mask)) := by
  have live := tt.ok.live
  have e := orB_facts t live .rdx .r9 .r10 4
  obtain ⟨u, a⟩ : ∃ w, Abs (orB .rdx .r9 .r10) t w t.regs
      (t.mem.writeSize .b (t.regs.get .rdx + t.regs.get .r9)
        ((t.mem.readSize .b (t.regs.get .rdx + t.regs.get .r9) ||| t.regs.get .r10 &&& Size.b.mask) &&& Size.b.mask)) :=
    ⟨_, Abs.of rfl e.1 e.2.1 e.2.2.1 e.2.2.2⟩
  have k := Seg.abs j ok tt.pc live tt.ok.text rfl rfl a (keep_saved _).1 (keep_saved _).2
  refine ⟨u, k.congr rfl (by
      rw [orB]
      simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes,
        show Scale.s1.toVal = 1 from rfl, tt.regs]),
    tt.ok.storeB a.ms (t.regs.get .r9) (by rw [tt.regs]; exact hd) _ a.mem (by rw [a.regs]), ?_, ?_, ?_⟩
  · rw [a.rip, tt.pc, pc_next]; rfl
  · rw [a.regs, tt.regs]
  · rw [a.mem, tt.mem, tt.regs]

theorem To.taken (tt : To link t j R M) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true)
    (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T))
    (holds : c.eval t.flags = true) :
    ∃ u, Seg link t u 1 [] ∧ To link u T R M :=
  ⟨_, Seg.taken tt.ok.valid j c d len ok T hT target tt.pc tt.ok.live tt.ok.text holds, tt.jump⟩

theorem To.fall (tt : To link t j R M) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true)
    (holds : c.eval t.flags = false) :
    ∃ u, Seg link t u 1 [] ∧ To link u (j + len) R M :=
  ⟨_, Seg.fall j c d len ok tt.pc tt.ok.live tt.ok.text holds, tt.jump⟩

theorem To.jmp (tt : To link t j R M) (d : Val) (len : Nat) (ok : listed af j [jm d len] = true)
    (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T)) :
    ∃ u, Seg link t u 1 [] ∧ To link u T R M :=
  ⟨_, Seg.jmp tt.ok.valid j d len ok T hT target tt.pc tt.ok.live tt.ok.text, tt.jump⟩

/-- `test %r, %r`. -/
theorem To.test (tt : To link t j R M) (g : GPR) (ok : listed af j [testR g] = true) :
    ∃ u, Seg link t u 1 [] ∧ To link u (j + 3) R M ∧ u.flags.zf = decide (R.get g = 0) := by
  obtain ⟨u, k, tu, f⟩ := tt.flag (testR g) ok rfl rfl _ _ (testRR_step t tt.ok.live g 3)
  exact ⟨u, k.congr rfl (by simp [testR, accessOf_binRegReg]), tu, by rw [f, logic_zf, tt.regs]⟩

end Kit

end Ssz.X86_64.ssz_active_fields_word
