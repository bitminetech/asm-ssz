import SszProofs.X86_64.ssz_active_fields_word.Steps
import SszProofs.X86_64.ShaRun

/-! A finished tail of `ssz_active_fields_word`: from a state `s` inside the routine, the run
reaches the `ret` with RSP unchanged throughout, calls nothing, and returns with RAX
zero. Tails compose backward over straight blocks and jumps. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- From `s` the run reaches its `ret`: `n` instructions, accesses `A`, final memory `M`. -/
def Fin (link : Link) (s : Cpu) (n : Nat) (A : List DataAccess) (M : Mem) : Prop :=
  ∃ tr f, Run link s tr f ∧ tr.length = n ∧ closes 0 tr = true ∧
    accessList (observe s (tr.map Prod.snd)) = A ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
    (∀ x ∈ tr, isCall x.2 = false) ∧
    f.mem = M ∧ f.rip = M.readSize .q (s.regs.get .rsp) ∧ f.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g ∈ calleeSaved, f.regs.get g = s.regs.get g) ∧ f.regs.get .rax = 0

theorem Fin.congr {link : Link} {s : Cpu} {n n' : Nat} {A A' : List DataAccess} {M : Mem}
    (h : Fin link s n A M) (hn : n = n') (hA : A = A') : Fin link s n' A' M := hn ▸ hA ▸ h

/-- One listed instruction with no call and no return, then a tail. -/
theorem Fin.cons {link : Link} {s : Cpu} {n : Nat} {A : List DataAccess} {M : Mem} (j : Nat) (i : Instr)
    (ok : listed af j [i] = true) (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false)
    (rsp : (X86.step i s).regs.get .rsp = s.regs.get .rsp)
    (saved : ∀ g ∈ calleeSaved, (X86.step i s).regs.get g = s.regs.get g)
    (h : Fin link (X86.step i s) n A M) : Fin link s (n + 1) (accessOf i s ++ A) M := by
  obtain ⟨tr, f, run, len, cl, acc, rs, nc, fm, fr, fsp, fs, fa⟩ := h
  refine ⟨(s.rip, i) :: tr, f, (one_run link j i ok s pc live text).append run, by simp [len], ?_, ?_, ?_, ?_,
    fm, by rw [fr, rsp], by rw [fsp, rsp], fun g hg => by rw [fs g hg, saved g hg], fa⟩
  · rw [closes_cons_plain 0 _ i tr r c]; exact cl
  · simp only [List.map_cons, observe, accessList, List.flatMap_cons] at acc ⊢
    rw [← acc]
  · intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · rw [rs x hx, rsp]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact c
    · exact nc x hx

/-- The `ret` at offset 94 with RAX zero. -/
theorem Fin.ret {link : Link} {s : Cpu} (pc : s.rip = pcAt link 94) (live : s.ms = none)
    (text : TextLoaded link s.mem) (can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (rax : s.regs.get .rax = 0) : Fin link s 1 [⟨false, s.regs.get .rsp, 8⟩] s.mem := by
  have run := one_run link 94 retI l94 s pc live text
  refine ⟨[(s.rip, retI)], X86.step retI s, run, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [observe, accessList, retI, accessOf_ret]
  · intro x hx; simp [observe] at hx; rw [hx]
  · intro x hx; simp at hx; rw [hx]; rfl
  · simp only [retI, ret_step s live 1 can]
  · simp only [retI, ret_step s live 1 can]
  · simp only [retI, ret_step s live 1 can]; simp
  · intro g hg
    have : g ≠ .rsp := by intro e; subst e; simp [calleeSaved] at hg
    simp only [retI, ret_step s live 1 can]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
  · simp only [retI, ret_step s live 1 can]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), rax]

/-- An unconditional jump inside the routine, then a tail at the target. -/
theorem Fin.jmp {link : Link} {s : Cpu} {n : Nat} {A : List DataAccess} {M : Mem} (valid : link.Valid)
    (j : Nat) (d : Val) (len : Nat) (ok : listed af j [jm d len] = true) (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T))
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem)
    (h : Fin link {s with rip := pcAt link T} n A M) : Fin link s (n + 1) A M := by
  have tgt := pc_jump link j len T d target
  have st : X86.step (jm d len) s = {s with rip := pcAt link T} := by
    rw [jm, jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical link valid T hT), pc, tgt]
  have := Fin.cons j (jm d len) ok pc live text rfl rfl (by rw [st]) (by intro g _; rw [st]) (by rw [st]; exact h)
  simpa [jm, accessOf_jmp] using this

/-- A conditional jump taken. -/
theorem Fin.taken {link : Link} {s : Cpu} {n : Nat} {A : List DataAccess} {M : Mem} (valid : link.Valid)
    (j : Nat) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true) (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T))
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) (holds : c.eval s.flags = true)
    (h : Fin link {s with rip := pcAt link T} n A M) : Fin link s (n + 1) A M := by
  have tgt := pc_jump link j len T d target
  have st : X86.step (jc c d len) s = {s with rip := pcAt link T} := by
    rw [jc, jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical link valid T hT), pc, tgt]
  have := Fin.cons j (jc c d len) ok pc live text rfl rfl (by rw [st]) (by intro g _; rw [st]) (by rw [st]; exact h)
  simpa [jc, accessOf_jcc] using this

/-- A conditional jump not taken. -/
theorem Fin.fall {link : Link} {s : Cpu} {n : Nat} {A : List DataAccess} {M : Mem}
    (j : Nat) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) (holds : c.eval s.flags = false)
    (h : Fin link {s with rip := pcAt link (j + len)} n A M) : Fin link s (n + 1) A M := by
  have st : X86.step (jc c d len) s = {s with rip := pcAt link (j + len)} := by
    rw [jc, jcc_not s live c d len holds, pc, pc_next]
  have := Fin.cons j (jc c d len) ok pc live text rfl rfl (by rw [st]) (by intro g _; rw [st]) (by rw [st]; exact h)
  simpa [jc, accessOf_jcc] using this

/-- Setting a register outside RSP and the callee-saved registers. -/
theorem set_saved (R : Regs) (r : GPR) (v : Val) (h : r ∈ [GPR.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) :
    (R.set r v).get .rsp = R.get .rsp ∧ ∀ g ∈ calleeSaved, (R.set r v).get g = R.get g := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  refine ⟨?_, fun g hg => ?_⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Regs.get_set_ne]
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Regs.get_set_ne]

/-- One step with its result kept abstract: the registers `R`, the memory `M`. -/
structure Abs (i : Instr) (s t : Cpu) (R : Regs) (M : Mem) : Prop where
  step : X86.step i s = t
  regs : t.regs = R
  mem : t.mem = M
  rip : t.rip = s.rip + BitVec.ofNat 64 i.len
  ms : t.ms = none

theorem Abs.of {i : Instr} {s : Cpu} {R : Regs} {M : Mem} {t : Cpu}
    (e : X86.step i s = t) (r : t.regs = R) (m : t.mem = M) (p : t.rip = s.rip + BitVec.ofNat 64 i.len)
    (live : t.ms = none) : Abs i s t R M := ⟨e, r, m, p, live⟩

/-- A step that keeps RSP and the callee-saved registers, then a tail. -/
theorem Fin.abs {link : Link} {s t : Cpu} {n : Nat} {A : List DataAccess} {M : Mem} {i : Instr} {R : Regs} {M' : Mem}
    (j : Nat) (ok : listed af j [i] = true) (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (a : Abs i s t R M')
    (rsp : R.get .rsp = s.regs.get .rsp) (saved : ∀ g ∈ calleeSaved, R.get g = s.regs.get g)
    (h : Fin link t n A M) : Fin link s (n + 1) (accessOf i s ++ A) M :=
  Fin.cons j i ok pc live text r c (by rw [a.step, a.regs]; exact rsp) (by rw [a.step, a.regs]; exact saved)
    (by rw [a.step]; exact h)

theorem keep_saved (R : Regs) : R.get .rsp = R.get .rsp ∧ ∀ g ∈ calleeSaved, R.get g = R.get g :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ## Segments: a run from `s` to `t` that any tail from `t` extends -/

def Seg (link : Link) (s t : Cpu) (k : Nat) (Acc : List DataAccess) : Prop :=
  ∀ n A M, Fin link t n A M → Fin link s (n + k) (Acc ++ A) M

theorem Seg.refl (link : Link) (s : Cpu) : Seg link s s 0 [] := fun _ _ _ h => h

theorem Seg.trans {link : Link} {s t u : Cpu} {k₁ k₂ : Nat} {A₁ A₂ : List DataAccess}
    (h₁ : Seg link s t k₁ A₁) (h₂ : Seg link t u k₂ A₂) : Seg link s u (k₁ + k₂) (A₁ ++ A₂) := by
  intro n A M h
  have := h₁ _ _ _ (h₂ n A M h)
  exact this.congr (by omega) (by simp)

theorem Seg.congr {link : Link} {s t : Cpu} {k k' : Nat} {A A' : List DataAccess}
    (h : Seg link s t k A) (hk : k = k') (hA : A = A') : Seg link s t k' A' := hk ▸ hA ▸ h

theorem Seg.fin {link : Link} {s t : Cpu} {k n : Nat} {Acc A : List DataAccess} {M : Mem}
    (h : Seg link s t k Acc) (f : Fin link t n A M) : Fin link s (n + k) (Acc ++ A) M := h n A M f

theorem Seg.abs {link : Link} {s t : Cpu} {i : Instr} {R : Regs} {M' : Mem}
    (j : Nat) (ok : listed af j [i] = true) (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (a : Abs i s t R M')
    (rsp : R.get .rsp = s.regs.get .rsp) (saved : ∀ g ∈ calleeSaved, R.get g = s.regs.get g) :
    Seg link s t 1 (accessOf i s) := fun _ _ _ h => Fin.abs j ok pc live text r c a rsp saved h

theorem Seg.jmp {link : Link} {s : Cpu} (valid : link.Valid)
    (j : Nat) (d : Val) (len : Nat) (ok : listed af j [jm d len] = true) (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T))
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Seg link s {s with rip := pcAt link T} 1 [] := fun _ _ _ h =>
  (Fin.jmp valid j d len ok T hT target pc live text h).congr rfl (by simp)

theorem Seg.taken {link : Link} {s : Cpu} (valid : link.Valid)
    (j : Nat) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true) (T : Nat) (hT : T < 95)
    (target : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + T))
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) (holds : c.eval s.flags = true) :
    Seg link s {s with rip := pcAt link T} 1 [] := fun _ _ _ h =>
  (Fin.taken valid j c d len ok T hT target pc live text holds h).congr rfl (by simp)

theorem Seg.fall {link : Link} {s : Cpu}
    (j : Nat) (c : Cc) (d : Val) (len : Nat) (ok : listed af j [jc c d len] = true)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) (holds : c.eval s.flags = false) :
    Seg link s {s with rip := pcAt link (j + len)} 1 [] := fun _ _ _ h =>
  (Fin.fall j c d len ok pc live text holds h).congr rfl (by simp)

end Ssz.X86_64.ssz_active_fields_word
