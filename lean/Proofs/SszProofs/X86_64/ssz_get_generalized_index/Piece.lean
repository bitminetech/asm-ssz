import SszProofs.X86_64.ssz_get_generalized_index.Entry
import SszProofs.X86_64.ShaRun

/-! A piece of a run: a run of the linked machine from `s` to `t` with its data
accesses `A` and its length `n`, with no `call` and no `ret`, and within the stack
bound. Pieces compose by `++`. `Com` is what every state of the loop keeps: the
frame, the memory outside the locals, and the registers the loop never writes. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

structure Piece (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (A : List DataAccess) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  acc : accessList (observe s (tr.map Prod.snd)) = A
  len : tr.length = n
  plain : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false
  depth : ∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 96

theorem Piece.nil (e : Env) (s : Cpu) : Piece e s s [] [] 0 :=
  ⟨.nil s, rfl, rfl, by simp, by simp [observe]⟩

theorem Piece.append {e : Env} {s t u : Cpu} {tr tr' : List (Val × Instr)} {A A' : List DataAccess} {n n' : Nat}
    (p : Piece e s t tr A n) (q : Piece e t u tr' A' n') : Piece e s u (tr ++ tr') (A ++ A') (n + n') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.run]
  refine ⟨p.run.append q.run, ?_, ?_, ?_, ?_⟩
  · rw [obs, accessList_append, p.acc, q.acc]
  · rw [List.length_append, p.len, q.len]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.plain x hx
    · exact q.plain x hx
  · intro x hx; rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.depth x hx
    · exact q.depth x hx

/-- Pieces with an existential trace compose. -/
theorem Piece.join {e : Env} {s t u : Cpu} {A A' : List DataAccess} {n n' : Nat}
    (p : ∃ tr, Piece e s t tr A n) (q : ∃ tr, Piece e t u tr A' n') : ∃ tr, Piece e s u tr (A ++ A') (n + n') := by
  obtain ⟨tr, p⟩ := p
  obtain ⟨tr', q⟩ := q
  exact ⟨_, p.append q⟩

/-- The loop's stack pointer: `R − 88`. -/
abbrev sp (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 88

/-- A listed straight block with no call and no return, at RSP `R − 88`, is a piece. -/
theorem block_piece (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (blk : List Instr)
    (ok : listed gi j blk = true) (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (rsp : ∀ x ∈ observe s blk, x.1.regs.get .rsp = nv (sp e)) :
    ∃ tr, Piece e s (runBlock blk s) tr (accessList (observe s blk)) blk.length := by
  obtain ⟨tr, run, eq⟩ := block_run e.link j blk ok s pc straight
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  refine ⟨tr, run, by rw [eq], by rw [← List.length_map (f := Prod.snd), eq], pl, ?_⟩
  intro x hx
  rw [eq] at hx
  rw [rsp x hx]
  have := (e.cpu.regs.get .rsp).isLt
  rw [show e.cpu.regs.get .rsp + 8 - nv (sp e) = nv 96 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, sp]
    rw [show (8 : Val).toNat = 8 from rfl]
    omega]
  rw [nv_toNat (by decide)]

/-- One listed jump at RSP `R − 88`. -/
theorem jump_piece (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (i : Instr) (ok : listed gi j [i] = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (rsp : s.regs.get .rsp = nv (sp e)) :
    ∃ tr, Piece e s (X86.step i s) tr (accessOf i s) 1 := by
  refine ⟨_, one_run e.link j i ok s pc live text, by simp [observe, accessList], rfl, ?_, ?_⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨r, c⟩
  · intro x hx; simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rw [rsp]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show e.cpu.regs.get .rsp + 8 - nv (sp e) = nv 96 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, sp]
      rw [show (8 : Val).toNat = 8 from rfl]
      omega]
    rw [nv_toNat (by decide)]

/-- A conditional jump inside the routine. -/
theorem jcc_piece (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed gi j [jc c d len] = true) (T : Nat) (hT : T < 695)
    (target : BitVec.ofNat 64 (gi.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (rsp : s.regs.get .rsp = nv (sp e)) (valid : e.link.Valid) :
    ∃ tr, Piece e s {s with rip := if c.eval s.flags then pcAt e.link T else pcAt e.link (j + len)} tr [] 1 := by
  obtain ⟨tr, p⟩ := jump_piece e room j (jc c d len) ok s pc live text rfl rfl rsp
  have eq : X86.step (jc c d len) s = {s with rip := if c.eval s.flags then pcAt e.link T else pcAt e.link (j + len)} := by
    cases hc : c.eval s.flags
    · rw [jc, jcc_not s live c d len hc, pc, pc_next]; simp
    · have tgt := pc_jump e.link j len T d target
      rw [jc, jcc_taken s live c d len hc (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]; simp
  rw [eq] at p
  simp only [jc, acc_jcc] at p
  exact ⟨tr, p⟩

/-- An unconditional jump inside the routine. -/
theorem jmp_piece (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (d : Val) (len : Nat)
    (ok : listed gi j [jm d len] = true) (T : Nat) (hT : T < 695)
    (target : BitVec.ofNat 64 (gi.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (rsp : s.regs.get .rsp = nv (sp e)) (valid : e.link.Valid) :
    ∃ tr, Piece e s {s with rip := pcAt e.link T} tr [] 1 := by
  obtain ⟨tr, p⟩ := jump_piece e room j (jm d len) ok s pc live text rfl rfl rsp
  have tgt := pc_jump e.link j len T d target
  rw [jm, jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt] at p
  simp only [acc_jmp] at p
  exact ⟨tr, p⟩

theorem listed_pair (j : Nat) (i i2 : Instr) (h : listed gi j [i, i2] = true) :
    listed gi j [i] = true ∧ listed gi (j + i.len) [i2] = true := by
  simp only [listed, Bool.and_true, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2⟩

/-- An instruction that sets only the flags (and draws oracle bits), then a conditional jump. -/
theorem flag_jump (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (valid : e.link.Valid) (j : Nat) (i : Instr)
    (c : Cc) (d : Val) (len : Nat) (ok : listed gi j [i, jc c d len] = true) (T : Nat) (hT : T < 695)
    (target : BitVec.ofNat 64 (gi.offset + (j + i.len)) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (rsp : s.regs.get .rsp = nv (sp e)) (r : Crypto.X86_64.isReturn i = false) (cl : isCall i = false)
    (F : Flags) (O : Oracle) (eq : X86.step i s = {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O}) :
    ∃ tr, Piece e s {s with
      rip := if c.eval F then pcAt e.link T else pcAt e.link (j + i.len + len), flags := F, oracle := O}
      tr (accessOf i s) 2 := by
  obtain ⟨ok1, ok2⟩ := listed_pair j i _ ok
  obtain ⟨tr1, p1⟩ := jump_piece e room j i ok1 s pc live text r cl rsp
  rw [eq] at p1
  obtain ⟨tr2, p2⟩ := jcc_piece e room (j + i.len) c d len ok2 T hT target
    {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O}
    (by simp [pc, pc_next]) live text rsp valid
  have := p1.append p2
  simp only [List.append_nil] at this
  exact ⟨_, this⟩

/-! ## What the loop keeps -/

/-- The frame and the registers the loop does not change, at step number `k`. -/
structure Com (e : Env) (m : Bytes) (a : Args) (k : Nat) (s : Cpu) : Prop where
  live : s.ms = none
  rsp : s.regs.get .rsp = nv (sp e)
  keep : Keep e s.mem
  slot : s.mem.readSize .q (nv (sp e)) = nv a.gindex
  rbx : s.regs.get .rbx = nv (cnt m a)
  rbp : s.regs.get .rbp = nv k
  r15 : s.regs.get .r15 = nv (stepsBase m a)
  r12 : s.regs.get .r12 = nv (nodesBase m a)
  r13 : s.regs.get .r13 = nv (fieldsBase m a)

/-- The registers `Com` names. -/
def comRegs : List GPR := [.rsp, .rbx, .rbp, .r15, .r12, .r13]

theorem Com.frame {e : Env} {m : Bytes} {a : Args} {k : Nat} {s t : Cpu} (c : Com e m a k s) (live : t.ms = none)
    (regs : ∀ g ∈ comRegs, t.regs.get g = s.regs.get g) (mem : t.mem = s.mem) : Com e m a k t := by
  simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at regs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := regs
  exact ⟨live, h1 ▸ c.rsp, mem ▸ c.keep, mem ▸ c.slot, h2 ▸ c.rbx, h3 ▸ c.rbp, h4 ▸ c.r15, h5 ▸ c.r12, h6 ▸ c.r13⟩

theorem Com.store {e : Env} {m : Bytes} {a : Args} {k : Nat} {s t : Cpu} (h : Setup e m a) (c : Com e m a k s)
    (live : t.ms = none) (regs : ∀ g ∈ comRegs, t.regs.get g = s.regs.get g) (off : Nat) (ho : 8 ≤ off ∧ off ≤ 32)
    (v : Val) (mem : t.mem = s.mem.writeSize .q (nv (sp e + off)) v) : Com e m a k t := by
  have r := h.room
  have c' := c.frame (t := {s with regs := t.regs}) c.live (fun g hg => by simp [regs g hg]) rfl
  refine ⟨live, ?_, ?_, ?_, c'.rbx, c'.rbp, c'.r15, c'.r12, c'.r13⟩
  · exact c'.rsp
  · rw [mem]; exact h.keep_store c.keep _ (by simp only [sp]; omega) (by simp only [sp]; omega) v
  · rw [mem, ← c.slot]
    apply load_congr
    intro j hj
    have := (e.cpu.regs.get .rsp).isLt
    rw [show nv (sp e) + BitVec.ofNat 64 j = nv (sp e + j) by unfold nv; rw [BitVec.ofNat_add]]
    exact store_nat_outside _ _ (by simp only [sp]; omega) _ _ (by rw [nv_toNat (by simp only [sp]; omega)]; omega)

theorem Com.text {e : Env} {m : Bytes} {a : Args} {k : Nat} {s : Cpu} (h : Setup e m a) (c : Com e m a k s) :
    TextLoaded e.link s.mem := h.keep_text c.keep

/-- A store to a loop local is apart from the code. -/
theorem local_apart {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) (off : Nat) (ho : off ≤ 32) :
    TextApart e.link (nv (sp e + off)) :=
  h.textApart_stack _ (by simp only [sp]; omega) (by have := h.room; simp only [sp]; omega)

/-- The stack address `R − 88 + off` as the loop forms it from RSP. -/
theorem sp_add (e : Env) (off : Nat) : nv (sp e) + BitVec.ofNat 64 off = nv (sp e + off) := by
  unfold nv; rw [BitVec.ofNat_add]

end Ssz.X86_64.ssz_get_generalized_index

namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine

/-- One listed instruction, its result state kept abstract. -/
theorem one_step (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (i : Instr) (ok : listed gi j [i] = true)
    (u : Cpu) (pc : u.rip = pcAt e.link j) (live : u.ms = none) (text : TextLoaded e.link u.mem)
    (rsp : u.regs.get .rsp = nv (sp e)) (r : Crypto.X86_64.isReturn i = false) (cl : isCall i = false)
    (R : Regs) (M : Mem) (hregs : (X86.step i u).regs = R) (hmem : (X86.step i u).mem = M)
    (hrip : (X86.step i u).rip = u.rip + BitVec.ofNat 64 i.len) (hms : (X86.step i u).ms = none) :
    ∃ tr u1, Piece e u u1 tr (accessOf i u) 1 ∧ u1.regs = R ∧ u1.mem = M ∧ u1.rip = pcAt e.link (j + i.len) ∧
      u1.ms = none := by
  obtain ⟨tr, p⟩ := jump_piece e room j i ok u pc live text r cl rsp
  exact ⟨tr, _, p, hregs, hmem, by rw [hrip, pc, pc_next], hms⟩

/-- `flag_jump` with the result state kept abstract. -/
theorem flag_jump' (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (valid : e.link.Valid) (j : Nat) (i : Instr)
    (c : Cc) (d : Val) (len : Nat) (ok : listed gi j [i, jc c d len] = true) (T : Nat) (hT : T < 695)
    (target : BitVec.ofNat 64 (gi.offset + (j + i.len)) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + T))
    (u : Cpu) (pc : u.rip = pcAt e.link j) (live : u.ms = none) (text : TextLoaded e.link u.mem)
    (rsp : u.regs.get .rsp = nv (sp e)) (r : Crypto.X86_64.isReturn i = false) (cl : isCall i = false)
    (F : Flags) (O : Oracle) (eq : X86.step i u = {u with rip := u.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O}) :
    ∃ tr t, Piece e u t tr (accessOf i u) 2 ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if c.eval F then pcAt e.link T else pcAt e.link (j + i.len + len)) := by
  obtain ⟨tr, p⟩ := flag_jump e room valid j i c d len ok T hT target u pc live text rsp r cl F O eq
  exact ⟨tr, _, p, rfl, rfl, live, rfl⟩

/-- `jmp_piece` with the result state kept abstract. -/
theorem jmp' (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (valid : e.link.Valid) (j : Nat) (d : Val) (len : Nat)
    (ok : listed gi j [jm d len] = true) (T : Nat) (hT : T < 695)
    (target : BitVec.ofNat 64 (gi.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + T))
    (u : Cpu) (pc : u.rip = pcAt e.link j) (live : u.ms = none) (text : TextLoaded e.link u.mem)
    (rsp : u.regs.get .rsp = nv (sp e)) :
    ∃ tr t, Piece e u t tr [] 1 ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧ t.rip = pcAt e.link T := by
  obtain ⟨tr, p⟩ := jmp_piece e room j d len ok T hT target u pc live text rsp valid
  exact ⟨tr, _, p, rfl, rfl, live, rfl⟩

end Ssz.X86_64.ssz_get_generalized_index
