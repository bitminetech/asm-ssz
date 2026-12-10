import SszProofs.X86_64.ssz_child_level.Head

/-! A `Piece` that also has its exact access list and no calls (`PA`), for the positions path:
the pieces of the equal proof and of the public trace proof are then one proof. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Contract.ChildLevel
open Crypto.ARM64.Imported (DataAccess)

/-- The pops of LEAVE; `S` is the frame base. -/
def accPost (S : Val) : List DataAccess :=
  [⟨false, S + 0x28, 8⟩, ⟨false, S + 0x28 + 8, 8⟩, ⟨false, S + 0x28 + 16, 8⟩, ⟨false, S + 0x28 + 24, 8⟩,
    ⟨false, S + 0x28 + 32, 8⟩, ⟨false, S + 0x28 + 40, 8⟩]
structure PA (e : Env) (m : Bytes) (a : Args) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat)
    (A : List DataAccess) : Prop where
  piece : Piece e m a s t tr n
  acc : accessList (observe s (tr.map Prod.snd)) = A
  calls : Machine.calls e.link (observe s (tr.map Prod.snd)) = []

theorem PA.nil (e : Env) (m : Bytes) (a : Args) (s : Cpu) : PA e m a s s [] 0 [] :=
  ⟨Piece.nil e m a s, rfl, by simp [observe, Machine.calls]⟩

theorem PA.append {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat}
    {A A' : List DataAccess} (p : PA e m a s t tr n A) (q : PA e m a t u tr' n' A') :
    PA e m a s u (tr ++ tr') (n + n') (A ++ A') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.piece.run]
  refine ⟨p.piece.append q.piece, ?_, ?_⟩
  · rw [obs, accessList_append, p.acc, q.acc]
  · rw [obs, calls_append, p.calls, q.calls]; rfl

theorem PA.congr {e : Env} {m : Bytes} {a : Args} {s t t' : Cpu} {tr : List (Val × Instr)} {n n' : Nat}
    {A A' : List DataAccess} (p : PA e m a s t tr n A) (ht : t = t') (hn : n = n') (hA : A = A') :
    PA e m a s t' tr n' A' := by
  subst ht hn hA; exact p

theorem block_pa (e : Env) (m : Bytes) (a : Args) (j : Nat) (blk : List Instr) (ok : listed cl j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e m a (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) :
    ∃ tr, PA e m a s (runBlock blk s) tr blk.length (accessList (observe s blk)) := by
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link cl member blk j s
    (blockOk_of_straight e.link cl located small blk j s ok pc straight)
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  have cn : Machine.calls e.link (observe s (tr.map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    rw [eq] at hx
    apply (plain x.2 _).2
    rw [← observe_instr blk s]
    exact List.mem_map_of_mem hx
  exact ⟨tr, ⟨run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl,
    by rw [eq]; exact dep, by rw [eq]; exact safe_of_acc safe, by rw [cn]; simp⟩, by rw [eq], cn⟩

theorem one_pa (e : Env) (m : Bytes) (a : Args) (j : Nat) (i : Instr) (ok : listed cl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (safe : SafeAcc e m a (accessOf i s))
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) :
    PA e m a s (X86.step i s) [(s.rip, i)] 1 (accessOf i s) := by
  have cn : Machine.calls e.link (observe s ([(s.rip, i)].map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact c
  exact ⟨one_piece e m a j i ok s pc live text r c safe dep, by simp [observe, accessList], cn⟩

theorem jcc_pa_taken (e : Env) (m : Bytes) (a : Args) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true) (T : Nat) (hT : T < 306)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = true) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104)
    (valid : e.link.Valid) :
    PA e m a s {s with rip := pcAt e.link T} [(s.rip, jc c d len)] 1 [] := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link T} := by
    rw [jc, jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_pa e m a j (jc c d len) ok s pc live text rfl rfl (by simp [jc, accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p
  exact p.congr rfl rfl (by simp [jc, accessOf_jcc])

theorem jcc_pa_fall (e : Env) (m : Bytes) (a : Args) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = false) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) :
    PA e m a s {s with rip := pcAt e.link (j + len)} [(s.rip, jc c d len)] 1 [] := by
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link (j + len)} := by
    rw [jc, jcc_not s live c d len holds, pc, pc_next]
  have p := one_pa e m a j (jc c d len) ok s pc live text rfl rfl (by simp [jc, accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p
  exact p.congr rfl rfl (by simp [jc, accessOf_jcc])

theorem jmp_pa (e : Env) (m : Bytes) (a : Args) (j : Nat) (d : Val) (len : Nat)
    (ok : listed cl j [jm d len] = true) (T : Nat) (hT : T < 306)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) (valid : e.link.Valid) :
    PA e m a s {s with rip := pcAt e.link T} [(s.rip, jm d len)] 1 [] := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jm d len) s = {s with rip := pcAt e.link T} := by
    rw [jm, jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_pa e m a j (jm d len) ok s pc live text rfl rfl (by simp [jm, accessOf_jmp, safeAcc_nil]) dep
  rw [st] at p
  exact p.congr rfl rfl (by simp [jm, accessOf_jmp])

end Ssz.X86_64.ssz_child_level
