import SszProofs.X86_64.ssz_child_level.Equal

/-! Pieces of a run with their exact access list, calls and length (`PT`), for
`publicTrace`. A `PT` and a `Piece` from one state with one length have the same trace
and end state (`run_unique`), so the state facts of the `equal` proof carry over. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Contract.ChildLevel
open Crypto.ARM64.Imported (DataAccess)

/-- A run from `s` to `t` with `n` instructions, balanced in calls and returns, with the
access list `A` and the callee names `C`. -/
structure PT (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat) (A : List DataAccess) (C : List String) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  bal : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest
  acc : accessList (observe s (tr.map Prod.snd)) = A
  calls : Machine.calls e.link (observe s (tr.map Prod.snd)) = C

theorem PT.nil (e : Env) (s : Cpu) : PT e s s [] 0 [] [] :=
  ⟨.nil s, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem PT.append {e : Env} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat} {A A' : List DataAccess}
    {C C' : List String} (p : PT e s t tr n A C) (q : PT e t u tr' n' A' C') :
    PT e s u (tr ++ tr') (n + n') (A ++ A') (C ++ C') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.run]
  refine ⟨p.run.append q.run, by rw [List.length_append, p.len, q.len], ?_, ?_, ?_⟩
  · intro d rest; rw [List.append_assoc, p.bal, q.bal]
  · rw [obs, accessList_append, p.acc, q.acc]
  · rw [obs, calls_append, p.calls, q.calls]

theorem PT.congr {e : Env} {s t t' : Cpu} {tr : List (Val × Instr)} {n n' : Nat} {A A' : List DataAccess}
    {C C' : List String} (p : PT e s t tr n A C) (ht : t = t') (hn : n = n') (hA : A = A') (hC : C = C') :
    PT e s t' tr n' A' C' := by
  subst ht hn hA hC; exact p

/-- Two runs of one length from one state are the same run. -/
theorem run_unique {link : Link} {s a b : Cpu} {x y : List (Val × Instr)}
    (l : Ssz.X86_64.Run link s x a) (r : Ssz.X86_64.Run link s y b) (h : x.length = y.length) : x = y ∧ a = b := by
  rcases Run.prefix l r with ⟨z, rfl, rz⟩ | ⟨z, rfl, rz⟩
  · have hz : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at h; omega)
    subst hz; cases rz; simp
  · have hz : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at h; omega)
    subst hz; cases rz; simp

theorem PA.toPT {e : Env} {m : Bytes} {a : Args} {s t : Cpu} {tr : List (Val × Instr)} {n : Nat}
    {A : List DataAccess} (p : PA e m a s t tr n A) : PT e s t tr n A [] :=
  ⟨p.piece.run, p.piece.len, p.piece.closes, p.acc, p.calls⟩

/-- A `Piece` and a `PT` of one length from one state end in one state. -/
theorem PT.same {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n : Nat}
    {A : List DataAccess} {C : List String} (p : Piece e m a s t tr n) (q : PT e s u tr' n A C) :
    PT e s t tr n A C := by
  obtain ⟨rfl, rfl⟩ := run_unique p.run q.run (by rw [p.len, q.len])
  exact q

/-- A listed straight block with no call and no return. -/
theorem block_pt (e : Env) (j : Nat) (blk : List Instr) (ok : listed cl j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false) :
    ∃ tr, PT e s (runBlock blk s) tr blk.length (accessList (observe s blk)) [] := by
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link cl member blk j s
    (blockOk_of_straight e.link cl located small blk j s ok pc straight)
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  refine ⟨tr, run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl,
    by rw [eq], ?_⟩
  apply calls_none
  intro x hx
  rw [eq] at hx
  apply (plain x.2 _).2
  rw [← observe_instr blk s]
  exact List.mem_map_of_mem hx

/-- One listed instruction with no call and no return. -/
theorem one_pt (e : Env) (j : Nat) (i : Instr) (ok : listed cl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) :
    PT e s (X86.step i s) [(s.rip, i)] 1 (accessOf i s) [] := by
  refine ⟨one_run e.link j i ok s pc live text, rfl, fun d rest => closes_cons_plain d _ i rest r c,
    by simp [observe, accessList], ?_⟩
  apply calls_none
  intro x hx
  simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact c

theorem jcc_pt_taken (e : Env) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true) (T : Nat) (hT : T < 306)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = true) (valid : e.link.Valid) :
    PT e s {s with rip := pcAt e.link T} [(s.rip, jc c d len)] 1 [] [] := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link T} := by
    rw [jc, jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_pt e j (jc c d len) ok s pc live text rfl rfl
  rw [st] at p
  exact p.congr rfl rfl (by simp [jc, accessOf_jcc]) rfl

theorem jcc_pt_fall (e : Env) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = false) :
    PT e s {s with rip := pcAt e.link (j + len)} [(s.rip, jc c d len)] 1 [] [] := by
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link (j + len)} := by
    rw [jc, jcc_not s live c d len holds, pc, pc_next]
  have p := one_pt e j (jc c d len) ok s pc live text rfl rfl
  rw [st] at p
  exact p.congr rfl rfl (by simp [jc, accessOf_jcc]) rfl

theorem jmp_pt (e : Env) (j : Nat) (d : Val) (len : Nat)
    (ok : listed cl j [jm d len] = true) (T : Nat) (hT : T < 306)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (valid : e.link.Valid) :
    PT e s {s with rip := pcAt e.link T} [(s.rip, jm d len)] 1 [] [] := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jm d len) s = {s with rip := pcAt e.link T} := by
    rw [jm, jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_pt e j (jm d len) ok s pc live text rfl rfl
  rw [st] at p
  exact p.congr rfl rfl (by simp [jm, accessOf_jmp]) rfl

end Ssz.X86_64.ssz_child_level
