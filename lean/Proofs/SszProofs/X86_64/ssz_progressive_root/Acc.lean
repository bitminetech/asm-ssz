import SszProofs.X86_64.ssz_progressive_root.Frame

/-! Pieces with their exact access lists (`AP`): a `SPiece` whose own data accesses are the list `A`
and which calls nothing. The local parts of `ssz_progressive_root` have access lists that are functions
of the entry RSP, the arguments and the frame, so two runs have the same ones (`SameObs.of_access`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- A piece with the exact access list `A` and no call. -/
def AP (e : Env) (m : Bytes) (a : Args) (N : Nat) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat)
    (A : List DataAccess) : Prop :=
  SPiece e m a N s t tr n ∧ accessList (observe s (tr.map Prod.snd)) = A ∧
    Machine.calls e.link (observe s (tr.map Prod.snd)) = []

section
variable {e : Env} {m : Bytes} {a : Args} {N : Nat}

theorem AP.piece {s t : Cpu} {tr : List (Val × Instr)} {n : Nat} {A : List DataAccess}
    (p : AP e m a N s t tr n A) : SPiece e m a N s t tr n := p.1

theorem AP.append {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat} {A A' : List DataAccess}
    (p : AP e m a N s t tr n A) (q : AP e m a N t u tr' n' A') :
    AP e m a N s u (tr ++ tr') (n + n') (A ++ A') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.1.run]
  refine ⟨p.1.append q.1, ?_, ?_⟩
  · rw [obs, accessList_append, p.2.1, q.2.1]
  · rw [obs, calls_append, p.2.2, q.2.2]; rfl

theorem AP.congr {s t : Cpu} {tr : List (Val × Instr)} {n : Nat} {A A' : List DataAccess}
    (p : AP e m a N s t tr n A) (h : A = A') : AP e m a N s t tr n A' := h ▸ p

theorem AP.congrN {s t t' : Cpu} {tr : List (Val × Instr)} {n n' : Nat} {A : List DataAccess}
    (p : AP e m a N s t tr n A) (ht : t = t') (hn : n = n') : AP e m a N s t' tr n' A := ht ▸ hn ▸ p

/-- A listed straight block with no call and no return, with the access list of the block. -/
theorem block_ap (j : Nat) (blk : List Instr) (ok : listed pr j blk = true)
    (s : Cpu) (pc : s.rip = pcOf pr e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N) :
    ∃ tr, AP e m a N s (runBlock blk s) tr blk.length (accessList (observe s blk)) := by
  have small := routines_end pr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link pr member blk j s
    (blockOk_of_straight e.link pr (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc straight)
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  have cn : Machine.calls e.link (observe s (tr.map Prod.snd)) = [] := by
    apply MerkleRec.calls_none
    intro x hx
    rw [eq] at hx
    apply (plain x.2 _).2
    rw [← MerkleRec.observe_instr blk s]
    exact List.mem_map_of_mem hx
  refine ⟨tr, ⟨run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl,
    by rw [eq]; exact dep, by rw [eq]; exact safe_of_acc safe, by rw [cn]; simp⟩, by rw [eq], cn⟩

/-- A one instruction piece without access, call or return. -/
theorem one_ap (j : Nat) (i : Instr) (ok : listed pr j [i] = true) (s : Cpu)
    (pc : s.rip = pcOf pr e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (hr : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (acc : accessOf i s = [])
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    AP e m a N s (X86.step i s) [(s.rip, i)] 1 [] := by
  have p := one_piece (N := N) (Al := Allowed m a) (C := CallOk) pr member j i ok s pc live text hr c
    (by rw [acc]; exact safeAcc_nil _ _) dep
  refine ⟨p, ?_, ?_⟩
  · simp [observe, accessList, acc]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact c

theorem jcc_ap (j t : Nat) (c : Cc) (d : Val) (ok : listed pr j [jcc c d] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 2 + d = pcAt e.link t) (ht : t < 0xd7) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    AP e m a N s {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + 2)}
      [(s.rip, jcc c d)] 1 [] := by
  have p := one_ap (m := m) (a := a) (N := N) j (jcc c d) ok s pc live text rfl rfl
    (by simp [jcc, accessOf_jcc]) dep
  have st' : X86.step (jcc c d) s =
      {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + 2)} := by
    cases hc : c.eval s.flags
    · rw [jcc, jcc_not s live c d 2 hc, pc, pcOf_next]; rfl
    · rw [jcc, jcc_taken s live c d 2 hc (by rw [pc, tgt]; exact pr_canonical e.link valid t ht), pc, tgt]; rfl
  rw [st'] at p; exact p

theorem jmp_ap (j t : Nat) (d : Val) (ok : listed pr j [jmp d] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 2 + d = pcAt e.link t) (ht : t < 0xd7) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    AP e m a N s {s with rip := pcAt e.link t} [(s.rip, jmp d)] 1 [] := by
  have p := one_ap (m := m) (a := a) (N := N) j (jmp d) ok s pc live text rfl rfl
    (by simp [jmp, accessOf_jmp]) dep
  have st' : X86.step (jmp d) s = {s with rip := pcAt e.link t} := by
    rw [jmp, jmp_step s live d 2 (by rw [pc, tgt]; exact pr_canonical e.link valid t ht), pc, tgt]
  rw [st'] at p; exact p

end

end Ssz.X86_64.ssz_progressive_root
