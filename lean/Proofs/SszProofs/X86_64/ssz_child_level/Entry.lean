import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.LocalCall
import SszReference.Contract.ssz_child_level
import SszProofs.X86_64.ssz_hash_pair.Entry

/-! The x86-64 machine of `ssz_child_level` and what an admissible entry gives:
argument registers, the 104-byte stack region `[R - 96, R + 8)` (R the entry RSP),
and pieces of a run (`Piece`): a run with its balance, its stack depth, its data bytes
inside the footprint, and its calls. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel
open Crypto.ARM64.Imported (DataAccess)

def args (a : Args) : List Nat := [a.ctx, a.level, a.index, a.child]

/-- The x86-64 machine of `ssz_child_level`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine cl args (spec.stackBound .x86_64) readable writable

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.ChildLevel.entry m a
  adm : Admissible cl (args a) (readable m a) (writable m a) e m
  bound : e.bound = 104

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.level := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.index := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = nv a.child := h.adm.argValues 3 (by simp [args])

theorem room : 96 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; omega

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) : stack e p ↔ (e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat - 96 := by
    unfold stackLow
    rw [h.bound, BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show (8 : Val).toNat = 8 from rfl]
    omega
  unfold stack
  rw [h.bound, delta_toNat, low]
  have := p.isLt
  omega

theorem rsp_sub (k : Nat) (hk : k ≤ 96) : e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

theorem stack_not_code (p : Val) (hp : (e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p ((h.stack_iff p).mpr hp)).1

/-- An 8-byte store inside the stack region is apart from the code. -/
theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 96 ≤ A) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega)

end Setup

/-! ## Pieces of a run -/

/-- A piece of a run from `s` to `t` with `n` instructions: balanced in calls and
returns, at most 104 bytes of stack below the end of the return slot, every data
byte in the footprint, and only `ssz_value_level` called. -/
structure Piece (e : Env) (m : Bytes) (a : Args) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest
  depth : ∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104
  safe : ∀ w p, p ∈ dataBytes e w (observe s (tr.map Prod.snd)) → Allowed m a w p
  calls : ∀ c ∈ Machine.calls e.link (observe s (tr.map Prod.snd)), c = "ssz_value_level"

theorem Piece.nil (e : Env) (m : Bytes) (a : Args) (s : Cpu) : Piece e m a s s [] 0 :=
  ⟨.nil s, rfl, fun _ _ => rfl, by simp [observe], by simp [observe, dataBytes, accessList],
    by simp [observe, Machine.calls]⟩

theorem Piece.append {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat}
    (p : Piece e m a s t tr n) (q : Piece e m a t u tr' n') : Piece e m a s u (tr ++ tr') (n + n') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.run]
  refine ⟨p.run.append q.run, by rw [List.length_append, p.len, q.len], ?_, ?_, ?_, ?_⟩
  · intro d rest; rw [List.append_assoc, p.closes, q.closes]
  · intro x hx; rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.depth x hx
    · exact q.depth x hx
  · intro w x hx; rw [obs, dataBytes_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.safe w x hx
    · exact q.safe w x hx
  · intro c hc; rw [obs, calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact p.calls c hc
    · exact q.calls c hc

theorem Piece.congr {e : Env} {m : Bytes} {a : Args} {s t t' : Cpu} {tr : List (Val × Instr)} {n n' : Nat}
    (p : Piece e m a s t tr n) (ht : t = t') (hn : n = n') : Piece e m a s t' tr n' := ht ▸ hn ▸ p

/-- Every byte of every access is a stack byte, a code byte, or allowed by direction. -/
def SafeAcc (e : Env) (m : Bytes) (a : Args) (A : List DataAccess) : Prop :=
  ∀ acc ∈ A, ∀ j < acc.bytes, stack e (acc.address + BitVec.ofNat 64 j) ∨
    code e.link (acc.address + BitVec.ofNat 64 j) ∨ Allowed m a acc.write (acc.address + BitVec.ofNat 64 j)

theorem safe_of_acc {e : Env} {m : Bytes} {a : Args} {obs : List (Cpu × Instr)}
    (h : SafeAcc e m a (accessList obs)) : ∀ w p, p ∈ dataBytes e w obs → Allowed m a w p := by
  intro w p hp
  obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
  rcases h acc ha j hj with s | c | ok
  · exact absurd s ns
  · exact absurd c nc
  · rw [hw] at ok; exact ok

theorem calls_none (link : Link) (obs : List (Cpu × Instr)) (h : ∀ x ∈ obs, isCall x.2 = false) :
    Machine.calls link obs = [] := by
  unfold Machine.calls
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have := h x hx
  obtain ⟨s, ⟨op, len⟩⟩ := x
  cases op <;> simp_all [callName, isCall]

theorem observe_instr : ∀ (blk : List Instr) (s : Cpu), (observe s blk).map Prod.snd = blk
  | [], _ => rfl
  | i :: rest, s => by simp [observe, observe_instr rest]

/-- A listed straight block with no call and no return is a piece. -/
theorem block_piece (e : Env) (m : Bytes) (a : Args) (j : Nat) (blk : List Instr) (ok : listed cl j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e m a (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) :
    ∃ tr, Piece e m a s (runBlock blk s) tr blk.length := by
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
  refine ⟨tr, run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl,
    by rw [eq]; exact dep, by rw [eq]; exact safe_of_acc safe, by rw [cn]; simp⟩

/-- One listed instruction with no call and no return is a piece. -/
theorem one_piece (e : Env) (m : Bytes) (a : Args) (j : Nat) (i : Instr) (ok : listed cl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (safe : SafeAcc e m a (accessOf i s))
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) :
    Piece e m a s (X86.step i s) [(s.rip, i)] 1 := by
  have cn : Machine.calls e.link (observe s ([(s.rip, i)].map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact c
  refine ⟨one_run e.link j i ok s pc live text, rfl, fun d rest => closes_cons_plain d _ i rest r c, ?_, ?_,
    by rw [cn]; simp⟩
  · intro x hx; simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact dep
  · apply safe_of_acc; simpa [observe, accessList] using safe

theorem safeAcc_nil (e : Env) (m : Bytes) (a : Args) : SafeAcc e m a [] := by intro acc h; simp at h

end Ssz.X86_64.ssz_child_level
