import SszProofs.X86_64.ssz_encode_value.Ins
import SszProofs.X86_64.ssz_encode_value.Copy
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.Exec
import SszReference.Contract.ssz_encode_value
import SszProofs.Reference.CallSiteMeasure

/-! The x86-64 machines of `ssz_encode_value` and what an admissible entry gives.

- `machine`: the contract's machine, stack bound 12 × 144 bytes.
- `machineL`: the machine of the induction, stack bound 144 × `lv` (the builder's
  `levels` of the node); `specL` the contract with that stack bound.
- `Setup`: an entry of `machineL`.
- `Piece`: a part of a run: balanced, within the stack bound, every data byte in the
  footprint, and only `ssz_encode_value` called.
- `PathOk` and `path_piece`: a path of listed instructions (offset, instruction) with
  no call and no return, checked state by state, is a piece. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue
open Crypto.ARM64.Imported (DataAccess)

def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x

/-- The builder's `levels` of the node: the nesting depth of its type. -/
def lv (m : Bytes) (a : Args) : Nat := Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) (nodeIndex m a)

/-- The stack bound of the induction: one 144-byte frame per level. -/
def boundL (m : Bytes) (a : Args) : Nat := 144 * lv m a

/-- The contract with the stack bound of the induction. -/
def specL : Ssz.Contract.Spec Args := {spec with stackBound := fun _ m a => boundL m a}

/-- The x86-64 machine of `ssz_encode_value`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine ev args (spec.stackBound .x86_64) readable writable

/-- The machine of the induction. -/
def machineL : Ssz.Contract.Machine Args :=
  Machine.machine ev args boundL readable writable

/-- An entry of the induction machine that meets the contract. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.EncodeValue.entry m a
  adm : Admissible ev (args a) (readable m a) (writable m a) e m
  bound : e.bound = boundL m a
  one : 1 ≤ lv m a

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

/-! ## Pieces of a run -/

/-- A piece of a run from `s` to `t` with `n` instructions. -/
structure Piece (e : Env) (m : Bytes) (a : Args) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest
  depth : ∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound
  safe : ∀ w p, p ∈ dataBytes e w (observe s (tr.map Prod.snd)) → Allowed m a w p
  calls : ∀ c ∈ Machine.calls e.link (observe s (tr.map Prod.snd)), c = "ssz_encode_value"

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Piece.nil (s : Cpu) : Piece e m a s s [] 0 :=
  ⟨.nil s, rfl, fun _ _ => rfl, by simp [observe], by simp [observe, dataBytes, accessList],
    by simp [observe, Machine.calls]⟩

theorem Piece.append {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat}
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

theorem Piece.congr {s t t' : Cpu} {tr : List (Val × Instr)} {n n' : Nat}
    (p : Piece e m a s t tr n) (ht : t = t') (hn : n = n') : Piece e m a s t' tr n' := ht ▸ hn ▸ p

/-- Every byte of every access is a stack byte, a code byte, or allowed by direction. -/
def SafeAcc (e : Env) (m : Bytes) (a : Args) (A : List DataAccess) : Prop :=
  ∀ acc ∈ A, ∀ j < acc.bytes, stack e (acc.address + BitVec.ofNat 64 j) ∨
    code e.link (acc.address + BitVec.ofNat 64 j) ∨ Allowed m a acc.write (acc.address + BitVec.ofNat 64 j)

theorem safe_of_acc {obs : List (Cpu × Instr)}
    (h : SafeAcc e m a (accessList obs)) : ∀ w p, p ∈ dataBytes e w obs → Allowed m a w p := by
  intro w p hp
  obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
  rcases h acc ha j hj with s | c | ok
  · exact absurd s ns
  · exact absurd c nc
  · rw [hw] at ok; exact ok

theorem safeAcc_nil : SafeAcc e m a [] := by intro acc h; simp at h

theorem safeAcc_cons {x : DataAccess} {A : List DataAccess}
    (hx : ∀ j < x.bytes, stack e (x.address + BitVec.ofNat 64 j) ∨ code e.link (x.address + BitVec.ofNat 64 j) ∨
      Allowed m a x.write (x.address + BitVec.ofNat 64 j)) (hA : SafeAcc e m a A) : SafeAcc e m a (x :: A) := by
  intro acc h
  rcases List.mem_cons.mp h with rfl | h
  · exact hx
  · exact hA acc h

theorem calls_none (link : Link) (obs : List (Cpu × Instr)) (h : ∀ x ∈ obs, isCall x.2 = false) :
    Machine.calls link obs = [] := by
  unfold Machine.calls
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have := h x hx
  obtain ⟨s, ⟨op, len⟩⟩ := x
  cases op <;> simp_all [callName, isCall]

/-- One listed instruction with no call and no return is a piece. -/
theorem one_piece (j : Nat) (i : Instr) (ok : listed ev j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (safe : SafeAcc e m a (accessOf i s))
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) :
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

theorem observe_instr : ∀ (blk : List Instr) (s : Cpu), (observe s blk).map Prod.snd = blk
  | [], _ => rfl
  | i :: rest, s => by simp [observe, observe_instr rest]

/-- A listed straight block gives a piece with the listed instruction sequence. -/
theorem block_piece_instrs (j : Nat) (blk : List Instr) (ok : listed ev j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e m a (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound) :
    ∃ tr, Piece e m a s (runBlock blk s) tr blk.length ∧ tr.map Prod.snd = blk := by
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link ev member blk j s
    (blockOk_of_straight e.link ev located small blk j s ok pc straight)
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  have cn : Machine.calls e.link (observe s (tr.map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    rw [eq] at hx
    apply (plain x.2 _).2
    rw [← observe_instr blk s]
    exact List.mem_map_of_mem hx
  refine ⟨tr, ⟨run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl,
    by rw [eq]; exact dep, by rw [eq]; exact safe_of_acc safe, by rw [cn]; simp⟩, eq⟩

/-- A listed straight block with no call and no return is a piece. -/
theorem block_piece (j : Nat) (blk : List Instr) (ok : listed ev j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e m a (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound) :
    ∃ tr, Piece e m a s (runBlock blk s) tr blk.length := by
  obtain ⟨tr, piece, _⟩ := block_piece_instrs j blk ok s pc straight plain safe dep
  exact ⟨tr, piece⟩

/-! ## Paths -/

/-- A path of (offset, instruction) pairs from `s`: each state is live with the text
loaded, at the pair's offset, with safe accesses and within the stack bound, and no
instruction is a call or a return. -/
def PathOk (e : Env) (m : Bytes) (a : Args) : List (Nat × Instr) → Cpu → Prop
  | [], _ => True
  | (j, i) :: rest, s => s.ms = none ∧ TextLoaded e.link s.mem ∧ s.rip = pcAt e.link j ∧
      SafeAcc e m a (accessOf i s) ∧ (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound ∧
      Crypto.X86_64.isReturn i = false ∧ isCall i = false ∧ PathOk e m a rest (X86.step i s)

/-- The state after a path. -/
def runPath : List (Nat × Instr) → Cpu → Cpu
  | [], s => s
  | (_, i) :: rest, s => runPath rest (X86.step i s)

/-- Every pair of the path is listed. -/
def pathListed (p : List (Nat × Instr)) : Bool := p.all fun x => listed ev x.1 [x.2]

theorem path_piece_instrs (p : List (Nat × Instr)) : ∀ (s : Cpu), pathListed p = true → PathOk e m a p s →
    ∃ tr, Piece e m a s (runPath p s) tr p.length ∧ tr.map Prod.snd = p.map Prod.snd := by
  induction p with
  | nil => intro s _ _; exact ⟨[], Piece.nil s, rfl⟩
  | cons x rest ih =>
    obtain ⟨j, i⟩ := x
    intro s ok hp
    obtain ⟨live, text, pc, safe, dep, r, c, rest_ok⟩ := hp
    simp only [pathListed, List.all_cons, Bool.and_eq_true] at ok
    have p1 := one_piece j i ok.1 s pc live text r c safe dep
    obtain ⟨tr, p2, trace⟩ := ih (X86.step i s) ok.2 rest_ok
    exact ⟨_, (p1.append p2).congr rfl (by simp only [List.length_cons]; omega), by simp [trace]⟩

theorem path_piece (p : List (Nat × Instr)) (s : Cpu) (ok : pathListed p = true) (path : PathOk e m a p s) :
    ∃ tr, Piece e m a s (runPath p s) tr p.length := by
  obtain ⟨tr, piece, _⟩ := path_piece_instrs p s ok path
  exact ⟨tr, piece⟩

theorem runPath_append : ∀ (p q : List (Nat × Instr)) (s : Cpu), runPath (p ++ q) s = runPath q (runPath p s)
  | [], _, _ => rfl
  | (_, i) :: rest, q, s => runPath_append rest q (X86.step i s)

end

/-! ## Entry facts -/

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.node := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.slot := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = nv a.cursor := h.adm.argValues 3 (by simp [args])

theorem bound144 : 144 ≤ e.bound := by rw [h.bound]; unfold boundL; have := h.one; omega

theorem lv_le : lv m a ≤ 12 := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem bound_le : e.bound ≤ 1728 := by rw [h.bound]; unfold boundL; have := h.lv_le; omega

theorem room : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 :=
  h.adm.stackFits

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat + 8 - e.bound := by
    unfold stackLow
    rw [BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show (8 : Val).toNat = 8 from rfl]
    have hb : e.bound % 2 ^ 64 = e.bound := Nat.mod_eq_of_lt (by have := h.bound_le; omega)
    rw [hb]
    by_cases c : (e.cpu.regs.get .rsp).toNat + 8 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt c]; omega
    · have : (e.cpu.regs.get .rsp).toNat + 8 = 2 ^ 64 := by omega
      have b1 := h.bound144
      rw [this, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  unfold Machine.stack
  rw [delta_toNat, low]
  have := p.isLt
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

theorem writable_not_code {p : Val} (hp : writable m a p) : ¬code e.link p :=
  h.adm.dataApart p hp

end Setup

end Ssz.X86_64.ssz_encode_value
