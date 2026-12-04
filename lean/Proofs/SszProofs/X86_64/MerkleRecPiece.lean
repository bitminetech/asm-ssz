import SszProofs.X86_64.LocalCall
import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame
import SszProofs.X86_64.Access

/-! Pieces of a run, shared by `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root`.

A piece (`Piece`) from `s` to `t` with `n` instructions is balanced in calls and returns,
keeps the stack within `N` bytes below the end of the return slot, touches only data bytes
that `Al` allows by direction, and calls only names that `C` allows. The routine `r` is
a parameter: `one_run` and `block_piece` turn listed instructions of `r` into pieces. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- The address of offset `j` of routine `r`. -/
def pcOf (r : Routine) (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (r.offset + j)

theorem pcOf_next (r : Routine) (link : Link) (j len : Nat) : pcOf r link j + BitVec.ofNat 64 len = pcOf r link (j + len) := by
  unfold pcOf; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pcOf_jump (r : Routine) (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (r.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (r.offset + t)) :
    pcOf r link j + BitVec.ofNat 64 len + d = pcOf r link t := by
  unfold pcOf; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pcOf_canonical (r : Routine) (member : r ∈ routines) (link : Link) (valid : link.Valid) (t : Nat)
    (ht : t < r.bytes.size) : canonical (pcOf r link t) = true :=
  valid.canonicalText _ (by have := routines_end r member; omega)

/-- One listed instruction of `r`. -/
theorem one_run (r : Routine) (member : r ∈ routines) (link : Link) (j : Nat) (i : Instr) (ok : listed r j [i] = true)
    (s : Cpu) (pc : s.rip = pcOf r link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  have small := routines_end r member
  have ts : textSize < 2 ^ 64 := by decide
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text r member j pc (by omega) (routineAt_member member j (by omega))
    (by rw [instrAt_plain link r j plain]; exact dec) fits (.nil _)

/-- A listed instruction is what the linked machine fetches. -/
theorem fetch_listed (r : Routine) (member : r ∈ routines) (link : Link) (j : Nat) (i : Instr)
    (ok : listed r j [i] = true) (s : Cpu) (pc : s.rip = pcOf r link j) (live : s.ms = none)
    (text : TextLoaded link s.mem) : fetchLinked link s = some i := by
  cases one_run r member link j i ok s pc live text with
  | step _ fetched _ => exact fetched

/-- A piece of a run. -/
structure Piece (e : Env) (N : Nat) (Al : Bool → Address → Prop) (C : String → Prop) (s t : Cpu)
    (tr : List (Val × Instr)) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest
  depth : ∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N
  safe : ∀ w p, p ∈ dataBytes e w (observe s (tr.map Prod.snd)) → Al w p
  calls : ∀ c ∈ Machine.calls e.link (observe s (tr.map Prod.snd)), C c

section
variable {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}

theorem Piece.nil (s : Cpu) : Piece e N Al C s s [] 0 :=
  ⟨.nil s, rfl, fun _ _ => rfl, by simp [observe], by simp [observe, dataBytes, accessList],
    by simp [observe, Machine.calls]⟩

theorem Piece.append {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat}
    (p : Piece e N Al C s t tr n) (q : Piece e N Al C t u tr' n') : Piece e N Al C s u (tr ++ tr') (n + n') := by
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
    (p : Piece e N Al C s t tr n) (ht : t = t') (hn : n = n') : Piece e N Al C s t' tr n' := ht ▸ hn ▸ p

/-- A piece under a larger depth bound, weaker allowed bytes and weaker callees. -/
theorem Piece.weaken {N' : Nat} {Al' : Bool → Address → Prop} {C' : String → Prop} {s t : Cpu}
    {tr : List (Val × Instr)} {n : Nat} (p : Piece e N Al C s t tr n) (hN : N ≤ N')
    (hA : ∀ w q, Al w q → Al' w q) (hC : ∀ c, C c → C' c) : Piece e N' Al' C' s t tr n :=
  ⟨p.run, p.len, p.closes, fun x hx => Nat.le_trans (p.depth x hx) hN, fun w q hq => hA w q (p.safe w q hq),
    fun c hc => hC c (p.calls c hc)⟩

end

/-- Every byte of every access is a stack byte, a code byte, or allowed by direction. -/
def SafeAcc (e : Env) (Al : Bool → Address → Prop) (A : List DataAccess) : Prop :=
  ∀ acc ∈ A, ∀ j < acc.bytes, stack e (acc.address + BitVec.ofNat 64 j) ∨
    code e.link (acc.address + BitVec.ofNat 64 j) ∨ Al acc.write (acc.address + BitVec.ofNat 64 j)

theorem safeAcc_nil (e : Env) (Al : Bool → Address → Prop) : SafeAcc e Al [] := by intro acc h; simp at h

theorem safeAcc_append {e : Env} {Al : Bool → Address → Prop} {A B : List DataAccess}
    (ha : SafeAcc e Al A) (hb : SafeAcc e Al B) : SafeAcc e Al (A ++ B) := by
  intro acc h
  rcases List.mem_append.mp h with h | h
  · exact ha acc h
  · exact hb acc h

theorem safe_of_acc {e : Env} {Al : Bool → Address → Prop} {obs : List (Cpu × Instr)}
    (h : SafeAcc e Al (accessList obs)) : ∀ w p, p ∈ dataBytes e w obs → Al w p := by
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

/-- A listed straight block of `r` with no call and no return is a piece. -/
theorem block_piece {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}
    (r : Routine) (member : r ∈ routines) (j : Nat) (blk : List Instr) (ok : listed r j blk = true)
    (s : Cpu) (pc : s.rip = pcOf r e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e Al (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N) :
    ∃ tr, Piece e N Al C s (runBlock blk s) tr blk.length := by
  have small := routines_end r member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link r member blk j s
    (blockOk_of_straight e.link r (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc straight)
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

/-- One listed instruction of `r` with no call and no return is a piece. -/
theorem one_piece {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}
    (r : Routine) (member : r ∈ routines) (j : Nat) (i : Instr) (ok : listed r j [i] = true) (s : Cpu)
    (pc : s.rip = pcOf r e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (hr : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (safe : SafeAcc e Al (accessOf i s))
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s (X86.step i s) [(s.rip, i)] 1 := by
  have cn : Machine.calls e.link (observe s ([(s.rip, i)].map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact c
  refine ⟨one_run r member e.link j i ok s pc live text, rfl, fun d rest => closes_cons_plain d _ i rest hr c, ?_, ?_,
    by rw [cn]; simp⟩
  · intro x hx; simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact dep
  · apply safe_of_acc; simpa [observe, accessList] using safe

end Ssz.X86_64.MerkleRec
