import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! Pieces with an exact access list (`XP`), for the local parts of the two-run proof of
`ssz_subtree_root`.

- `XP e m a N s t n A`: a piece from `s` to `t` with `n` instructions, access list `A` and no
  callee.
- `XP.append` composes them (`A ++ B`); `xp_block` (a listed straight block), `xp_one` (one
  instruction piece with its trace) build them.
- `Two.of_xp`: two `XP` of one length and one access list give `Two`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- A piece with the access list `A` and no callee. -/
def XP (e : Env) (m : Bytes) (a : Args) (N : Nat) (s t : Cpu) (n : Nat) (A : List DataAccess) : Prop :=
  ∃ tr, SPiece e m a N s t tr n ∧ accessList (observe s (tr.map Prod.snd)) = A ∧
    Machine.calls e.link (observe s (tr.map Prod.snd)) = []

section
variable {e : Env} {m : Bytes} {a : Args} {N : Nat}

theorem XP.append {s t u : Cpu} {n n' : Nat} {A B : List DataAccess} (p : XP e m a N s t n A)
    (q : XP e m a N t u n' B) : XP e m a N s u (n + n') (A ++ B) := by
  obtain ⟨x, P, ha, hc⟩ := p
  obtain ⟨y, Q, hb, hd⟩ := q
  refine ⟨_, P.append Q, ?_, ?_⟩
  · rw [List.map_append, observe_append, Run.final P.run, accessList_append, ha, hb]
  · rw [List.map_append, observe_append, Run.final P.run, calls_append, hc, hd]; rfl

theorem XP.congr {s t t' : Cpu} {n n' : Nat} {A A' : List DataAccess} (p : XP e m a N s t n A) (ht : t = t')
    (hn : n = n') (hA : A = A') : XP e m a N s t' n' A' := by
  subst ht hn hA; exact p

theorem XP.nil (s : Cpu) : XP e m a N s s 0 [] :=
  ⟨[], Piece.nil s, by simp [observe, accessList], by simp [observe, Machine.calls]⟩

/-- A one-instruction piece with its trace. -/
theorem xp_one {s t : Cpu} {i : Instr} (P : SPiece e m a N s t [(s.rip, i)] 1) (hc : isCall i = false) :
    XP e m a N s t 1 (accessOf i s) :=
  ⟨_, P, by simp [observe, accessList], by
    apply MerkleRec.calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hc⟩

/-- A listed straight block of `st` with no call and no return. -/
theorem xp_block (j : Nat) (blk : List Instr) (ok : listed st j blk = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessList (observe s blk)))
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N) :
    XP e m a N s (runBlock blk s) blk.length (accessList (observe s blk)) := by
  have small := routines_end st member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, run, eq⟩ := run_block_instrs e.link st member blk j s
    (blockOk_of_straight e.link st (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc straight)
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

end

/-- Two `XP` of one length and equal access lists. -/
theorem Two.of_xp {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} (E : SameEnv e₁ e₂) {s₁ t₁ s₂ t₂ : Cpu}
    {n : Nat} {A₁ A₂ : List DataAccess} (p₁ : XP e₁ m₁ a N₁ s₁ t₁ n A₁) (p₂ : XP e₂ m₂ a N₂ s₂ t₂ n A₂)
    (hA : A₁ = A₂) : Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ t₁ s₂ t₂ := by
  obtain ⟨x, P, ha, hc⟩ := p₁
  obtain ⟨y, Q, hb, hd⟩ := p₂
  exact ⟨x, y, n, P, Q, SameObs.of_access E (by rw [ha, hb, hA]) (by rw [hc, hd])⟩

/-- The frame slots of two runs are at the same addresses. -/
theorem fs_same {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (k : Nat) : fs e₂ k = fs e₁ k := by
  unfold fs; rw [E.rsp]

theorem accessOf_incM' (b : GPR) (d : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

/-- The first 80 `level` bytes of two states are equal. -/
def LvEq (a : Args) (u₁ u₂ : Cpu) : Prop := ∀ i < 80, u₁.mem.read (addr (a.level + i)) = u₂.mem.read (addr (a.level + i))

/-- The first 80 `level` bytes are kept from `u` to `v`. -/
def LvKeep (a : Args) (u v : Cpu) : Prop := ∀ i < 80, v.mem.read (addr (a.level + i)) = u.mem.read (addr (a.level + i))

theorem LvEq.keep {a : Args} {u₁ u₂ v₁ v₂ : Cpu} (q : LvEq a u₁ u₂) (k₁ : LvKeep a u₁ v₁) (k₂ : LvKeep a u₂ v₂) :
    LvEq a v₁ v₂ := fun i hi => by rw [k₁ i hi, k₂ i hi]; exact q i hi

theorem LvKeep.trans {a : Args} {u v w : Cpu} (p : LvKeep a u v) (q : LvKeep a v w) : LvKeep a u w :=
  fun i hi => (q i hi).trans (p i hi)

theorem LvKeep.of_mem {a : Args} {u v : Cpu} (hm : v.mem = u.mem) : LvKeep a u v := fun i _ => by rw [hm]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A part that keeps every byte off the stack keeps the level. -/
theorem lvKeep_off {u v : Cpu} (off : ∀ p, ¬stack e p → v.mem.read p = u.mem.read p) : LvKeep a u v :=
  fun i hi => off _ (h.readable_not_stack (h.within_level i (by omega)))

/-- A part that keeps every byte off the stack and outside the work area keeps the level. -/
theorem lvKeep_work {u v : Cpu}
    (off : ∀ p, ¬stack e p → ¬Within a.work (workSize m a.work) p → v.mem.read p = u.mem.read p) : LvKeep a u v :=
  fun i hi => by
    have lf := h.levelFits
    have wf := h.workFits
    have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
    unfold Apart levelSize at wl
    refine off _ (h.readable_not_stack (h.within_level i (by omega))) ?_
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega

/-- A part that keeps every byte off the `out` buffer keeps the level. -/
theorem lvKeep_out {u v : Cpu} (off : ∀ p, ¬Within a.out 32 p → v.mem.read p = u.mem.read p) : LvKeep a u v :=
  fun i hi => by
    have lf := h.levelFits
    have of := h.outFits
    have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold Apart levelSize at ol
    refine off _ ?_
    unfold Within; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
