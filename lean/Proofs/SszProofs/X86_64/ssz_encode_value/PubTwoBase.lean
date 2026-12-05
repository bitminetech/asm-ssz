import SszProofs.X86_64.ssz_encode_value.Body
import SszProofs.X86_64.ssz_encode_value.PubNarrow
import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.FrameCodecWalk

/-! The shared two-run layer of the public trace of `ssz_encode_value` (x86-64).

- `Pr e₁ e₂ m₁ m₂ a`: the two runs: both entries of the induction machine (`Setup`), the same
  placement and RSP (`SameEnv`), memories that agree on `pubRead m₁ a`.
- `RP e s t tr n`: the run, length and call balance of a piece (no safety facts).
- `Two e₁ e₂ s₁ t₁ s₂ t₂`: a piece of each run, from `sᵢ` to `tᵢ`, of one length and with the
  same observations (`SameObs`: the same data bytes in order, the same callee names).
  `Two.nil`, `Two.append`.
- `two_one`, `path_two`, `two_jcc`, `two_jmp`: one listed instruction, a `PathOk` path with a
  `PathAcc` proof that the access lists are equal, a jump.
- `Pr.*`: every value that the two runs read is the same (`nd`, `sl`, `out`, `writes`, `lv`,
  `walkC`, `W0`, ...).
- `ihOne`: the one-run induction hypothesis at every entry (from `equal`'s induction). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
set_option maxHeartbeats 4000000

/-- The two runs of the pair. -/
structure Pr (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  h₁ : Setup e₁ m₁ a
  h₂ : Setup e₂ m₂ a
  E : SameEnv e₁ e₂
  ag : ∀ p, pubRead m₁ a p → m₁ p = m₂ p

/-- What the two-run proof needs of a piece: the run, its length and the balance of calls. -/
structure RP (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest

theorem Piece.rp {e : Env} {m : Bytes} {a : Args} {s t : Cpu} {tr : List (Val × Instr)} {n : Nat}
    (P : Piece e m a s t tr n) : RP e s t tr n := ⟨P.run, P.len, P.closes⟩

theorem RP.nil (e : Env) (s : Cpu) : RP e s s [] 0 := ⟨.nil s, rfl, fun _ _ => rfl⟩

theorem RP.append {e : Env} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat} (p : RP e s t tr n)
    (q : RP e t u tr' n') : RP e s u (tr ++ tr') (n + n') :=
  ⟨p.run.append q.run, by rw [List.length_append, p.len, q.len], fun d rest => by
    rw [List.append_assoc, p.closes, q.closes]⟩

theorem RP.congr_len' {e : Env} {s t : Cpu} {tr : List (Val × Instr)} {n n' : Nat} (p : RP e s t tr n) (h : n = n') :
    RP e s t tr n' := h ▸ p

/-- A piece of each run, of one length, with the same observations. -/
def Two (e₁ e₂ : Env) (s₁ t₁ s₂ t₂ : Cpu) : Prop :=
  ∃ tr₁ tr₂ n, RP e₁ s₁ t₁ tr₁ n ∧ RP e₂ s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

section
variable {e₁ e₂ : Env}

theorem SameObs.run_app' {s₁ s₂ t₁ t₂ : Cpu} {x₁ x₂ y₁ y₂ : List (Val × Instr)}
    (r₁ : Ssz.X86_64.Run e₁.link s₁ x₁ t₁) (r₂ : Ssz.X86_64.Run e₂.link s₂ x₂ t₂)
    (h : SameObs e₁ e₂ (observe s₁ (x₁.map Prod.snd)) (observe s₂ (x₂.map Prod.snd)))
    (k : SameObs e₁ e₂ (observe t₁ (y₁.map Prod.snd)) (observe t₂ (y₂.map Prod.snd))) :
    SameObs e₁ e₂ (observe s₁ ((x₁ ++ y₁).map Prod.snd)) (observe s₂ ((x₂ ++ y₂).map Prod.snd)) := by
  rw [List.map_append, observe_append, Run.final r₁, List.map_append, observe_append, Run.final r₂]
  exact h.append k

theorem Two.nil (s₁ s₂ : Cpu) : Two e₁ e₂ s₁ s₁ s₂ s₂ :=
  ⟨[], [], 0, RP.nil e₁ s₁, RP.nil e₂ s₂, by simpa [observe] using SameObs.nil e₁ e₂⟩

theorem Two.append {s₁ t₁ u₁ s₂ t₂ u₂ : Cpu} (p : Two e₁ e₂ s₁ t₁ s₂ t₂) (q : Two e₁ e₂ t₁ u₁ t₂ u₂) :
    Two e₁ e₂ s₁ u₁ s₂ u₂ := by
  obtain ⟨x₁, x₂, n, P₁, P₂, S⟩ := p
  obtain ⟨y₁, y₂, k, Q₁, Q₂, T⟩ := q
  exact ⟨_, _, _, P₁.append Q₁, P₂.append Q₂, SameObs.run_app' P₁.run P₂.run S T⟩

/-- The end states of a `Two` may be rewritten. -/
theorem Two.congr {s₁ t₁ t₁' s₂ t₂ t₂' : Cpu} (p : Two e₁ e₂ s₁ t₁ s₂ t₂) (h₁ : t₁ = t₁') (h₂ : t₂ = t₂') :
    Two e₁ e₂ s₁ t₁' s₂ t₂' := h₁ ▸ h₂ ▸ p

/-- Two pieces (with their traces) of one length from the two runs, with one access list and
one callee list, are a `Two`. -/
theorem Two.of_pieces {s₁ t₁ s₂ t₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)} {n : Nat} (E : SameEnv e₁ e₂)
    (P₁ : RP e₁ s₁ t₁ tr₁ n) (P₂ : RP e₂ s₂ t₂ tr₂ n)
    (ha : accessList (observe s₁ (tr₁.map Prod.snd)) = accessList (observe s₂ (tr₂.map Prod.snd)))
    (hc : Machine.calls e₁.link (observe s₁ (tr₁.map Prod.snd)) =
      Machine.calls e₂.link (observe s₂ (tr₂.map Prod.snd))) : Two e₁ e₂ s₁ t₁ s₂ t₂ :=
  ⟨_, _, n, P₁, P₂, SameObs.of_access E ha hc⟩

end

/-- Two runs from one state of the same length have the same trace and end. -/
theorem run_unique' {link : Link} {s a b : Cpu} {x y : List (Val × Instr)}
    (l : Ssz.X86_64.Run link s x a) (r : Ssz.X86_64.Run link s y b) (h : x.length = y.length) : x = y ∧ a = b := by
  rcases Run.prefix l r with ⟨z, rfl, rz⟩ | ⟨z, rfl, rz⟩
  · have hz : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at h; omega)
    subst hz; cases rz; simp
  · have hz : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at h; omega)
    subst hz; cases rz; simp

/-! ## One instruction, a path, a jump -/

section
variable {e₁ e₂ : Env}

/-- One listed instruction with no call and no return, with one access list in both runs. -/
theorem two_one (E : SameEnv e₁ e₂) (j : Nat) (i : Instr) (ok : listed ev j [i] = true) {s₁ s₂ : Cpu}
    (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (ha : accessOf i s₁ = accessOf i s₂) :
    Two e₁ e₂ s₁ (X86.step i s₁) s₂ (X86.step i s₂) := by
  have R₁ := one_run e₁.link j i ok s₁ pc₁ l₁ x₁
  have R₂ := one_run e₂.link j i ok s₂ pc₂ l₂ x₂
  refine ⟨_, _, 1, ⟨R₁, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩,
    ⟨R₂, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩, SameObs.of_access E ?_ ?_⟩
  · simp [observe, accessList, ha]
  · rw [MerkleRec.calls_none _ _ (fun x hx => ?_), MerkleRec.calls_none _ _ (fun x hx => ?_)]
    all_goals
      simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact c

/-- The access lists of a path from two states are equal. -/
def PathAcc : List (Nat × Instr) → Cpu → Cpu → Prop
  | [], _, _ => True
  | (_, i) :: rest, s₁, s₂ => accessOf i s₁ = accessOf i s₂ ∧ PathAcc rest (X86.step i s₁) (X86.step i s₂)

/-- A path (as in `PathOk`) of both runs with equal access lists. -/
theorem path_two (E : SameEnv e₁ e₂) {m₁ m₂ : Bytes} {a : Args} (p : List (Nat × Instr)) :
    ∀ (s₁ s₂ : Cpu), pathListed p = true → PathOk e₁ m₁ a p s₁ → PathOk e₂ m₂ a p s₂ →
      PathAcc p s₁ s₂ → Two e₁ e₂ s₁ (runPath p s₁) s₂ (runPath p s₂) := by
  induction p with
  | nil => intro s₁ s₂ _ _ _ _; exact Two.nil s₁ s₂
  | cons x rest ih =>
    obtain ⟨j, i⟩ := x
    intro s₁ s₂ ok h₁ h₂ hA
    obtain ⟨l₁, x₁, pc₁, -, -, r₁, c₁, k₁⟩ := h₁
    obtain ⟨l₂, x₂, pc₂, -, -, r₂, c₂, k₂⟩ := h₂
    simp only [pathListed, List.all_cons, Bool.and_eq_true] at ok
    exact (two_one E j i ok.1 pc₁ pc₂ l₁ l₂ x₁ x₂ r₁ c₁ hA.1).append (ih _ _ ok.2 k₁ k₂ hA.2)

theorem step_jcc (link : Link) (j : Nat) (c : Cc) (d : Val) (len : Nat) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (valid : link.Valid) (s : Cpu) (pc : s.rip = pcAt link j) (live : s.ms = none) :
    X86.step ⟨.jcc c d, len⟩ s = {s with rip := pcAt link (if c.eval s.flags then T else j + len)} := by
  have tgt := pc_jump link j len T d target
  by_cases hc : c.eval s.flags = true
  · rw [if_pos hc, jcc_taken s live c d len hc (by rw [pc, tgt]; exact pc_canonical link valid T hT), pc, tgt]
  · have hc' : c.eval s.flags = false := by simpa using hc
    rw [if_neg hc, jcc_not s live c d len hc', pc, pc_next]

theorem step_jmp (link : Link) (j : Nat) (d : Val) (len : Nat) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (valid : link.Valid) (s : Cpu) (pc : s.rip = pcAt link j) (live : s.ms = none) :
    X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := pcAt link T} := by
  have tgt := pc_jump link j len T d target
  rw [jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical link valid T hT), pc, tgt]

/-- A conditional jump in both runs. -/
theorem two_jcc (E : SameEnv e₁ e₂) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    Two e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link (if c.eval s₁.flags then T else j + len)}
      s₂ {s₂ with rip := pcAt e₂.link (if c.eval s₂.flags then T else j + len)} := by
  have h := two_one E j ⟨.jcc c d, len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jcc])
  rwa [step_jcc e₁.link j c d len T hT target v₁ s₁ pc₁ l₁, step_jcc e₂.link j c d len T hT target v₂ s₂ pc₂ l₂] at h

/-- A jump in both runs. -/
theorem two_jmp (E : SameEnv e₁ e₂) (j : Nat) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    Two e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link T} s₂ {s₂ with rip := pcAt e₂.link T} := by
  have h := two_one E j ⟨.jmp (.rel d), len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jmp])
  rwa [step_jmp e₁.link j d len T hT target v₁ s₁ pc₁ l₁, step_jmp e₂.link j d len T hT target v₂ s₂ pc₂ l₂] at h

end

end Ssz.X86_64.ssz_encode_value
