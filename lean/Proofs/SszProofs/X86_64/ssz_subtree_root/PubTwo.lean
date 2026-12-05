import SszProofs.X86_64.ssz_subtree_root.Step
import SszProofs.X86_64.ssz_level_root.Pub

/-! The two-run pieces of `ssz_subtree_root` for `SubPubStep`.

- `Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ t₁ s₂ t₂`: a piece of each run (`SPiece`) with one length and
  the same observations (`SameObs`). `Two.append` composes them.
- `rebuild`: a listed straight block of `st` as a run with its instruction list.
- `Two.of`: two existing pieces of one length are the rebuilt runs (`run_unique`), so their
  observations are those of the rebuilt runs.
- `sameObs_block`: two rebuilt runs of one block with equal access lists have `SameObs`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- A piece of each run with one length and the same observations. -/
def Two (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (N₁ N₂ : Nat) (s₁ t₁ s₂ t₂ : Cpu) : Prop :=
  ∃ tr₁ tr₂ n, SPiece e₁ m₁ a N₁ s₁ t₁ tr₁ n ∧ SPiece e₂ m₂ a N₂ s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat}

theorem Two.nil (s₁ s₂ : Cpu) : Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ s₁ s₂ s₂ :=
  ⟨[], [], 0, Piece.nil s₁, Piece.nil s₂, by simpa [observe] using SameObs.nil e₁ e₂⟩

theorem Two.append {s₁ t₁ u₁ s₂ t₂ u₂ : Cpu} (p : Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ t₁ s₂ t₂)
    (q : Two e₁ e₂ m₁ m₂ a N₁ N₂ t₁ u₁ t₂ u₂) : Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ u₁ s₂ u₂ := by
  obtain ⟨x₁, x₂, n, P₁, P₂, S⟩ := p
  obtain ⟨y₁, y₂, k, Q₁, Q₂, T⟩ := q
  exact ⟨_, _, _, P₁.append Q₁, P₂.append Q₂, SameObs.run_app P₁.run P₂.run S T⟩

/-- Two existing pieces of one length `n` and two rebuilt runs of length `n` from the same
states: the observations are the rebuilt ones. -/
theorem Two.of {s₁ t₁ s₂ t₂ w₁ w₂ : Cpu} {tr₁ tr₂ T₁ T₂ : List (Val × Instr)} {n : Nat}
    (P₁ : SPiece e₁ m₁ a N₁ s₁ t₁ tr₁ n) (P₂ : SPiece e₂ m₂ a N₂ s₂ t₂ tr₂ n)
    (R₁ : Ssz.X86_64.Run e₁.link s₁ T₁ w₁) (R₂ : Ssz.X86_64.Run e₂.link s₂ T₂ w₂)
    (l₁ : T₁.length = n) (l₂ : T₂.length = n)
    (S : SameObs e₁ e₂ (observe s₁ (T₁.map Prod.snd)) (observe s₂ (T₂.map Prod.snd))) :
    Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ t₁ s₂ t₂ := by
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P₁.run R₁ (by rw [P₁.len, l₁])
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P₂.run R₂ (by rw [P₂.len, l₂])
  exact ⟨_, _, n, P₁, P₂, S⟩

end

/-- A listed straight block of `st` as a run with its instruction list. -/
theorem rebuild (link : Link) (j : Nat) (blk : List Instr) (ok : listed st j blk = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (str : Straight link blk s) :
    ∃ T, Ssz.X86_64.Run link s T (runBlock blk s) ∧ T.map Prod.snd = blk := by
  have small := routines_end st member
  have ts : textSize < 2 ^ 64 := by decide
  exact run_block_instrs link st member blk j s
    (blockOk_of_straight link st (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc str)

/-- The callee names of a block without calls. -/
theorem calls_block (link : Link) (s : Cpu) (blk : List Instr) (plain : ∀ i ∈ blk, isCall i = false) :
    Machine.calls link (observe s blk) = [] := by
  apply MerkleRec.calls_none
  intro x hx
  apply plain
  rw [← MerkleRec.observe_instr blk s]
  exact List.mem_map_of_mem hx

/-- Two rebuilt runs of one block without calls and with equal access lists. -/
theorem sameObs_block {e₁ e₂ : Env} (E : SameEnv e₁ e₂) {s₁ s₂ : Cpu} {T₁ T₂ : List (Val × Instr)}
    {blk : List Instr} (E₁ : T₁.map Prod.snd = blk) (E₂ : T₂.map Prod.snd = blk)
    (plain : ∀ i ∈ blk, isCall i = false) (ha : accessList (observe s₁ blk) = accessList (observe s₂ blk)) :
    SameObs e₁ e₂ (observe s₁ (T₁.map Prod.snd)) (observe s₂ (T₂.map Prod.snd)) := by
  rw [E₁, E₂]
  exact SameObs.of_access E ha (by rw [calls_block _ _ _ plain, calls_block _ _ _ plain])

/-- One listed instruction as a run. -/
theorem rebuild_one (link : Link) (j : Nat) (i : Instr) (ok : listed st j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    ∃ T, Ssz.X86_64.Run link s T (X86.step i s) ∧ T.map Prod.snd = [i] :=
  ⟨_, one_run st member link j i ok s pc live text, rfl⟩

/-- Two conditional or plain jumps: no accesses, no calls. -/
theorem sameObs_jcc {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (s₁ s₂ : Cpu) (c : Cc) (d : Val) (len : Nat) :
    SameObs e₁ e₂ (observe s₁ [jcc c d len]) (observe s₂ [jcc c d len]) :=
  SameObs.of_access E (by simp [observe, accessList, jcc, accessOf_jcc])
    (by simp [observe, Machine.calls, callName, jcc])

theorem sameObs_jmp {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (s₁ s₂ : Cpu) (d : Val) (len : Nat) :
    SameObs e₁ e₂ (observe s₁ [jmp d len]) (observe s₂ [jmp d len]) :=
  SameObs.of_access E (by simp [observe, accessList, jmp, accessOf_jmp])
    (by simp [observe, Machine.calls, callName, jmp])

end Ssz.X86_64.ssz_subtree_root
