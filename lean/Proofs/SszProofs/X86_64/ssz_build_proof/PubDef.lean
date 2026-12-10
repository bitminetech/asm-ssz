import SszProofs.X86_64.ssz_build_proof.Equal
import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! Shared definitions of the two-run proof of `ssz_build_proof.publicTrace` (x86-64).

- `Pr e₁ e₂ m₁ m₂ a`: two entries with the same public state (`SameEnv`) whose memories agree
  on the readable bytes.
- `BTwo e₁ e₂ m₁ m₂ a s₁ t₁ s₂ t₂`: a piece of each run (`BPiece`) with one length and the
  same observations (`SameObs`); `BTwo.nil`, `BTwo.append`.
- `rebuild`, `instrs_of`: a listed straight block of `build_proof` as a run with its
  instruction list; an existing piece of the same length from the same state is that run.
- `BTwo.block` (straight block, equal access lists), `BTwo.one` (one listed instruction,
  jumps included), `BTwo.call` (a `call` and callee runs with `SameRun`).
- `Pair.tail`: the LEAVE block and `ret` of two runs. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The 80 `Level` bytes at `lv` are kept from `u` to `v`. -/
def LvK (lv : Nat) (u v : Cpu) : Prop := ∀ i < 80, v.mem.read (nv (lv + i)) = u.mem.read (nv (lv + i))

/-- The 80 `Level` bytes at `lv` are equal in the states of the two runs. -/
def LvB (lv : Nat) (u₁ u₂ : Cpu) : Prop := ∀ i < 80, u₂.mem.read (nv (lv + i)) = u₁.mem.read (nv (lv + i))

theorem LvK.of_mem {lv : Nat} {u v : Cpu} (h : v.mem = u.mem) : LvK lv u v := fun i _ => by rw [h]

theorem LvK.of_sb {lv : Nat} {u v : Cpu} (h : SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80) :
    LvK lv u v := fun i hi => h i hi

theorem LvK.refl (lv : Nat) (u : Cpu) : LvK lv u u := fun _ _ => rfl

theorem LvK.trans {lv : Nat} {u v w : Cpu} (p : LvK lv u v) (q : LvK lv v w) : LvK lv u w :=
  fun i hi => (q i hi).trans (p i hi)

theorem LvB.keep {lv : Nat} {u₁ u₂ v₁ v₂ : Cpu} (b : LvB lv u₁ u₂) (k₁ : LvK lv u₁ v₁) (k₂ : LvK lv u₂ v₂) :
    LvB lv v₁ v₂ := fun i hi => by rw [k₁ i hi, k₂ i hi]; exact b i hi


/-- Two entries of the pair: one public state, memories equal on the readable bytes. -/
structure Pr (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  h₁ : Setup e₁ m₁ a
  h₂ : Setup e₂ m₂ a
  E : SameEnv e₁ e₂
  ag : ∀ p, readable m₁ a p → m₁ p = m₂ p

/-- What the two-run proof needs of a piece: the run, its length and the balance of calls. -/
structure RP (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (n : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest

theorem BPiece.rp {e : Env} {m : Bytes} {a : Args} {s t : Cpu} {tr : List (Val × Instr)} {n : Nat}
    (P : BPiece e m a s t tr n) : RP e s t tr n := ⟨P.run, P.len, P.closes⟩

theorem RP.nil (e : Env) (s : Cpu) : RP e s s [] 0 := ⟨.nil s, rfl, fun _ _ => rfl⟩

theorem RP.append {e : Env} {s t u : Cpu} {tr tr' : List (Val × Instr)} {n n' : Nat} (p : RP e s t tr n)
    (q : RP e t u tr' n') : RP e s u (tr ++ tr') (n + n') :=
  ⟨p.run.append q.run, by rw [List.length_append, p.len, q.len], fun d rest => by
    rw [List.append_assoc, p.closes, q.closes]⟩

theorem RP.congr_len {e : Env} {s t : Cpu} {tr : List (Val × Instr)} {n n' : Nat} (p : RP e s t tr n)
    (h : n = n') : RP e s t tr n' := h ▸ p

/-- A piece of each run with one length and the same observations. -/
def BTwo (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (s₁ t₁ s₂ t₂ : Cpu) : Prop :=
  ∃ tr₁ tr₂ n, RP e₁ s₁ t₁ tr₁ n ∧ RP e₂ s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem BTwo.nil (s₁ s₂ : Cpu) : BTwo e₁ e₂ m₁ m₂ a s₁ s₁ s₂ s₂ :=
  ⟨[], [], 0, RP.nil e₁ s₁, RP.nil e₂ s₂, by simpa [observe] using SameObs.nil e₁ e₂⟩

theorem BTwo.append {s₁ t₁ u₁ s₂ t₂ u₂ : Cpu} (p : BTwo e₁ e₂ m₁ m₂ a s₁ t₁ s₂ t₂)
    (q : BTwo e₁ e₂ m₁ m₂ a t₁ u₁ t₂ u₂) : BTwo e₁ e₂ m₁ m₂ a s₁ u₁ s₂ u₂ := by
  obtain ⟨x₁, x₂, n, P₁, P₂, S⟩ := p
  obtain ⟨y₁, y₂, k, Q₁, Q₂, T⟩ := q
  exact ⟨_, _, _, P₁.append Q₁, P₂.append Q₂, SameObs.run_app P₁.run P₂.run S T⟩

end

/-- A listed straight block of `build_proof` as a run. -/
theorem rebuild (link : Link) (j : Nat) (blk : List Instr) (ok : listed bp j blk = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (str : Straight link blk s) :
    ∃ T, Ssz.X86_64.Run link s T (runBlock blk s) ∧ T.map Prod.snd = blk := by
  have small := routines_end bp member
  have ts : textSize < 2 ^ 64 := by decide
  exact run_block_instrs link bp member blk j s
    (blockOk_of_straight link bp (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc str)

/-- A piece and a run of one length from one state have one trace. -/
theorem instrs_of {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr T : List (Val × Instr)} {n : Nat}
    (P : BPiece e m a s t tr n) (R : Ssz.X86_64.Run e.link s T u) (hl : n = T.length) : tr = T :=
  (ssz_child_level.run_unique P.run R (by rw [P.len]; exact hl)).1

/-- Two pieces of one straight listed block without calls and with equal access lists. -/
theorem BTwo.block {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (E : SameEnv e₁ e₂) {s₁ s₂ t₁ t₂ : Cpu}
    {tr₁ tr₂ : List (Val × Instr)} {n : Nat} (P₁ : BPiece e₁ m₁ a s₁ t₁ tr₁ n) (P₂ : BPiece e₂ m₂ a s₂ t₂ tr₂ n)
    {blk : List Instr} {j : Nat} (ok : listed bp j blk = true) (pc₁ : s₁.rip = pcAt e₁.link j)
    (pc₂ : s₂.rip = pcAt e₂.link j) (st₁ : Straight e₁.link blk s₁) (st₂ : Straight e₂.link blk s₂)
    (hn : n = blk.length) (plain : ∀ i ∈ blk, isCall i = false)
    (ha : accessList (observe s₁ blk) = accessList (observe s₂ blk)) :
    BTwo e₁ e₂ m₁ m₂ a s₁ t₁ s₂ t₂ := by
  obtain ⟨T₁, R₁, E₁⟩ := rebuild e₁.link j blk ok s₁ pc₁ st₁
  obtain ⟨T₂, R₂, E₂⟩ := rebuild e₂.link j blk ok s₂ pc₂ st₂
  obtain rfl := instrs_of P₁ R₁ (by rw [hn, ← List.length_map (f := Prod.snd) (as := T₁), E₁])
  obtain rfl := instrs_of P₂ R₂ (by rw [hn, ← List.length_map (f := Prod.snd) (as := T₂), E₂])
  exact ⟨_, _, n, P₁.rp, P₂.rp, ssz_subtree_root.sameObs_block E E₁ E₂ plain ha⟩

/-- Two pieces of one listed instruction without a call (a jump may be taken or not). -/
theorem BTwo.one {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (E : SameEnv e₁ e₂) {s₁ s₂ t₁ t₂ : Cpu}
    {tr₁ tr₂ : List (Val × Instr)} (P₁ : BPiece e₁ m₁ a s₁ t₁ tr₁ 1) (P₂ : BPiece e₂ m₂ a s₂ t₂ tr₂ 1)
    {i : Instr} {j : Nat} (ok : listed bp j [i] = true) (pc₁ : s₁.rip = pcAt e₁.link j)
    (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem) (hc : isCall i = false)
    (ha : accessOf i s₁ = accessOf i s₂) : BTwo e₁ e₂ m₁ m₂ a s₁ t₁ s₂ t₂ := by
  have R₁ := one_run bp member e₁.link j i ok s₁ pc₁ l₁ x₁
  have R₂ := one_run bp member e₂.link j i ok s₂ pc₂ l₂ x₂
  obtain rfl := instrs_of P₁ R₁ rfl
  obtain rfl := instrs_of P₂ R₂ rfl
  exact ⟨_, _, 1, P₁.rp, P₂.rp, ssz_subtree_root.sameObs_block E (blk := [i]) rfl rfl
    (fun k hk => by simp at hk; rw [hk]; exact hc) (by simp [observe, accessList, ha])⟩

/-- A `call` piece of each run: the callee runs have `SameRun`. -/
theorem BTwo.call {e₁ e₂ ce₁ ce₂ : Env} {m₁ m₂ : Bytes} {a : Args} {w₁ w₂ f₁ f₂ : Cpu}
    {t₁ t₂ : List (Val × Instr)} {i₁ i₂ : Instr} (E : SameEnv e₁ e₂) (sp : SameEnv ce₁ ce₂)
    (hl₁ : ce₁.link = e₁.link) (hl₂ : ce₂.link = e₂.link) (hc₁ : ce₁.cpu = X86.step i₁ w₁)
    (hc₂ : ce₂.cpu = X86.step i₂ w₂) (cs₁ : ∀ p, stack ce₁ p → stack e₁ p)
    (cs₂ : ∀ p, stack ce₂ p → stack e₂ p) (ha : accessOf i₁ w₁ = accessOf i₂ w₂)
    (hn : callName e₁.link w₁ i₁ = callName e₂.link w₂ i₂)
    (S : SameRun (project ce₁ f₁ t₁) (project ce₂ f₂ t₂))
    (P₁ : BPiece e₁ m₁ a w₁ f₁ ((w₁.rip, i₁) :: t₁) (1 + t₁.length))
    (P₂ : BPiece e₂ m₂ a w₂ f₂ ((w₂.rip, i₂) :: t₂) (1 + t₂.length)) :
    BTwo e₁ e₂ m₁ m₂ a w₁ f₁ w₂ f₂ := by
  have S3 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := i₁) (i₂ := i₂) S sp E hl₁ hl₂ cs₁ cs₂ ha hn
  rw [hc₁] at S3
  rw [hc₂] at S3
  have hl : t₁.length = t₂.length := S3.2
  refine ⟨_, _, 1 + t₁.length, P₁.rp, P₂.rp.congr_len (by rw [hl]), ?_⟩
  simpa [observe] using S3.1

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- LEAVE with its instructions. -/
theorem post_x {f : Cpu} (hf : At e 1291 f) :
    ∃ tr W, BPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcAt e.link 1308 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ W.mem = f.mem ∧ tr.map Prod.snd = leaveCode 0x98 7 := by
  obtain ⟨tr, W, P, l, p, d, r, -, -, mW⟩ := h.post hf
  obtain ⟨T, R, E⟩ := rebuild e.link 1291 (leaveCode 0x98 7) l_leave f hf.rip
    (leave_straight f hf.live _ _ _ hf.text)
  obtain rfl := instrs_of P R (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, W, P, l, p, d, r, mW, E⟩

end Setup

/-- From the two states at label 99: LEAVE and `ret`, with equal observations. -/
theorem Pr.tail {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a) {g₁ g₂ : Cpu}
    (x₁ : At e₁ 1291 g₁) (x₂ : At e₂ 1291 g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  have E := pr.E
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, mW₁, E₁⟩ := pr.h₁.post_x x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, mW₂, E₂⟩ := pr.h₂.post_x x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run bp member e₁.link 1308 retI l_retI W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run bp member e₂.link 1308 retI l_retI W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E₁ E₂
    (fun i hi => (leave_plain _ _ i hi).2) (by
      rw [leave_access g₁ x₁.live, leave_access g₂ x₂.live, x₁.rsp, x₂.rsp, sp])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

end Ssz.X86_64.ssz_build_proof
