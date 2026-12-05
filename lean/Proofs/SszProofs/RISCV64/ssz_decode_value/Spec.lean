import SszProofs.RISCV64.MachineL
import SszReference.Contract.ssz_decode_value
import SszProofs.Reference.CallSiteDecodeBounds

/-! The statement layer of the RISC-V `ssz_decode_value` proof.

The routine calls itself (`DE_CHILD`, six call sites). A call uses one 192-byte frame
(`ENTER 96`), and its children use the rest of its stack. The reference measure
`decRank` (`frames`) counts the frames of a call, the call itself included, so a call
of rank `r` needs `192 × r` bytes of stack, and a child call has a smaller rank
(`CallSite.DecodeBounds.call_frames`). The contract's stack bound of a call is exactly
`192 × rank` (`DecodeValue.decodeStack`, per call).

So the proof is against the machine with stack bound `B` for every `B` with
`192 × rank ≤ B ≤ 4608` (`DecAt`, `DecAll`). A child call at `sp − 192` gets the bound
`B − 192`, whose region lies inside the parent's. The step proves `DecAt` at the tight
bound `B = 192 × rank` (`DecStep`: the stack use is at most `B`, which is the contract's
bound); `decAt_mono` moves it to every larger bound, since a run that stays inside the
smaller stack region cannot touch the bytes between the two regions (they are apart from
the readable and writable bytes). The contract machine is the one with `B = 4608`.

`DecStep` is the one step of the recursion: `DecAt` at one entry from `DecAt` at every
entry of a smaller rank. `decAll_of_step` and `equal_of_step` close the induction, so
what is left is `DecStep` itself (the path lemmas of the routine).

The step bound is a function of the rank only: every loop of the routine runs fewer than
2^64 times (its counter is one register) and makes at most one child call per turn. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.Proofs.Reference.CallSite.DecodeBounds (decRank decStack dvFrame frames extra)

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- One frame: ENTER 96. -/
def frameBytes : Nat := 192

/-- The contract machine's stack bound: 24 frames, the most any entry takes
(`rank_fits`; the contract's `stackBound` is per call). -/
def bound : Nat := 4608

/-- The general machine with stack bound `B`. -/
def machineB (B : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_decode_value args B readable writable

/-- The contract machine. -/
def machine : Ssz.Contract.Machine Args := machineB bound

abbrev AdmB (B : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_decode_value (args a) B (readable m a) (writable m a) e m

/-- The recursion measure of a call: its frames (the reference `decRank`). -/
def rank (m : Bytes) (a : Args) : Nat := decRank (D m a) (nodeIndex m a) (slotRef m a)

/-- The contract's stack bound of a call is `192 × rank`. -/
theorem stackBound_eq (m : Bytes) (a : Args) : spec.stackBound .riscv64 m a = frameBytes * rank m a := by
  show frames (levels m a) (extra (D m a) (nodeIndex m a) (slotRef m a)) * dvFrame .riscv64 = _
  unfold rank decRank frameBytes
  rw [Nat.mul_comm]; rfl

/-- The step bound of a call of rank `r`. -/
def stepsFor (r : Nat) : Nat := 2 ^ (72 * (r + 1))

def stepBound (m : Bytes) (a : Args) : Nat := stepsFor (rank m a)

/-- What the recursion proves at one entry and one stack bound. -/
def DecAt (B : Nat) (m : Bytes) (a : Args) : Prop :=
  EqualAt spec .riscv64 stepBound (machineB B) m a

/-- Every entry of rank below `r`, at every bound that holds its frames. -/
def DecBelow (r : Nat) : Prop :=
  ∀ B m a, rank m a < r → entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAt B m a

/-- The statement the recursion proves: every entry and every bound that holds its frames. -/
def DecAll : Prop :=
  ∀ B m a, entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAt B m a

/-- **The step of the recursion**: `DecAt` at one entry and its tight bound
`B = 192 × rank` (the contract's stack bound), given `DecAt` at every entry of a smaller
rank (the child calls). This is what the path lemmas prove. -/
def DecStep : Prop :=
  ∀ B m a, entry m a → B = frameBytes * rank m a → DecBelow (rank m a) → DecAt B m a

/-- A completed write keeps a byte outside the cursor and stack when the walk never stores to it. -/
def RunKeep (B : Nat) (e : Env) (m : Bytes) (a : Args) (mem : Memory) : Prop :=
  writes m a = true → ∀ st,
    decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a)
      (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ = .ok st →
    ∀ p, ¬Machine.stack B e p → ¬Within a.cursor 16 p →
      Ssz.Proofs.Reference.DecodeWalk.lastStore st.writes p.toNat = none → mem.read8 p = m p

def KeepAt (B : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ e, AdmB B e m a → ∀ f run, (machineB B).exec e f run → RunKeep B e m a f.cpu.mem

def DecAtExact (B : Nat) (m : Bytes) (a : Args) : Prop := DecAt B m a ∧ KeepAt B m a

def DecBelowExact (r : Nat) : Prop :=
  ∀ B m a, rank m a < r → entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAtExact B m a

def DecAllExact : Prop :=
  ∀ B m a, entry m a → frameBytes * rank m a ≤ B → B ≤ bound → DecAtExact B m a

def DecStepExact : Prop :=
  ∀ B m a, entry m a → B = frameBytes * rank m a → DecBelowExact (rank m a) → DecAtExact B m a

/-! ## Larger stack bounds -/

theorem stack_mono {B' B : Nat} (h : B' ≤ B) {e : Env} {p : Machine.Address} (hp : Machine.stack B' e p) :
    Machine.stack B e p := ⟨hp.1, Nat.le_trans hp.2 h⟩

theorem dataBytes_mono {B' B : Nat} (h : ∀ (e : Env) (p : Machine.Address), ¬Machine.stack B e p → ¬Machine.stack B' e p) (e : Env)
    (pick : Crypto.RISCV64.Access → Bool) (trace : List Ssz.RISCV64.Event) {p : Machine.Address}
    (hp : p ∈ Machine.dataBytes B e pick trace) : p ∈ Machine.dataBytes B' e pick trace := by
  simp only [Machine.dataBytes, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨hp.1, h e p hp.2.1, hp.2.2⟩

theorem stackUse_eq {B' B : Nat} (hle : B' ≤ B) (e : Env) (trace : List Ssz.RISCV64.Event)
    (h : ∀ p ∈ (Machine.accesses trace).flatMap Machine.Access.bytes, Machine.stack B e p → Machine.stack B' e p) :
    Machine.stackUse B e trace = Machine.stackUse B' e trace := by
  unfold Machine.stackUse
  generalize (Machine.accesses trace).flatMap Machine.Access.bytes = l at h
  suffices ∀ a, (∀ p ∈ l, Machine.stack B e p → Machine.stack B' e p) →
      l.foldl (fun acc p => if Machine.stack B e p then max acc (e.cpu.reg 2 - p).toNat else acc) a =
      l.foldl (fun acc p => if Machine.stack B' e p then max acc (e.cpu.reg 2 - p).toNat else acc) a from
    this 0 h
  clear h
  induction l with
  | nil => intro a _; rfl
  | cons p l ih =>
    intro a hl
    have hp := hl p (List.mem_cons_self ..)
    have hiff : Machine.stack B e p ↔ Machine.stack B' e p := ⟨hp, stack_mono hle⟩
    simp only [List.foldl_cons]
    have : (if Machine.stack B e p then max a (e.cpu.reg 2 - p).toNat else a) =
        (if Machine.stack B' e p then max a (e.cpu.reg 2 - p).toNat else a) := by
      simp only [hiff]
    rw [this]
    exact ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- **A larger stack bound**: `DecAt` at a bound `B'` gives `DecAt` at every larger bound `B`.
The machine at `B` admits the entry at `B'`; the run is the same; a stack byte of the larger
region that is not in the smaller one would be a data access of the run at `B'`, so a
readable or writable byte, but the larger region is apart from those. -/
theorem decAt_mono {B' B : Nat} {m : Bytes} {a : Args} (h : DecAt B' m a) (hle : B' ≤ B) : DecAt B m a := by
  intro e adm
  have adm0 : AdmB B e m a := adm
  have adm' : AdmB B' e m a :=
    { adm0 with
      stackRAM := ⟨by have := adm0.stackRAM.1; omega, adm0.stackRAM.2⟩
      stackApart := fun p hp => adm0.stackApart p (stack_mono hle hp)
      stackPerm := fun p hp => adm0.stackPerm p (stack_mono hle hp) }
  obtain ⟨⟨f, run', hex'⟩, hg⟩ := h e adm'
  obtain ⟨fuel, trace, hrun, hsail, hagree, -⟩ := hex'
  refine ⟨⟨f, Machine.project B e f.cpu trace, fuel, trace, hrun, hsail, hagree, rfl⟩, ?_⟩
  intro f2 run2 hex2
  obtain ⟨fuel2, trace2, hrun2, hsail2, hagree2, hr2⟩ := hex2
  have hex' : (machineB B').exec e f2 (Machine.project B' e f2.cpu trace2) :=
    ⟨fuel2, trace2, hrun2, hsail2, hagree2, rfl⟩
  obtain ⟨hG, hRet⟩ := hg f2 _ hex'
  refine ⟨?_, hRet⟩
  subst hr2
  have hnot : ∀ (e : Env) (p : Machine.Address), ¬Machine.stack B e p → ¬Machine.stack B' e p := fun e p hn hs => hn (stack_mono hle hs)
  have hno : ∀ p ∈ (Machine.accesses trace2).flatMap Machine.Access.bytes,
      Machine.stack B e p → Machine.stack B' e p := by
    intro p hp hs
    by_contra hs'
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
    have hap := adm0.stackApart p hs
    cases hxk : x with
    | fetch a n => subst hxk; simp [Machine.Access.bytes] at hpx
    | read a w =>
      subst hxk
      have hm : p ∈ Machine.dataBytes B' e Machine.Access.isRead trace2 := by
        simp only [Machine.dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨_, ⟨hx, by simp [Machine.Access.isRead]⟩, hpx⟩, hs', hap.1⟩
      rcases hG.reads p hm with hr | hw
      · exact hap.2.1 hr
      · exact hap.2.2 hw
    | write a w =>
      subst hxk
      have hm : p ∈ Machine.dataBytes B' e Machine.Access.isWrite trace2 := by
        simp only [Machine.dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨_, ⟨hx, by simp [Machine.Access.isWrite]⟩, hpx⟩, hs', hap.1⟩
      exact hap.2.2 (hG.writes p hm)
  exact
    { result := hG.result
      writes := fun p hp => hG.writes p (dataBytes_mono hnot e _ trace2 hp)
      reads := fun p hp => hG.reads p (dataBytes_mono hnot e _ trace2 hp)
      unchanged := fun p hw hs => hG.unchanged p hw (fun hs' => hs (stack_mono hle hs'))
      rollback := hG.rollback
      calls := hG.calls
      stack := by
        show Machine.stackUse B e trace2 ≤ _
        rw [stackUse_eq hle e trace2 hno]
        exact hG.stack
      steps := hG.steps }

theorem keepAt_mono {B' B : Nat} {m : Bytes} {a : Args} (h : KeepAt B' m a)
    (hle : B' ≤ B) : KeepAt B m a := by
  intro e adm f run ex
  have adm' : AdmB B' e m a :=
    { adm with
      stackRAM := ⟨by have := adm.stackRAM.1; omega, adm.stackRAM.2⟩
      stackApart := fun p hp => adm.stackApart p (stack_mono hle hp)
      stackPerm := fun p hp => adm.stackPerm p (stack_mono hle hp) }
  obtain ⟨fuel, trace, hrun, hsail, hagree, _⟩ := ex
  have ex' : (machineB B').exec e f (Machine.project B' e f.cpu trace) :=
    ⟨fuel, trace, hrun, hsail, hagree, rfl⟩
  intro hw st walk p hs hc hp
  exact h e adm' f _ ex' hw st walk p (fun hx => hs (stack_mono hle hx)) hc hp

theorem decAllExact_of_step (h : DecStepExact) : DecAllExact := by
  suffices strong : ∀ n, DecBelowExact n by
    intro B m a he hB hb
    exact strong (rank m a + 1) B m a (Nat.lt_succ_self _) he hB hb
  intro n
  induction n with
  | zero => intro B m a hr; omega
  | succ n ih =>
    intro B m a hr he hB hb
    obtain ⟨hfun, hkeep⟩ := h (frameBytes * rank m a) m a he rfl
      (fun B' m' a' hr' => ih B' m' a' (by omega))
    exact ⟨decAt_mono hfun hB, keepAt_mono hkeep hB⟩

/-! ## The closing argument -/

theorem decAll_of_step (h : DecStep) : DecAll := by
  suffices ∀ n, DecBelow n by
    intro B m a he hB hb
    exact this (rank m a + 1) B m a (Nat.lt_succ_self _) he hB hb
  intro n
  induction n with
  | zero => intro B m a hr; omega
  | succ n ih =>
    intro B m a hr he hB hb
    exact decAt_mono (h (frameBytes * rank m a) m a he rfl fun B' m' a' hr' => ih B' m' a' (by omega)) hB

/-- Every entry's frames fit the contract machine's bound (at most 12 levels, one extra frame). -/
theorem rank_fits {m : Bytes} {a : Args} (he : entry m a) : frameBytes * rank m a ≤ bound := by
  have hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) (nodeIndex m a) ≤ Ssz.Layout.Builder.maxLevels :=
    (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels he).2
  have h := Ssz.Proofs.Reference.CallSite.DecodeBounds.dv_stack .riscv64 hl
    (e := extra (D m a) (nodeIndex m a) (slotRef m a)) (by unfold extra; split <;> omega)
  unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.decStack at h
  have e2 : dvFrame .riscv64 = 192 := rfl
  rw [e2] at h
  unfold rank decRank bound frameBytes
  omega

/-- **`equal` from the step.** -/
theorem equal_of_step (h : DecStep) : spec.Equal .riscv64 stepBound machine := by
  rw [MachineL.equal_iff]
  intro m a he
  exact decAll_of_step h bound m a he (rank_fits he) (Nat.le_refl _)

theorem equal_of_exact_step (h : DecStepExact) : spec.Equal .riscv64 stepBound machine := by
  rw [MachineL.equal_iff]
  intro m a he
  exact (decAllExact_of_step h bound m a he (rank_fits he) (Nat.le_refl _)).1

/-! ## Facts of the measure and the step bound -/

theorem rank_pos (m : Bytes) (a : Args) : 1 ≤ rank m a := by
  unfold rank decRank frames; omega

theorem frame_le {m : Bytes} {a : Args} {B : Nat} (hB : frameBytes * rank m a ≤ B) : frameBytes ≤ B := by
  have := rank_pos m a
  have : frameBytes * 1 ≤ frameBytes * rank m a := Nat.mul_le_mul_left _ this
  omega

/-- A child of rank below `r` at the bound `B − 192`. -/
theorem child_bound {r r' B : Nat} (hr : r' < r) (hB : frameBytes * r ≤ B) :
    frameBytes * r' ≤ B - frameBytes := by
  have : frameBytes * (r' + 1) ≤ frameBytes * r := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem stepsFor_mono {r r' : Nat} (h : r ≤ r') : stepsFor r ≤ stepsFor r' := by
  unfold stepsFor
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The budget of one call: its own instructions (fewer than 2^71) and fewer than 2^64
child calls, each with the step bound of a smaller rank, fit the step bound. -/
theorem stepsFor_split {r own k child : Nat} (hown : own ≤ 2 ^ 71) (hk : k ≤ 2 ^ 64)
    (hc : child ≤ stepsFor r) : own + k * child ≤ stepsFor (r + 1) := by
  unfold stepsFor at *
  have e : 72 * (r + 1 + 1) = 72 * (r + 1) + 72 := by omega
  rw [e, Nat.pow_add]
  have h1 : k * child ≤ 2 ^ 64 * 2 ^ (72 * (r + 1)) := Nat.mul_le_mul hk hc
  have h2 : 1 ≤ 2 ^ (72 * (r + 1)) := Nat.one_le_two_pow
  have h3 : own ≤ 2 ^ 71 * 2 ^ (72 * (r + 1)) := by
    have := Nat.mul_le_mul hown h2; rw [Nat.mul_one] at this; exact this
  have h4 : 2 ^ 64 * 2 ^ (72 * (r + 1)) + 2 ^ 71 * 2 ^ (72 * (r + 1)) ≤ 2 ^ (72 * (r + 1)) * 2 ^ 72 := by
    rw [← Nat.add_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  omega

end Ssz.RISCV64.ssz_decode_value
