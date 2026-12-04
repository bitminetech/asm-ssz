import SszProofs.X86_64.Exec
import SszProofs.X86_64.Step

/-! A local call of an asm-ssz function on x86-64.

`Machine.machine` ends a call at the first `ret` at call depth 0 and puts no condition
on where the return address lies, so an asm-ssz function may call another one (or
itself) and use the callee's `Spec.Equal`.

- `EqualAt`: `Spec.Equal` at one memory and one argument value; `equal_iff` splits
  `Spec.Equal` into it; `equal_of_induction` proves `Spec.Equal` by strong induction on
  a measure, so a recursive function hands its induction hypothesis to `call`.
- `call`: a caller at a `call` instruction `i` at state `s`. From the callee's `EqualAt`
  at its contract memory `mc` and arguments `a`, and its admissible entry at the state
  after the `call`, the caller gets the whole callee run: a run from `s` through the
  `call` and the callee to the callee's final state `f`, balanced in calls and returns,
  the callee's `Exec`, its `Guarantees` and `Returned`, and that `f` is live with the
  text loaded. The callee's body is never looked at. -/
namespace Ssz.X86_64.LocalCall

open X86 Ssz.X86_64 Machine

/-! ## `Spec.Equal` at one entry -/

section
variable {Args : Type}

/-- `Spec.Equal` at the memory `m` and the arguments `a`. -/
def EqualAt (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa) (stepBound : Bytes → Args → Nat)
    (M : Ssz.Contract.Machine Args) (m : Bytes) (a : Args) : Prop :=
  ∀ e, M.admissible e m a →
    (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees isa stepBound (M.stack e) m a run ∧ M.returned e f

theorem equal_iff (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa) (stepBound : Bytes → Args → Nat)
    (M : Ssz.Contract.Machine Args) :
    spec.Equal isa stepBound M ↔ ∀ m a, spec.entry m a → EqualAt spec isa stepBound M m a :=
  ⟨fun h m a ent e adm => h e m a ent adm, fun h e m a ent adm => h m a ent e adm⟩

/-- Strong induction on a measure: `EqualAt` for every entry of a smaller measure gives
`EqualAt` at this one, so `Spec.Equal` holds. -/
theorem equal_of_induction (spec : Ssz.Contract.Spec Args) (isa : Ssz.Contract.Isa)
    (stepBound : Bytes → Args → Nat) (M : Ssz.Contract.Machine Args) (μ : Bytes → Args → Nat)
    (step : ∀ m a, spec.entry m a →
      (∀ m' a', μ m' a' < μ m a → spec.entry m' a' → EqualAt spec isa stepBound M m' a') →
      EqualAt spec isa stepBound M m a) :
    spec.Equal isa stepBound M := by
  rw [equal_iff]
  suffices ∀ n m a, μ m a < n → spec.entry m a → EqualAt spec isa stepBound M m a from
    fun m a ent => this _ m a (Nat.lt_succ_self _) ent
  intro n
  induction n with
  | zero => intro m a h; omega
  | succ n ih =>
    intro m a h ent
    exact step m a ent fun m' a' lt ent' => ih m' a' (by omega) ent'

end

/-! ## Finished runs -/

/-- A run that ends at depth `k` inside a caller at depth `d` leaves the caller at `d`. -/
theorem closes_finished : ∀ (x : List (Val × Instr)) (k d : Nat) (rest : List (Val × Instr)),
    closes k x = true → closes (k + (d + 1)) (x ++ rest) = closes d rest
  | [], _, _, _, h => by simp [closes] at h
  | (pc, i) :: x, k, d, rest, h => by
    simp only [closes, List.cons_append] at h ⊢
    by_cases r : Crypto.X86_64.isReturn i = true
    · simp only [r, if_true] at h ⊢
      cases k with
      | zero =>
        simp only [List.isEmpty_iff] at h
        subst h
        simp
      | succ k =>
        have e : (k + 1).add d = k + (d + 1) := by show k + 1 + d = _; omega
        simp only at h
        rw [e]
        exact closes_finished x k d rest h
    · simp only [r, Bool.false_eq_true, if_false] at h ⊢
      by_cases c : isCall i = true
      · simp only [c, if_true] at h ⊢
        rw [show k + (d + 1) + 1 = (k + 1) + (d + 1) by omega]
        exact closes_finished x (k + 1) d rest h
      · simp only [c, Bool.false_eq_true, if_false] at h ⊢
        exact closes_finished x k d rest h

theorem isReturn_op {i : Instr} (h : Crypto.X86_64.isReturn i = true) : i.op = .ret := by
  obtain ⟨op, len⟩ := i
  cases op <;> simp_all [Crypto.X86_64.isReturn]

/-- The last instruction of a finished run is a `ret` fetched at a live state. -/
theorem last_ret {link : Link} {s f : Cpu} {tr : List (Val × Instr)} (run : Ssz.X86_64.Run link s tr f) :
    ∀ d, closes d tr = true → ∃ pre t i, Ssz.X86_64.Run link s pre t ∧ t.ms = none ∧
      fetchLinked link t = some i ∧ Crypto.X86_64.isReturn i = true ∧ f = X86.step i t ∧
      tr = pre ++ [(t.rip, i)] := by
  induction run with
  | nil => intro d h; simp [closes] at h
  | @step s i trace out live fetched rest ih =>
    intro d h
    simp only [closes] at h
    by_cases r : Crypto.X86_64.isReturn i = true
    · simp only [r, if_true] at h
      cases d with
      | zero =>
        simp only [List.isEmpty_iff] at h
        subst h
        cases rest
        exact ⟨[], s, i, .nil s, live, fetched, r, rfl, rfl⟩
      | succ d =>
        obtain ⟨pre, t, j, rn, l, fe, rj, fo, tr⟩ := ih d h
        exact ⟨(s.rip, i) :: pre, t, j, .step live fetched rn, l, fe, rj, fo, by rw [tr]; rfl⟩
    · simp only [r, Bool.false_eq_true, if_false] at h
      by_cases c : isCall i = true
      · simp only [c, if_true] at h
        obtain ⟨pre, t, j, rn, l, fe, rj, fo, tr⟩ := ih (d + 1) h
        exact ⟨(s.rip, i) :: pre, t, j, .step live fetched rn, l, fe, rj, fo, by rw [tr]; rfl⟩
      · simp only [c, Bool.false_eq_true, if_false] at h
        obtain ⟨pre, t, j, rn, l, fe, rj, fo, tr⟩ := ih d h
        exact ⟨(s.rip, i) :: pre, t, j, .step live fetched rn, l, fe, rj, fo, by rw [tr]; rfl⟩

/-- A `ret` from a live state either keeps the machine live or stops it in place. -/
theorem ret_cases (s : Cpu) (live : s.ms = none) (i : Instr) (h : i.op = .ret) :
    (X86.step i s).ms = none ∨ ((X86.step i s).rip = s.rip ∧ (X86.step i s).mem = s.mem) := by
  obtain ⟨op, len⟩ := i
  simp only at h
  subst h
  by_cases can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  · left; rw [ret_step s live len can]; exact live
  · right
    simp [X86.step, Cpu.stopped, live, can, Cpu.readMem, Cpu.halt, Op.lockIllegal]

/-! ## The local call -/

section
variable {Args : Type}

/-- **Local call.** A caller at a live state `s` fetches a `call` instruction `i`. The
callee is routine `r` under `Machine.machine`, with contract `spec`, memory `mc` and
arguments `a`, and `EqualAt` holds there (from its `equal`, or from an induction
hypothesis when the callee is the caller itself). The caller gives the callee's
admissible entry `e` at the state after the `call`, and that no `ret` sits at the
return address.

Then the run goes from `s` through the `call` and the whole callee to its final state
`f`: balanced, so a caller at depth `d` is again at depth `d`; the callee's `Exec` with
its trace, its `Guarantees` and `Returned`; and `f` is live with the text loaded. -/
theorem call {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {boundOf : Bytes → Args → Nat} {mc : Bytes} {a : Args}
    (eq : EqualAt spec .x86_64 stepBound (Machine.machine r argsOf boundOf spec.readable spec.writable) mc a)
    {link : Link} {s : Cpu} {i : Instr} (live : s.ms = none) (fetched : fetchLinked link s = some i)
    (isCallI : isCall i = true) (e : Env) (hlink : e.link = link) (hcpu : e.cpu = X86.step i s)
    (adm : (Machine.machine r argsOf boundOf spec.readable spec.writable).admissible e mc a)
    (notRet : ∀ t : Cpu, t.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) → TextLoaded link t.mem →
      ∀ j, fetchLinked link t = some j → Crypto.X86_64.isReturn j = false) :
    ∃ trace f run, Ssz.X86_64.Run link s ((s.rip, i) :: trace) f ∧
      (∀ d rest, closes d (((s.rip, i) :: trace) ++ rest) = closes d rest) ∧
      Ssz.X86_64.Run link e.cpu trace f ∧ closes 0 trace = true ∧ run = project e f trace ∧
      Exec e f run ∧
      spec.Guarantees .x86_64 stepBound (stack e) mc a run ∧ Returned e f ∧
      f.ms = none ∧ TextLoaded link f.mem := by
  obtain ⟨⟨f, run, ex⟩, guar⟩ := eq e adm
  obtain ⟨G, R⟩ := guar f run ex
  obtain ⟨trace, hrun, hcl, hr⟩ := id ex
  have A := adm.1
  have rn : Ssz.X86_64.Run link e.cpu trace f := hlink ▸ hrun
  have full : Ssz.X86_64.Run link s ((s.rip, i) :: trace) f := .step live fetched (hcpu ▸ rn)
  have bal : ∀ d rest, closes d (((s.rip, i) :: trace) ++ rest) = closes d rest := by
    intro d rest
    have ret : Crypto.X86_64.isReturn i = false := by
      cases h : Crypto.X86_64.isReturn i
      · rfl
      · have := isReturn_op h
        obtain ⟨op, len⟩ := i
        simp only at this
        subst this
        simp [isCall] at isCallI
    rw [List.cons_append, closes_call d _ i _ ret isCallI, show d + 1 = 0 + (d + 1) by omega]
    exact closes_finished trace 0 d rest hcl
  -- the code bytes keep their values
  have same : ∀ p : Val, (p - link.base).toNat < textSize → f.mem.read p = e.cpu.mem.read p := by
    intro p hp
    have code_p : code e.link p := Or.inl (hlink ▸ hp)
    have nw : ¬spec.writable mc a p := fun w => A.dataApart p w code_p
    have ns : ¬stack e p := fun st => (A.stackApart p st).1 code_p
    have u := G.unchanged p nw ns
    rw [hr] at u
    simp only [project] at u
    rw [u, A.memory]
  have text : TextLoaded link f.mem := TextLoaded.frame same (hlink ▸ A.loaded.text)
  have fl : f.ms = none := by
    obtain ⟨pre, t, j, _, lt, fe, rj, fo, _⟩ := last_ret rn 0 hcl
    rcases ret_cases t lt j (isReturn_op rj) with h | ⟨hrip, hmem⟩
    · rw [fo]; exact h
    · exfalso
      have tt : TextLoaded link t.mem := by rw [← hmem, ← fo]; exact text
      have trip : t.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by rw [← hrip, ← fo]; exact R.1
      have := notRet t trip tt j fe
      rw [rj] at this
      cases this
  exact ⟨trace, f, run, full, bal, rn, hcl, hr, ex, G, R, fl, text⟩

end

/-! ## Projections of a caller run around a callee -/

theorem foldl_max_ge (f : Cpu × Instr → Nat) :
    ∀ (obs : List (Cpu × Instr)) (acc : Nat), acc ≤ obs.foldl (fun a x => max a (f x)) acc ∧
      ∀ x ∈ obs, f x ≤ obs.foldl (fun a x => max a (f x)) acc
  | [], _ => ⟨Nat.le_refl _, fun _ h => by simp at h⟩
  | y :: obs, acc => by
    obtain ⟨h1, h2⟩ := foldl_max_ge f obs (max acc (f y))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

/-- Every sampled RSP is within the stack use. -/
theorem le_stackUse (e : Env) (obs : List (Cpu × Instr)) :
    ∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ stackUse e obs :=
  (foldl_max_ge _ obs 0).2

/-- A byte of an access of a run is a stack byte, a code byte, or one of the run's data bytes. -/
theorem byte_cases (e : Env) (w : Bool) (obs : List (Cpu × Instr)) (acc : Crypto.ARM64.Imported.DataAccess)
    (h : acc ∈ accessList obs) (hw : acc.write = w) (j : Nat) (hj : j < acc.bytes) :
    stack e (acc.address + BitVec.ofNat 64 j) ∨ code e.link (acc.address + BitVec.ofNat 64 j) ∨
      acc.address + BitVec.ofNat 64 j ∈ dataBytes e w obs := by
  by_cases hs : stack e (acc.address + BitVec.ofNat 64 j)
  · exact .inl hs
  · by_cases hc : code e.link (acc.address + BitVec.ofNat 64 j)
    · exact .inr (.inl hc)
    · refine .inr (.inr ?_)
      simp only [dataBytes, List.mem_filter, List.mem_flatMap, accessBytes, List.mem_map, List.mem_range,
        beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨⟨acc, ⟨h, hw⟩, j, hj, rfl⟩, hs, hc⟩

end Ssz.X86_64.LocalCall
