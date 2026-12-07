import SszProofs.RISCV64.ssz_decode_value.PubDef

/-! The step count and the calls of a finished run from its accesses (P0).

Every executed instruction has exactly one instruction fetch in its accesses, and it is a call
exactly when the fetched address holds a listed call. So for a finished run (`Done`) the step
count is the number of fetches in its accesses (`fetchCount`) and the number of calls is the
number of call fetches (`callCount`). A `Seg` alone does not say this (its run statement is
about every finishing continuation, so it holds with any count when none exists), but every run
that is used for a trace is a `Done` or composes with one. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.RISCV64 (localAt Kind runWith runCall step Event)
open Ssz.RISCV64.Seg (Seg Done)

/-- The access is a fetch. -/
def isFetch : Access → Bool
  | .fetch _ _ => true
  | _ => false

/-- The access is the fetch of a listed call instruction. -/
def isCallAt (base : Addr) : Access → Bool
  | .fetch pc _ => match localAt (pc - base).toNat with
      | some op => decide (op.kind = .call)
      | none => false
  | _ => false

/-- The number of call fetches in an access list. -/
def callCount (base : Addr) (A : List Access) : Nat := (A.filter (isCallAt base)).length

theorem fetchCount_eq (A : List Access) : fetchCount A = (A.filter isFetch).length := by
  unfold fetchCount isFetch; rfl

theorem fetchCount_append (A B : List Access) : fetchCount (A ++ B) = fetchCount A + fetchCount B := by
  unfold fetchCount; rw [List.filter_append, List.length_append]

theorem callCount_append (base : Addr) (A B : List Access) :
    callCount base (A ++ B) = callCount base A + callCount base B := by
  unfold callCount; rw [List.filter_append, List.length_append]

theorem fetchCount_cons (x : Access) (A : List Access) :
    fetchCount (x :: A) = (if isFetch x = true then 1 else 0) + fetchCount A := by
  unfold fetchCount
  cases x <;> simp [List.filter_cons, isFetch] <;> omega

theorem callCount_cons (base : Addr) (x : Access) (A : List Access) :
    callCount base (x :: A) = (if isCallAt base x = true then 1 else 0) + callCount base A := by
  unfold callCount
  rw [List.filter_cons]
  by_cases h : isCallAt base x = true <;> simp [h] <;> omega

/-- A list of non-fetch accesses has no fetch and no call fetch. -/
theorem counts_nofetch (base : Addr) {A : List Access} (h : ∀ x ∈ A, isFetch x = false) :
    fetchCount A = 0 ∧ callCount base A = 0 := by
  induction A with
  | nil => exact ⟨rfl, rfl⟩
  | cons x A ih =>
    have hx := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hc : isCallAt base x = false := by cases x <;> simp_all [isFetch, isCallAt]
    rw [fetchCount_cons, callCount_cons, hx, hc]
    simp [this.1, this.2]

theorem data_nofetch (op : Ssz.RISCV64.Op) (s : CPU) : ∀ x ∈ op.dataAccesses s, isFetch x = false := by
  intro x hx
  unfold Ssz.RISCV64.Op.dataAccesses at hx
  split at hx
  · rename_i i
    have h2 : ∀ y ∈ i.op.accesses s, isFetch y = false := by
      intro y hy
      unfold Crypto.RISCV64.Op.accesses at hy
      split at hy <;> simp_all [isFetch]
    exact h2 x hx
  · simp at hx; subst hx; rfl
  · simp at hx

theorem obs_nofetch (i : Instruction) (s : CPU) : ∀ x ∈ i.op.accesses s, isFetch x = false := by
  intro y hy
  unfold Crypto.RISCV64.Op.accesses at hy
  split at hy <;> simp_all [isFetch]

theorem checked_counts {sb : Addr} {base : Addr} {s after : CPU} {trace : List Access} {ret : Bool}
    (hop : localAt (s.pc - base).toNat = none) (h : checkedStep sb s = some (after, trace, ret)) :
    fetchCount trace = 1 ∧ callCount base trace = 0 := by
  unfold checkedStep at h
  split at h
  · simp at h
  · rename_i i hi
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      have c0 := counts_nofetch base (obs_nofetch i s)
      unfold Instruction.observations
      rw [fetchCount_cons, callCount_cons, c0.1, c0.2]
      simp only [isFetch, isCallAt, hop]; simp
    · simp at h

/-- One executed instruction: one fetch, and a call fetch exactly for a call. -/
theorem step_counts {base : Addr} {s after : CPU} {trace : List Access} {kind : Kind}
    (h : step base s = some (after, trace, kind)) :
    fetchCount trace = 1 ∧ callCount base trace = if kind = .call then 1 else 0 := by
  unfold Ssz.RISCV64.step at h
  split at h
  · rename_i op hop
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hd := data_nofetch op s
      have c0 := counts_nofetch base hd
      unfold Ssz.RISCV64.Op.accesses
      rw [fetchCount_cons, callCount_cons, c0.1, c0.2]
      simp only [isFetch, isCallAt, hop]; simp
    · simp at h
  · rename_i hop
    split at h
    · generalize hr : checkedStep (shaBase base) s = r at h
      rcases r with _ | ⟨after', trace', returned⟩
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        have := checked_counts (base := base) hop hr
        refine ⟨this.1, ?_⟩
        rw [this.2]
        cases returned <;> simp
    · simp at h

theorem calls_cons (base : Addr) (ev : Event) (evs : List Event) :
    Machine.calls base (ev :: evs) = (if ev.2.1 = .call then [Machine.calleeName base ev.2.2.pc] else []) ++
      Machine.calls base evs := by
  unfold Machine.calls
  rw [List.filterMap_cons]
  by_cases h : ev.2.1 = .call <;> simp [h]

/-- The counts of a finished run. -/
theorem runWith_counts (base : Addr) : ∀ (fuel : Nat) (s : CPU) (depth : Nat) (r : CPU × List Event),
    runWith (step base) s depth fuel = some r →
    fetchCount (r.2.flatMap (·.1)) = r.2.length ∧ callCount base (r.2.flatMap (·.1)) = (Machine.calls base r.2).length := by
  intro fuel
  induction fuel with
  | zero => intro s depth r h; simp [runWith] at h
  | succ n ih =>
    intro s depth r h
    unfold runWith at h
    cases hs : step base s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, trace, kind⟩ := v
      rw [hs] at h
      dsimp only at h
      have sc := step_counts hs
      cases hd : nextDepth depth kind with
      | none =>
        rw [hd] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, calls_cons,
          Machine.calls, List.filterMap_nil]
        refine ⟨sc.1, ?_⟩
        rw [sc.2]; by_cases hk : kind = .call <;> simp [hk]
      | some d =>
        rw [hd] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        have IH := ih after d v hv
        simp only [List.flatMap_cons, List.length_cons, fetchCount_append, callCount_append, calls_cons]
        refine ⟨by rw [sc.1, IH.1]; omega, ?_⟩
        rw [sc.2, IH.2]
        by_cases hk : kind = .call <;> simp [hk]; omega

/-- **The counts of a finished run**: the step count is the number of fetches, the number of calls
is the number of call fetches. -/
theorem done_counts {base : Addr} {s out : CPU} {A : List Access} {n : Nat} {cs : List String}
    (h : Done base s out A n cs) : n = fetchCount A ∧ cs.length = callCount base A := by
  obtain ⟨evs, run, hA, hn, hc⟩ := h
  have := runWith_counts base n s 0 _ run
  simp only at this
  subst hA hn hc
  exact ⟨this.1.symm, this.2.symm⟩

end Ssz.RISCV64.ssz_decode_value.Pub
