import SszProofs.ARM64.LocalCall
import SszProofs.ARM64.Projection
import SszProofs.ARM64.KeepWalk

/-!
Shared pieces of the joint proof of `ssz_level_leaf`, `ssz_subtree_root` and
`ssz_level_root` (MerkleRec).

- `Inner e' e`: an environment with the same images and a stack grant inside
  that of `e` (a callee's, or the same call with a smaller grant). The
  projection of a run under `e` is that under `e'` with the bytes of the larger
  stack dropped (`dataBytes_inner`); calls are the same (`calls_inner`).
- `Good`: the guarantees a list of events meets towards a caller (reads, writes,
  calls, stack), closed under `++` (`Good.append`).
- `local_call_walk`: `local_call` that also gives the callee's walk, so
  `PermInv` follows (`DWalk.permInv`).
- `withStack`: a contract with another stack bound and callee list;
  `equalAt_lift` lifts `EqualAt` from a smaller stack grant to the contract's.
-/

namespace Ssz.ARM64.Contract

open Arm64 Crypto.ARM64.Imported Ssz.ARM64

set_option maxRecDepth 100000

/-! ## Inner environments -/

structure Inner (e' e : Env) : Prop where
  base : e'.base = e.base
  sha : e'.sha = e.sha
  sub : ∀ p, stack e' p → stack e p

theorem Inner.own {e' e : Env} (h : Inner e' e) : own e' = own e := by
  funext ev; simp only [Contract.own, h.sha]

theorem Inner.image {e' e : Env} (h : Inner e' e) (p : Address) : image e' p ↔ image e p := by
  simp only [Contract.image, h.base, h.sha]

theorem dataBytes_inner {e' e : Env} (h : Inner e' e) (w : Bool) (evs : List Event) :
    dataBytes e w evs = (dataBytes e' w evs).filter (fun p => !decide (stack e p)) := by
  simp only [dataBytes, h.own, List.filter_filter]
  apply List.filter_congr
  intro p _
  have hi := h.image p
  by_cases hs : stack e p
  · simp [hs]
  · have hs' : ¬stack e' p := fun q => hs (h.sub p q)
    by_cases hm : Contract.image e p
    · simp [hs, hs', hm, hi.mpr hm]
    · have hm' : ¬Contract.image e' p := fun q => hm (hi.mp q)
      simp [hs, hs', hm, hm']

theorem mem_dataBytes_inner {e' e : Env} (h : Inner e' e) {w : Bool} {evs : List Event} {p : Address} :
    p ∈ dataBytes e w evs ↔ p ∈ dataBytes e' w evs ∧ ¬stack e p := by
  rw [dataBytes_inner h, List.mem_filter]; simp

theorem calls_inner {e' e : Env} (h : Inner e' e) (evs : List Event) : calls e evs = calls e' evs := by
  have hc : calleeName e = calleeName e' := by funext t; simp only [calleeName, h.base, h.sha]
  simp only [calls, h.own, hc]

theorem Inner.refl (e : Env) : Inner e e := ⟨rfl, rfl, fun _ h => h⟩

/-! ## Appending -/

theorem dataBytes_append (e : Env) (w : Bool) (a b : List Event) :
    dataBytes e w (a ++ b) = dataBytes e w a ++ dataBytes e w b := by
  simp only [dataBytes, List.filter_append, List.flatMap_append]

theorem calls_append (e : Env) (a b : List Event) : calls e (a ++ b) = calls e a ++ calls e b := by
  simp only [calls, List.filter_append, List.filterMap_append]

theorem init_le_foldl_max (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have := ih (max init x); omega

theorem le_foldl_max (l : List Nat) (init v : Nat) (h : v ∈ l ∨ v = init) : v ≤ l.foldl max init := by
  induction l generalizing init with
  | nil =>
    rcases h with h | h
    · simp at h
    · rw [h]; exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have := init_le_foldl_max rest (max init x)
    rcases h with h | h
    · rcases List.mem_cons.mp h with h | h
      · subst h; omega
      · exact ih _ (Or.inl h)
    · subst h; omega

theorem stackUse_ge {e : Env} {evs : List Event} {ev : Event} (hev : ev ∈ evs) (ho : own e ev = true) :
    (e.state.sp - ev.low).toNat ≤ stackUse e evs := by
  unfold stackUse
  apply le_foldl_max
  left
  exact List.mem_map.mpr ⟨ev, List.mem_filter.mpr ⟨hev, ho⟩, rfl⟩

theorem stackUse_le {e : Env} {evs : List Event} {B : Nat}
    (h : ∀ ev ∈ evs, own e ev = true → (e.state.sp - ev.low).toNat ≤ B) : stackUse e evs ≤ B := by
  unfold stackUse
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro v hv
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hv
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hev
  exact h ev h1 h2

/-! ## Guarantees towards a caller -/

/-- The events `evs` of a caller with entry `e`, readable bytes `R`, writable bytes `W`,
callee names `names` and stack bound `B`. -/
structure Good (e : Env) (R W : Address → Prop) (names : List String) (B : Nat) (evs : List Event) : Prop where
  rd : ∀ p ∈ dataBytes e false evs, R p ∨ W p
  wr : ∀ p ∈ dataBytes e true evs, W p
  cl : ∀ c ∈ Contract.calls e evs, c ∈ names
  st : ∀ ev ∈ evs, own e ev = true → (e.state.sp - ev.low).toNat ≤ B

theorem Good.nil (e : Env) (R W : Address → Prop) (names : List String) (B : Nat) : Good e R W names B [] :=
  ⟨fun p hp => by simp [dataBytes] at hp, fun p hp => by simp [dataBytes] at hp,
    fun c hc => by simp [Contract.calls] at hc, fun ev hev => by simp at hev⟩

theorem Good.append {e : Env} {R W : Address → Prop} {names : List String} {B : Nat} {a b : List Event}
    (ga : Good e R W names B a) (gb : Good e R W names B b) : Good e R W names B (a ++ b) where
  rd p hp := by
    rw [dataBytes_append, List.mem_append] at hp
    exact hp.elim (ga.rd p) (gb.rd p)
  wr p hp := by
    rw [dataBytes_append, List.mem_append] at hp
    exact hp.elim (ga.wr p) (gb.wr p)
  cl c hc := by
    rw [calls_append, List.mem_append] at hc
    exact hc.elim (ga.cl c) (gb.cl c)
  st ev hev := by
    rw [List.mem_append] at hev
    exact hev.elim (ga.st ev) (gb.st ev)

theorem Good.mono {e : Env} {R W R' W' : Address → Prop} {names names' : List String} {B B' : Nat}
    {evs : List Event} (g : Good e R W names B evs) (hr : ∀ p, R p ∨ W p → R' p ∨ W' p) (hw : ∀ p, W p → W' p)
    (hn : ∀ c ∈ names, c ∈ names') (hb : B ≤ B') : Good e R' W' names' B' evs :=
  ⟨fun p h => hr p (g.rd p h), fun p h => hw p (g.wr p h), fun c h => hn c (g.cl c h),
    fun ev h o => Nat.le_trans (g.st ev h o) hb⟩

/-- The distance from a caller's entry SP to a point `k` bytes further below than a
callee's distance `d`. -/
theorem sub_shift {x y z : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) (hy : y = x - BitVec.ofNat 64 k)
    (hd : (y - z).toNat ≤ y.toNat) : (x - z).toNat = k + (y - z).toNat := by
  subst hy
  have hk' : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk x.isLt
  have hx := x.isLt
  have hz := z.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk'] at hd ⊢
  omega

/-- A callee's events, under its own entry `ec` one frame of `k` bytes below the
caller's SP: their stack depth from the caller's entry is `k` more. -/
theorem stack_callee {e ec : Env} {evs : List Event} {k Bc : Nat} (hin : Inner ec e) (hk : k ≤ e.state.sp.toNat)
    (hsp : ec.state.sp = e.state.sp - BitVec.ofNat 64 k) (hroom : Bc ≤ ec.state.sp.toNat)
    (hb : stackUse ec evs ≤ Bc) :
    ∀ ev ∈ evs, own e ev = true → (e.state.sp - ev.low).toNat ≤ k + Bc := by
  intro ev hev ho
  rw [← hin.own] at ho
  have h1 := Nat.le_trans (stackUse_ge hev ho) hb
  rw [sub_shift hk hsp (by omega)]
  omega

/-- A callee's projected run, seen from the caller: its guarantees towards the caller. -/
theorem Good.of_callee {e ec : Env} {evs : List Event} {R W Rc Wc : Address → Prop} {names namesc : List String}
    {k Bc B : Nat} (hin : Inner ec e)
    (reads : ∀ p ∈ dataBytes ec false evs, Rc p ∨ Wc p) (writes : ∀ p ∈ dataBytes ec true evs, Wc p)
    (callsOk : ∀ c ∈ calls ec evs, c ∈ namesc) (stackOk : stackUse ec evs ≤ Bc)
    (hr : ∀ p, Rc p ∨ Wc p → ¬stack e p → R p ∨ W p) (hw : ∀ p, Wc p → ¬stack e p → W p)
    (hn : ∀ c ∈ namesc, c ∈ names)
    (hk : k ≤ e.state.sp.toNat) (hsp : ec.state.sp = e.state.sp - BitVec.ofNat 64 k)
    (hroom : Bc ≤ ec.state.sp.toNat) (hB : k + Bc ≤ B) : Good e R W names B evs where
  rd p hp := by
    obtain ⟨h1, h2⟩ := (mem_dataBytes_inner hin).mp hp
    exact hr p (reads p h1) h2
  wr p hp := by
    obtain ⟨h1, h2⟩ := (mem_dataBytes_inner hin).mp hp
    exact hw p (writes p h1) h2
  cl c hc := by
    rw [calls_inner hin] at hc
    exact hn c (callsOk c hc)
  st ev hev ho := Nat.le_trans (stack_callee hin hk hsp hroom stackOk ev hev ho) hB

/-! ## Permissions across a walk -/

theorem DWalk.permInv {base sha : BitVec 64} {d : Nat} {s t : State} {evs : List Event}
    (w : DWalk base sha d s t evs) : PermInv s.mem t.mem := by
  induction w with
  | last _ _ _ _ => exact permInv_evalInst _ (fun _ => rfl) _ _
  | step _ _ _ _ ih => exact (permInv_evalInst _ (fun _ => rfl) _ _).trans ih

/-- `local_call` with the callee's walk. -/
theorem local_call_walk {Args : Type} {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat}
    {offset : Nat} {args : Args → List Nat} {base sha ret : BitVec 64} {t : State} {i : Instr}
    {stackBytes : Nat} {m : Bytes} {a : Args}
    (running : t.status = .Running) (fetched : (program base sha).fetchMem t.mem t.pc = some i)
    (isCall : callInstr i = true)
    (callee : EqualAt spec stepBound (machine spec offset args) (calleeEnv base sha i t stackBytes) m a) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha i t :: evs) ∧
      DWalk base sha 0 (calleeEnv base sha i t stackBytes).state f evs ∧
      spec.Guarantees .arm64 stepBound (stack (calleeEnv base sha i t stackBytes)) m a
        (project (calleeEnv base sha i t stackBytes) f evs) ∧
      Returned (calleeEnv base sha i t stackBytes) f := by
  obtain ⟨⟨f, run, evs, walk, hrun⟩, all⟩ := callee
  obtain ⟨g, r⟩ := all f run ⟨evs, walk, hrun⟩
  subst hrun
  exact ⟨f, evs, Seg.call running fetched isCall walk.retSeg, walk, g, r⟩

/-! ## Another stack bound -/

/-- The contract `spec` with stack bound `B` and callee list `names`. -/
def withStack {Args : Type} (spec : Ssz.Contract.Spec Args) (B : Bytes → Args → Nat) (names : List String) :
    Ssz.Contract.Spec Args :=
  { spec with stackBound := fun _ m a => B m a, callees := names }

/-- `EqualAt` under a smaller stack grant gives `EqualAt` under the contract's. -/
theorem equalAt_lift {Args : Type} {spec : Ssz.Contract.Spec Args} {B : Bytes → Args → Nat} {names : List String}
    {st st' : Bytes → Args → Nat} {offset : Nat} {args : Args → List Nat} {e : Env} {m : Bytes} {a : Args}
    (adm : (machine spec offset args).admissible e m a) (hB : B m a ≤ spec.stackBound .arm64 m a)
    (hn : ∀ c ∈ names, c ∈ spec.callees) (hs : st' m a ≤ st m a)
    (h : EqualAt (withStack spec B names) st' (machine (withStack spec B names) offset args)
      { e with stackBytes := B m a } m a) :
    EqualAt spec st (machine spec offset args) e m a := by
  have adm' : Admissible offset (args a) (B m a) (spec.readable m a) (spec.writable m a)
      { e with stackBytes := B m a } m := by
    have A : Admissible offset (args a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m := adm
    have sub : ∀ p, stack { e with stackBytes := B m a } p → stack e p := by
      intro p hp; unfold stack at hp ⊢; simp only at hp; rw [A.stackBytes]; omega
    exact { linked := A.linked, placed := A.placed, running := A.running, pc := A.pc, memory := A.memory,
            argRegs := A.argRegs, argFit := A.argFit, spAligned := A.spAligned, stackBytes := rfl,
            stackRoom := Nat.le_trans hB A.stackRoom,
            stackApart := fun p hp => A.stackApart p (sub p hp), dataApart := A.dataApart,
            stackPerm := fun p hp => A.stackPerm p (sub p hp), readPerm := A.readPerm, writePerm := A.writePerm }
  have hin : Inner { e with stackBytes := B m a } e :=
    ⟨rfl, rfl, fun p hp => by
      have A : Admissible offset (args a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m := adm
      unfold stack at hp ⊢; simp only at hp; rw [A.stackBytes]; omega⟩
  obtain ⟨⟨f, run, evs, walk, hrun⟩, all⟩ := h
  refine ⟨⟨f, project e f evs, evs, walk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', walk', rfl⟩
  obtain ⟨g, r⟩ := all f' (project { e with stackBytes := B m a } f' evs') ⟨evs', walk', rfl⟩
  refine ⟨?_, r⟩
  exact
    { result := g.result
      writes := fun p hp => g.writes p ((mem_dataBytes_inner hin).mp hp).1
      reads := fun p hp => g.reads p ((mem_dataBytes_inner hin).mp hp).1
      unchanged := fun p hw hs => g.unchanged p hw (fun q => hs (hin.sub p q))
      rollback := g.rollback
      calls := fun c hc => hn c (g.calls c (by
        erw [project_calls] at hc ⊢
        rw [← calls_inner hin]
        exact hc))
      stack := Nat.le_trans g.stack hB
      steps := Nat.le_trans g.steps hs }

end Ssz.ARM64.Contract
