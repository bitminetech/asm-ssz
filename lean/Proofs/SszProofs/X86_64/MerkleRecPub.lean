import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecDefs
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! Pieces of the two-run (relational) proof of `publicTrace` for the three recursive Merkle
helpers, shared by every call site.

- `SameRun r₁ r₂`: the four fields that `Spec.PublicTrace` compares.
- `SameObs e₁ e₂ o₁ o₂`: two parts of two runs give the same data bytes (both directions)
  and the same callee names. `SameObs.append` composes parts, `SameObs.of_access` turns one
  equal access list (a local block) into `SameObs`, `SameObs.call` turns the `call` and two
  callee runs with `SameRun` projections into `SameObs` of the caller: the callee's stack lies
  in the caller's stack (`dataBytes_sub`), so the caller's data bytes are a filter of the
  callee's.
- `ssz_hash_pair.publicTrace_ctx`: the trace of `ssz_hash_pair` depends only on the 8 bytes
  `ctx.sha`; the `sha` input bytes, which every hash call rewrites with contents the contract
  does not state, are not needed. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

/-- The four fields of two runs that `Spec.PublicTrace` compares. -/
def SameRun (r₁ r₂ : Ssz.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧ r₁.steps = r₂.steps

/-- Two parts of two runs: the same data bytes in both directions and the same callee names. -/
def SameObs (e₁ e₂ : Env) (o₁ o₂ : List (Cpu × Instr)) : Prop :=
  (∀ w, dataBytes e₁ w o₁ = dataBytes e₂ w o₂) ∧ Machine.calls e₁.link o₁ = Machine.calls e₂.link o₂

theorem SameObs.nil (e₁ e₂ : Env) : SameObs e₁ e₂ [] [] :=
  ⟨fun _ => by simp [dataBytes, accessList], by simp [Machine.calls]⟩

theorem SameObs.append {e₁ e₂ : Env} {o₁ o₂ p₁ p₂ : List (Cpu × Instr)} (h : SameObs e₁ e₂ o₁ o₂)
    (k : SameObs e₁ e₂ p₁ p₂) : SameObs e₁ e₂ (o₁ ++ p₁) (o₂ ++ p₂) :=
  ⟨fun w => by rw [dataBytes_append, dataBytes_append, h.1 w, k.1 w],
    by rw [calls_append, calls_append, h.2, k.2]⟩

/-- The public parts of two entries that the projection uses. -/
structure SameEnv (e₁ e₂ : Env) : Prop where
  link : e₁.link = e₂.link
  rsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp
  bound : e₁.bound = e₂.bound

theorem SameEnv.of_public {e₁ e₂ : Env} (h : SamePublic e₁ e₂) : SameEnv e₁ e₂ :=
  ⟨h.1, h.2.2.2.1, h.2.1⟩

theorem SameEnv.stack {e₁ e₂ : Env} (h : SameEnv e₁ e₂) (p : Address) : stack e₁ p ↔ stack e₂ p := by
  unfold Machine.stack stackLow; rw [h.rsp, h.bound]

/-- Two parts with one access list and the same callee names. -/
theorem SameObs.of_access {e₁ e₂ : Env} (h : SameEnv e₁ e₂) {o₁ o₂ : List (Cpu × Instr)}
    (ha : accessList o₁ = accessList o₂) (hc : Machine.calls e₁.link o₁ = Machine.calls e₂.link o₂) :
    SameObs e₁ e₂ o₁ o₂ :=
  ⟨fun w => dataBytes_congr h.link h.rsp h.bound ha w, hc⟩

/-- The caller's data bytes of a callee part: the callee's, without the caller's stack. -/
theorem dataBytes_sub {e ce : Env} (hl : ce.link = e.link) (sub : ∀ p, stack ce p → stack e p) (w : Bool)
    (o : List (Cpu × Instr)) :
    dataBytes e w o = (dataBytes ce w o).filter (fun p => !decide (stack e p)) := by
  unfold dataBytes
  rw [List.filter_filter, hl]
  apply List.filter_congr
  intro p _
  by_cases s : stack e p
  · simp [s]
  · have : ¬stack ce p := fun c => s (sub p c)
    simp [s, this]

theorem dataBytes_cons (e : Env) (w : Bool) (x : Cpu × Instr) (o : List (Cpu × Instr)) :
    dataBytes e w (x :: o) = dataBytes e w [x] ++ dataBytes e w o := by
  rw [← dataBytes_append]; rfl

theorem calls_cons (link : Link) (x : Cpu × Instr) (o : List (Cpu × Instr)) :
    Machine.calls link (x :: o) = Machine.calls link [x] ++ Machine.calls link o := by
  rw [← calls_append]; rfl

/-- A `call` and its callee run: `SameObs` of the caller from `SameRun` of the callee runs. -/
theorem SameObs.call {e₁ e₂ ce₁ ce₂ : Env} (h : SameEnv e₁ e₂) (hc : SameEnv ce₁ ce₂)
    (hl₁ : ce₁.link = e₁.link) (hl₂ : ce₂.link = e₂.link)
    (cs₁ : ∀ p, stack ce₁ p → stack e₁ p) (cs₂ : ∀ p, stack ce₂ p → stack e₂ p)
    {s₁ s₂ : Cpu} {i₁ i₂ : Instr} (ha : accessOf i₁ s₁ = accessOf i₂ s₂)
    (hn : callName e₁.link s₁ i₁ = callName e₂.link s₂ i₂)
    {f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)} (same : SameRun (project ce₁ f₁ t₁) (project ce₂ f₂ t₂)) :
    SameObs e₁ e₂ ((s₁, i₁) :: observe ce₁.cpu (t₁.map Prod.snd)) ((s₂, i₂) :: observe ce₂.cpu (t₂.map Prod.snd)) := by
  obtain ⟨hR, hW, hC, -⟩ := same
  refine ⟨fun w => ?_, ?_⟩
  · have a1 : accessList [(s₁, i₁)] = accessList [(s₂, i₂)] := by simp [accessList, ha]
    rw [dataBytes_cons e₁ w (s₁, i₁), dataBytes_cons e₂ w (s₂, i₂), dataBytes_congr h.link h.rsp h.bound a1 w,
      dataBytes_sub hl₁ cs₁ w (observe ce₁.cpu (t₁.map Prod.snd)), dataBytes_sub hl₂ cs₂ w (observe ce₂.cpu (t₂.map Prod.snd))]
    have hd : dataBytes ce₁ w (observe ce₁.cpu (t₁.map Prod.snd)) = dataBytes ce₂ w (observe ce₂.cpu (t₂.map Prod.snd)) := by
      cases w
      · exact hR
      · exact hW
    rw [hd]
    congr 1
    apply List.filter_congr
    intro p _
    simp only [decide_eq_decide.mpr (h.stack p)]
  · rw [calls_cons e₁.link (s₁, i₁), calls_cons e₂.link (s₂, i₂)]
    have c1 : Machine.calls e₁.link [(s₁, i₁)] = Machine.calls e₂.link [(s₂, i₂)] := by
      unfold Machine.calls; simp only [List.filterMap_cons, List.filterMap_nil, hn]
    have c2 : Machine.calls e₁.link (observe ce₁.cpu (t₁.map Prod.snd)) =
        Machine.calls e₂.link (observe ce₂.cpu (t₂.map Prod.snd)) := by
      rw [← hl₁, ← hl₂]; exact hC
    rw [c1, c2]

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair

/-- `ssz_hash_pair`'s trace depends only on the public entry state and the 8 bytes `ctx.sha`. -/
theorem publicTrace_ctx {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {f₁ f₂ : Cpu} {r₁ r₂ : Ssz.Contract.Run}
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a) (adm₁ : machine.admissible e₁ m₁ a)
    (adm₂ : machine.admissible e₂ m₂ a) (same : MerkleRec.SameEnv e₁ e₂)
    (agree : ∀ p, Within (a.ctx + 32) 8 p → m₁ p = m₂ p) (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) :
    MerkleRec.SameRun r₁ r₂ := by
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hr, hb⟩ := same
  obtain ⟨U₁, shaT₁, preT₁, postT₁, sp₁, pre₁, post₁, rfl, rfl⟩ := h₁.exec_eq ex₁
  obtain ⟨U₂, shaT₂, preT₂, postT₂, sp₂, pre₂, post₂, rfl, rfl⟩ := h₂.exec_eq ex₂
  have fits := h₁.ctxFits
  have shaEq : sha m₁ a = sha m₂ a := by
    unfold sha ctxSha u64At
    apply readLE_congr
    intro i hi
    apply agree
    refine ⟨?_, ?_⟩ <;> simp only [addr] <;> rw [toNat_ofNat_lt (by omega)] <;> omega
  have ctx : Crypto.X86_64.SameContext (Setup.T2 (e := e₁)) (Setup.T2 (e := e₂)) (msg m₁ a) (msg m₂ a) := {
    input := by rw [h₁.t2_rdi, h₂.t2_rdi, shaEq]
    output := by rw [h₁.t2_rsi, h₂.t2_rsi]
    stack := by rw [h₁.t2_facts.2.2.1, h₂.t2_facts.2.2.1, hr]
    link := by
      rw [h₁.t2_facts.2.2.2.2, h₂.t2_facts.2.2.2.2, h₁.t2_facts.2.2.1, h₂.t2_facts.2.2.1, load_store, load_store, hl]
    offset := rfl
    count := by rw [show (msg m₁ a).bytes.size = 64 from pair_size _ _ _, show (msg m₂ a).bytes.size = 64 from pair_size _ _ _] }
  have events := Crypto.X86_64.same_call_events (base := e₁.link.sha) ctx
  have acc : accessList (observe e₁.cpu ((wholeTrace e₁.link (Setup.T1 (e := e₁)) (postW U₁) preT₁ shaT₁ postT₁).map Prod.snd)) =
      accessList (observe e₂.cpu ((wholeTrace e₂.link (Setup.T1 (e := e₂)) (postW U₂) preT₂ shaT₂ postT₂).map Prod.snd)) := by
    rw [h₁.whole_access sp₁ pre₁ post₁, h₂.whole_access sp₂ pre₂ post₂, events, hr, shaEq, hl]
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · simp only [project, h₁.whole_calls sp₁ pre₁ post₁, h₂.whole_calls sp₂ pre₂ post₂]
  · simp only [project, Setup.whole_steps sp₁ pre₁ post₁, Setup.whole_steps sp₂ pre₂ post₂]

end Ssz.X86_64.ssz_hash_pair
