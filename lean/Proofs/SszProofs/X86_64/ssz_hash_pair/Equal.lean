import SszProofs.X86_64.ssz_hash_pair.Trace

/-! `Ssz.X86_64.ssz_hash_pair.equal`: the x86-64 `ssz_hash_pair` meets its contract
`Ssz.Contract.HashPair.spec` (ARCHITECTURE.md section 8), and its trace depends only
on public data (`Spec.PublicTrace`). -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair
open Crypto.ARM64.Imported (DataAccess)

/-- The instruction bound: 28 instructions to the call, the call, `crypto_sha256` on
64 bytes, 8 instructions after it, and `ret`. -/
def stepBound (_ : Bytes) (_ : Args) : Nat := 38 + Crypto.X86_64.callSteps 64

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Every finished run of an admissible entry is the run of `whole`. -/
theorem exec_eq {f : Cpu} {run : Ssz.Contract.Run} (ex : Exec e f run) :
    ∃ U shaT preT postT, ShaPart e.link (T2 (e := e)) U (msg m a) shaT ∧
      preT.map Prod.snd = pre ∧ postT.map Prod.snd = post ∧ f = postF U ∧
      run = project e (postF U) (wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT) := by
  obtain ⟨trace, r, c, rfl⟩ := ex
  obtain ⟨U, shaT, preT, postT, sp, preInstr, postInstr, r', c'⟩ := h.whole
  obtain ⟨rfl, rfl⟩ := finished_unique r c r' c'
  exact ⟨U, shaT, preT, postT, sp, preInstr, postInstr, rfl, rfl⟩

/-- Each data byte of the run outside the stack and the code is readable or writable,
by direction. -/
theorem access_ok {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) (w : Bool) (p : Address)
    (hp : p ∈ dataBytes e w (observe e.cpu ((wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).map Prod.snd))) :
    if w then writable m a p else readable m a p := by
  obtain ⟨⟨acc, hacc, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
  rw [h.whole_access sp preInstr postInstr] at hacc
  subst hw
  simp only [fullAccess, List.append_eq, List.mem_append] at hacc
  rcases hacc with (((hf | hb) | hf) | hs) | hf
  · exact absurd (h.frame_stack acc (List.mem_of_mem_take hf) j hj) ns
  · exact h.body_ok_access acc hb j hj
  · exact absurd (h.frame_stack acc (List.mem_of_mem_drop (List.mem_of_mem_take hf)) j hj) ns
  · rcases h.sha_ok_access acc hs j hj with s | c | ok
    · exact absurd s ns
    · exact absurd c nc
    · exact ok
  · exact absurd (h.frame_stack acc (List.mem_of_mem_drop hf) j hj) ns

theorem guarantees {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    spec.Guarantees .x86_64 stepBound (stack e) m a
      (project e (postF U) (wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT)) := by
  obtain ⟨-, -, rax, -, mf⟩ := h.f_facts sp.result
  refine ⟨?result, ?writes, ?reads, ?unchanged, ?rollback, ?calls, ?stack, ?steps⟩
  case result =>
    refine ⟨by simp [project, rax]; rfl, ?_⟩
    show rootAt (postF U).mem.read a.out = _
    rw [mf]
    apply root_of_digest U.mem a.out _ _ (pair_size m a.left a.right)
    have := sp.result.digest
    rwa [h.t2_rsi] at this
  case writes =>
    intro p hp
    have := h.access_ok sp preInstr postInstr true p hp
    simpa [spec] using this
  case reads =>
    intro p hp
    have := h.access_ok sp preInstr postInstr false p hp
    exact Or.inl (by simpa [spec] using this)
  case unchanged =>
    intro p nw ns
    show (postF U).mem.read p = m p
    rw [mf]
    rw [h.stack_iff] at ns
    exact h.u_data sp.result p (by omega) nw
  case rollback =>
    intro _ p hp
    exact absurd hp id
  case calls =>
    intro c hc
    simp only [project, h.whole_calls sp preInstr postInstr, List.mem_singleton] at hc
    simp [spec, hc]
  case stack =>
    exact stackUse_le e _ 576 (h.whole_stack sp preInstr postInstr)
  case steps =>
    exact Nat.le_of_eq (whole_steps sp preInstr postInstr)

theorem returned {U : Cpu} (sp : Crypto.X86_64.CallResult (T2 (e := e)) U (msg m a))
    (df : (postF U).flags.df = false) : Returned e (postF U) := by
  obtain ⟨rip, rsp, -, saved, -⟩ := h.f_facts sp
  exact ⟨rip, rsp, saved, df⟩

end Setup


/-- `ssz_hash_pair` on x86-64 meets its contract: from every admissible entry that
meets the entry conditions, the call finishes, every finished run meets the
guarantees of section 8, and the call returns under the System V ABI. -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  obtain ⟨U, shaT, preT, postT, sp, preInstr, postInstr, r, c⟩ := h.whole
  refine ⟨⟨_, _, _, r, c, rfl⟩, ?_⟩
  intro f run ex
  have df := ex.df h.adm.direction
  obtain ⟨U', shaT', preT', postT', sp', preInstr', postInstr', rfl, rfl⟩ := h.exec_eq ex
  exact ⟨h.guarantees sp' preInstr' postInstr', h.returned sp'.result df⟩

theorem readLE_congr (m₁ m₂ : Bytes) : ∀ (x n : Nat), (∀ i < n, m₁ (addr (x + i)) = m₂ (addr (x + i))) →
    readLE m₁ x n = readLE m₂ x n
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    simp only [readLE, byteAt, h0]
    rw [readLE_congr m₁ m₂ (x + 1) n (fun i hi => by rw [show x + 1 + i = x + (i + 1) by omega]; exact h _ (by omega))]

/-- The `sha` address depends only on the readable bytes `ctx.sha`. -/
theorem sha_congr {m₁ m₂ : Bytes} {a : Args} (fits : a.ctx + 64 ≤ 2 ^ 64)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) : sha m₁ a = sha m₂ a := by
  unfold sha ctxSha u64At
  apply readLE_congr
  intro i hi
  apply same
  refine Or.inl ⟨?_, ?_⟩ <;> simp only [addr] <;> rw [toNat_ofNat_lt (by omega)] <;> omega

/-- `ssz_hash_pair` on x86-64: reads, writes, callees and the instruction count are
the same for two entries with the same public state and the same readable bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  obtain ⟨U₁, shaT₁, preT₁, postT₁, sp₁, pre₁, post₁, rfl, rfl⟩ := h₁.exec_eq ex₁
  obtain ⟨U₂, shaT₂, preT₂, postT₂, sp₂, pre₂, post₂, rfl, rfl⟩ := h₂.exec_eq ex₂
  have shaEq : sha m₁ a = sha m₂ a := sha_congr h₁.ctxFits (fun p hp => agree p hp id)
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
