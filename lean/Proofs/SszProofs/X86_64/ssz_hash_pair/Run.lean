import SszProofs.X86_64.ssz_hash_pair.Post

/-! The whole run of `ssz_hash_pair`: ENTER and the copies, the call, the callee,
LEAVE and `ret`, as one finished run, and its observed states. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair

theorem pre_plain : ∀ x ∈ pre, Crypto.X86_64.isReturn x = false ∧ isCall x = false := by
  rw [pre_split]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact enter_plain 8 4 x hx
  · exact body_plain x hx

theorem post_plain : ∀ x ∈ post, Crypto.X86_64.isReturn x = false ∧ isCall x = false := by
  decide

/-- The trace of the whole run from its parts. -/
def wholeTrace (link : Link) (t1 w : Cpu) (preT shaT postT : List (Val × Instr)) : List (Val × Instr) :=
  preT ++ (t1.rip, call link) :: (shaT ++ postT ++ [(w.rip, retI)])

theorem plain_trace {t : List (Val × Instr)} {code : List Instr} (h : t.map Prod.snd = code)
    (plain : ∀ x ∈ code, Crypto.X86_64.isReturn x = false ∧ isCall x = false) :
    ∀ x ∈ t, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
  intro x hx
  apply plain
  rw [← h]
  exact List.mem_map_of_mem hx

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem whole : ∃ U shaT preT postT, ShaPart e.link (T2 (e := e)) U (msg m a) shaT ∧
    preT.map Prod.snd = pre ∧ postT.map Prod.snd = post ∧
    Ssz.X86_64.Run e.link e.cpu (wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT) (postF U) ∧
    closes 0 (wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT) = true := by
  obtain ⟨preT, preRun, preInstr⟩ := h.pre_run
  obtain ⟨U, shaT, sp⟩ := sha_part h.adm.valid h.caller_entry
  obtain ⟨postT, postRun, postInstr⟩ := h.post_run sp.result
  refine ⟨U, shaT, preT, postT, sp, preInstr, postInstr, ?_, ?_⟩
  · obtain ⟨l1, p1, -⟩ := h.t1_facts
    have fetched : fetchLinked e.link (T1 (e := e)) = some (call e.link) :=
      fetchLinked_of_fetch (fetch_at e.link _ hash_pair callOffset (call e.link) h.text_t1 hp_member p1 (by decide +kernel)
        (located _ (by decide +kernel)) (call_instr _) (by show callOffset + 5 ≤ hash_pair.bytes.size; decide +kernel))
    apply preRun.append
    have r := sp.run.append (postRun.append (h.ret_run sp.result))
    rw [← List.append_assoc] at r
    exact .step l1 fetched r
  · unfold wholeTrace
    rw [closes_plain 0 preT _ (plain_trace preInstr pre_plain), closes_call 0 _ _ _ rfl rfl, List.append_assoc,
      sp.closes 0, closes_plain 0 postT _ (plain_trace postInstr post_plain)]
    rfl

omit h in
theorem whole_observe {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    observe e.cpu ((wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).map Prod.snd) =
      observe e.cpu pre ++ ((T1 (e := e)), call e.link) ::
        (observe (T2 (e := e)) (shaT.map Prod.snd) ++ observe U post ++ [(postW U, retI)]) := by
  unfold wholeTrace
  simp only [List.map_append, List.map_cons, preInstr, postInstr, List.map_nil]
  rw [observe_append]
  congr 1
  show (T1 (e := e), call e.link) :: observe (T2 (e := e)) _ = _
  congr 1
  rw [List.append_assoc, observe_append, Run.final sp.run, observe_append,
    show runBlock post U = postW U by rw [post_split]; rfl, ← List.append_assoc]
  rfl

end Setup

end Ssz.X86_64.ssz_hash_pair
