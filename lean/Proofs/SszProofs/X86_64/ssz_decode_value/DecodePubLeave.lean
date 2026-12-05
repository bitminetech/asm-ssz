import SszProofs.X86_64.ssz_subtree_root.PubTwo
import SszProofs.X86_64.ssz_decode_value.Final
import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_level_root.Pub
import SszProofs.X86_64.MerkleRecPub3

/-! The LEAVE and return instructions have the same observations for two public entries. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.Contract.DecodeValue
open Ssz.X86_64.DeSer (rebuild_block piece_trace_eq)

private theorem post_instrs {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {f : Cpu}
    (hf : Exit e f) :
    ∃ tr W, DPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcOf dv e.link 2163 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem ∧ tr.map Prod.snd = leaveCode 0x78 4 := by
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  obtain ⟨T, R', E⟩ := rebuild_block dv member e.link 2149 (leaveCode 0x78 4) leave_listed f hf.rip
    (leave_straight f hf.live _ _ _ hf.text)
  obtain rfl := piece_trace_eq P R' (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, E⟩


/-- From the two exits at label 299: LEAVE and `ret`. -/
theorem leave_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, E₁⟩ := post_instrs h₁ x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, E₂⟩ := post_instrs h₂ x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run dv member e₁.link 2163 i2163 i2163_l W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run dv member e₂.link 2163 i2163 i2163_l W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E₁ E₂
    (fun i hi => (leave_plain _ _ i hi).2) (by
      rw [leave_access g₁ x₁.live, leave_access g₂ x₂.live, x₁.rsp, x₂.rsp, sp])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, i2163, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, i2163]

end Ssz.X86_64.ssz_decode_value.DecodePub
