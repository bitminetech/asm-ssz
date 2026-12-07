import SszProofs.X86_64.ssz_deserialize.Leave
import SszProofs.X86_64.ssz_deserialize.PubHead
import SszProofs.X86_64.MerkleRecPub3

/-! The LEAVE and return instructions have the same observations for two public entries. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.DeSer (dsr l_leave_r l_ret_r rebuild_block piece_trace_eq)
open Ssz.X86_64.ssz_level_root (retI)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem post_x {f : Cpu} (hf : Exit e 0x2c1 f) :
    ∃ tr W, SPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcOf dsr e.link 0x2cf ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem ∧ tr.map Prod.snd = leaveCode 0x48 4 := by
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  obtain ⟨T, R', E⟩ := rebuild_block dsr (by simp [routines]) e.link 0x2c1 (leaveCode 0x48 4) l_leave_r f hf.rip
    (leave_straight f hf.live _ _ _ hf.text)
  obtain rfl := piece_trace_eq P R' (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, E⟩

end Setup

/-- From the two exits at label 90: LEAVE and `ret`. -/
theorem tail_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    {g₁ g₂ : Cpu}
    (x₁ : Exit e₁ 0x2c1 g₁) (x₂ : Exit e₂ 0x2c1 g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, E₁⟩ := h₁.post_x x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, E₂⟩ := h₂.post_x x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run dsr (by simp [routines]) e₁.link 0x2cf retI l_ret_r W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run dsr (by simp [routines]) e₂.link 0x2cf retI l_ret_r W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E₁ E₂
    (fun i hi => (leave_plain _ _ i hi).2) (by
      rw [leave_access g₁ x₁.live, leave_access g₂ x₂.live, x₁.rsp, x₂.rsp, sp])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

end Ssz.X86_64.ssz_deserialize
