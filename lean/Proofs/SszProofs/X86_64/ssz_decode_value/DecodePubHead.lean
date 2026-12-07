import SszProofs.X86_64.ssz_subtree_root.PubTwo
import SszProofs.X86_64.ssz_decode_value.DecodePubBase
import SszProofs.X86_64.ssz_decode_value.Pro

/-! The two measurement runs execute ENTER using the same stack addresses. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (rebuild_block piece_trace_eq)
open Ssz.X86_64.ssz_subtree_root (sameObs_block)

private theorem enter_trace {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) :
    ∃ tr u, DPiece e m a e.cpu u tr 7 ∧ AtE e u ∧ tr.map Prod.snd = enterCode 0x78 4 := by
  have room := h.room
  have big := h.big
  obtain ⟨tr, u, p, atE⟩ := h.enter
  obtain ⟨T, run, instrs⟩ := rebuild_block dv member e.link 0 (enterCode 0x78 4) enter_listed e.cpu h.pc0
    (enter_straight e.cpu h.adm.live 0x78 4 e.link h.adm.loaded.text (fun d hd₁ hd₂ => by
      have pos : e.cpu.regs.get .rsp - d = ssz_level_root.nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]
        simp
      rw [pos]
      exact h.textApart_stack _ (by omega) (by omega)))
  obtain rfl := piece_trace_eq p run (by rw [← List.length_map (f := Prod.snd) (as := T), instrs]; rfl)
  exact ⟨_, u, p, atE, instrs⟩

theorem enter_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) :
    ∃ t₁ u₁ t₂ u₂, DPiece e₁ m₁ a e₁.cpu u₁ t₁ 7 ∧ DPiece e₂ m₂ a e₂.cpu u₂ t₂ 7 ∧
      AtE e₁ u₁ ∧ AtE e₂ u₂ ∧
      SameObs e₁ e₂ (observe e₁.cpu (t₁.map Prod.snd)) (observe e₂.cpu (t₂.map Prod.snd)) := by
  obtain ⟨t₁, u₁, p₁, a₁, i₁⟩ := enter_trace h₁
  obtain ⟨t₂, u₂, p₂, a₂, i₂⟩ := enter_trace h₂
  refine ⟨_, _, _, _, p₁, p₂, a₁, a₂, sameObs_block (s₁ := e₁.cpu) (s₂ := e₂.cpu) E i₁ i₂
    (fun i hi => (enter_plain _ _ i hi).2) ?_⟩
  rw [enter_access e₁.cpu h₁.adm.live, enter_access e₂.cpu h₂.adm.live, E.rsp]

/-- The head uses the common argument addresses and stack pointer. -/
theorem head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) {u₁ u₂ : Cpu} (A₁ : AtE e₁ u₁) (A₂ : AtE e₂ u₂) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 15 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 15 ∧
      At74 e₁ m₁ a v₁ ∧ At74 e₂ m₂ a v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, p₁, a₁, q₁, n₁⟩ := h₁.head74 A₁
  obtain ⟨t₂, v₂, p₂, a₂, q₂, n₂⟩ := h₂.head74 A₂
  refine ⟨_, _, _, _, p₁, p₂, a₁, a₂, SameObs.of_access E ?_ (n₁.trans n₂.symm)⟩
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  rw [q₁, q₂, sp]

/-- The registers live at the dispatch are public. The remaining general registers can be
different between calls. -/
theorem dispatch_registers {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {v₁ v₂ : Cpu}
    (h : entry m₁ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (p₁ : At74 e₁ m₁ a v₁) (p₂ : At74 e₂ m₂ a v₂) :
    ∀ r : GPR, r ∈ [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp, .rax, .rcx] →
      v₁.regs.get r = v₂.regs.get r := by
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have ndEq : nd m₂ a = nd m₁ a := A.nodeRecord h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [p₁.core.fr.rsp, p₂.core.fr.rsp, sp]
  · rw [p₁.core.rbx, p₂.core.rbx]
  · rw [p₁.core.r12, p₂.core.r12]
  · rw [p₁.core.fr.r13, p₂.core.fr.r13]
  · rw [p₁.dst, p₂.dst, A.slot]
  · rw [p₁.base, p₂.base, A.slot]
  · rw [p₁.scope, p₂.scope, A.scope]
  · rw [p₁.form, p₂.form, A.slot]
  · rw [p₁.kind, p₂.kind, ndEq]

end Ssz.X86_64.ssz_decode_value.DecodePub
