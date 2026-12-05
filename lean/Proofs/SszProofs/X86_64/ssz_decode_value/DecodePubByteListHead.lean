import SszProofs.X86_64.ssz_decode_value.DecodePubPartOther
import SszProofs.X86_64.ssz_decode_value.DecodePubListLimit

/-! The byte-list length limit branch in measurement mode. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

private theorem byte_list_limit {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : PartLabel e m a u r b s 498) :
    ∃ t v, DPiece e m a u v t 2 ∧
      PartLabel e m a v r b s (if (nd m a).length < scope m a then 2056 else 509) ∧
      v.mem = u.mem ∧ t.map Prod.snd = [i498, i503] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.node + 8#64, 8⟩] := by
  have fit : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨t, v, P, core, pc, mem, regs, code, access⟩ := list_limit_run h L.core L.cursor L.scope fit i498_l
    i503_l (by rw [offset_eq]; rfl) L.pc
  exact ⟨t, v, P, ⟨core, pc, by rw [regs, L.dest], by rw [regs, L.base], by rw [regs, L.scope],
    by rw [regs, L.kind], CurAt.same L.cursor mem⟩, mem, code, access⟩

theorem byte_list_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 498) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 498) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 2 ∧
      PartLabel e₁ m₁ a v₁ r b s₁ (if (nd m₁ a).length < scope m₁ a then 2056 else 509) ∧
      PartLabel e₂ m₂ a v₂ r b s₂ (if (nd m₁ a).length < scope m₁ a then 2056 else 509) ∧
      v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  obtain ⟨t₁, v₁, p₁, c₁, mem₁, i₁, a₁⟩ := byte_list_limit h₁ L₁
  obtain ⟨t₂, v₂, p₂, c₂, mem₂, i₂, a₂⟩ := byte_list_limit h₂ L₂
  rw [node, A.scope] at c₂
  refine ⟨_, _, _, _, p₁, p₂, c₁, c₂, mem₁, mem₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    rw [a₁, a₂]

/-- The accepted length check leaves both byte-list runs at the same cursor and local state. -/
def ByteListTailAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (nd m₁ a).kind = kindByteList → ¬(nd m₁ a).length < scope m₁ a →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    PartLabel e₁ m₁ a u₁ r b s₁ 509 → PartLabel e₂ m₂ a u₂ r b s₂ 509 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem byte_list_of_tail {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) (pos : s₂.pos = s₁.pos)
    (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (kind : (nd m₁ a).kind = kindByteList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 498) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 498)
    (tail : ByteListTailAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, C₁, C₂, M₁, M₂, S⟩ := byte_list_head_same h₁ h₂ E A L₁ L₂
  by_cases lim : (nd m₁ a).length < scope m₁ a
  · have pc₁ : v₁.rip = pcOf dv e₁.link 2056 := by simpa [lim] using C₁.pc
    have pc₂ : v₂.rip = pcOf dv e₂.link 2056 := by simpa [lim] using C₂.pc
    obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, Fr₁, Fr₂, r₁, r₂, mem₁, mem₂, ax₁, ax₂, T⟩ :=
      refusal_code_same h₁ h₂ E C₁.core.fr C₂.core.fr (c := Ssz.Status.LIMIT) i2056_l i2061_l (by decide)
        (by rw [offset_eq]; rfl) pc₁ pc₂
    have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [mem₁, M₁]; exact L₁.cursor.keepM (by simp [writes, mode₁])
    have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [mem₂, M₂]; exact L₂.cursor.keepM (by simp [writes, mode₂])
    have bad₁ : walk m₁ a = .error Ssz.Status.LIMIT := by
      rw [walk_step, step_bl at₁ kind, if_pos lim]
      rfl
    have bad₂ : walk m₂ a = .error Ssz.Status.LIMIT := by
      rw [walk_eq] at bad₁ ⊢
      exact ((walk_same A h₁.entry).1 _).mpr bad₁
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, BodyEnd.refusal Fr₁ Fr₂ r₁ r₂ K₁ K₂ (by decide)
      ax₁ ax₂ bad₁ bad₂, SameObs.run_app p₁.run p₂.run S T⟩
  · have D₁ : PartLabel e₁ m₁ a v₁ r b s₁ 509 := by simpa [lim] using C₁
    have D₂ : PartLabel e₂ m₂ a v₂ r b s₂ 509 := by simpa [lim] using C₂
    obtain ⟨n, x₁, w₁, x₂, w₂, q₁, q₂, C, T⟩ :=
      tail h₁ h₂ E A mode₁ mode₂ pos next kind lim at₁ at₂ D₁ D₂
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, C, SameObs.run_app p₁.run p₂.run S T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
