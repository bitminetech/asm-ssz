import SszProofs.X86_64.ssz_decode_value.DecodePubCall
import SszProofs.X86_64.ssz_decode_value.PathC6

/-! The initial scope check and the final count check of the fixed-size vector loop. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.Frame (descSame_of_agree nodeRec_same nodeAddr_same)

theorem InputsAgree.element {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) (F : CFacts m₁ a) : el m₂ a = el m₁ a := by
  unfold el
  have same : nd m₂ a = nd m₁ a := A.nodeRecord h
  rw [same]
  exact nodeRec_same (descSame_of_agree h.1.1 A.descriptor) F.hel

theorem InputsAgree.elementAddr {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) : (D m₂ a).nodeAddr (nd m₂ a).element = (D m₁ a).nodeAddr (nd m₁ a).element := by
  have same : nd m₂ a = nd m₁ a := A.nodeRecord h
  rw [same]
  exact nodeAddr_same (descSame_of_agree h.1.1 A.descriptor) _

private theorem scope_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : PlacedState e m a u) (F : CFacts m a) :
    ∃ tr v, DPiece e m a u v tr 2 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      v.rip = pcOf dv e.link (if scope m a = (nd m a).sszSize then 259 else 2028) ∧ tr.map Prod.snd = [i250, i253] := by
  have pc : u.rip = pcOf dv e.link 250 := by simpa only [placedTarget, if_neg F.hs, if_neg F.hk9, if_pos F.hk7] using L.pc
  obtain ⟨t, v, p, C, mem, regs, rip, inst⟩ := compare_dispatch h L.core i250_l pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rbp .rdx) (cmpRegReg_step u L.core.fr.live .rbp .rdx 3)
    i253_l (T := 2028) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ne.eval (Flags.sub .q (nv (scope m a)) (nv (nd m a).sszSize) u.flags) =
      !decide (scope m a = (nd m a).sszSize) :=
    pa_ne_cmp h.scope_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) _
  rw [L.scope, L.size, flag] at rip
  refine ⟨_, _, p, C, mem, regs, ?_, inst⟩
  by_cases sc : scope m a = (nd m a).sszSize <;> simpa [sc] using rip

private theorem init_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : PlacedState e m a u) (F : CFacts m a) (sc : scope m a = (nd m a).sszSize) :
    ∃ t₁ v₁ t₂ v₂, DPiece e m a u v₁ t₁ 2 ∧ DPiece e m a v₁ v₂ t₂ 7 ∧
      LoopC e m a v₂ 0 (st0 m a) ∧ t₁.map Prod.snd = [i250, i253] ∧
      t₂.map Prod.snd = [i259, i264, i268, i271, i276, i281, i286] ∧
      accessList (observe v₁ (t₂.map Prod.snd)) =
        [⟨false, nv a.node + 16, 8⟩, ⟨false, nv a.ctx + 0, 8⟩, ⟨true, SP e + 0x48, 8⟩,
          ⟨false, nv a.node + 8, 8⟩, ⟨true, SP e + 0x50, 8⟩, ⟨true, SP e + 0x58, 8⟩] := by
  obtain ⟨t₁, v₁, p₁, C, mem, regs, pc, i₁⟩ := scope_run h L F
  rw [if_pos sc] at pc
  obtain ⟨t₂, v₂, p₂, init, i₂, a₂⟩ := h.c_locals_observed h.regionOffStack F C.fr.df L.core C.fr.live pc
    mem (fun r => by rw [regs]) L.dst L.base L.cursor
  exact ⟨_, _, _, _, p₁, p₂, init, i₁, i₂, a₂⟩

theorem vector_init_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a = (nd m₁ a).sszSize) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 9 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 9 ∧
      LoopC e₁ m₁ a v₁ 0 (st0 m₁ a) ∧ LoopC e₂ m₂ a v₂ 0 (st0 m₂ a) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have n : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have sc₂ : scope m₂ a = (nd m₂ a).sszSize := by rwa [A.scope, n]
  obtain ⟨t₁, v₁, x₁, z₁, p₁, q₁, C₁, i₁, j₁, a₁⟩ := init_run h₁ L₁ F₁ sc
  obtain ⟨t₂, v₂, x₂, z₂, p₂, q₂, C₂, i₂, j₂, a₂⟩ := init_run h₂ L₂ F₂ sc₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have T : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E j₁ j₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [j₁] at a₁
      rw [j₂] at a₂
      rw [a₁, a₂, sp]
  exact ⟨_, _, _, _, p₁.append q₁, p₂.append q₂, C₁, C₂, SameObs.run_app p₁.run p₂.run S T⟩

theorem vector_scope_refusal {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a ≠ (nd m₁ a).sszSize)
    (w₁ : writes m₁ a = false) (w₂ : writes m₂ a = false) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have n : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have sc₂ : scope m₂ a ≠ (nd m₂ a).sszSize := by rwa [A.scope, n]
  obtain ⟨t₁, v₁, p₁, C₁, M₁, _, pc₁, i₁⟩ := scope_run h₁ L₁ F₁
  obtain ⟨t₂, v₂, p₂, C₂, M₂, _, pc₂, i₂⟩ := scope_run h₂ L₂ F₂
  rw [if_neg sc] at pc₁
  rw [if_neg sc₂] at pc₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, Fr₁, Fr₂, r₁, r₂, mem₁, mem₂, ax₁, ax₂, T⟩ :=
    refusal_code_same h₁ h₂ E C₁.fr C₂.fr (c := Ssz.Status.SCOPE) i2028_l i2033_l (by decide)
      (by rw [offset_eq]; rfl) pc₁ pc₂
  have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [mem₁, M₁]; exact L₁.cursor.keepM w₁
  have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [mem₂, M₂]; exact L₂.cursor.keepM w₂
  have bad₁ : walk m₁ a = .error Ssz.Status.SCOPE := by
    rw [walk_step, c_step _ _ _ _ _ _ _ _ F₁.hpl F₁.hs F₁.hk9 F₁.hk7, if_pos sc]
    rfl
  have bad₂ : walk m₂ a = .error Ssz.Status.SCOPE := by
    rw [walk_eq] at bad₁ ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad₁
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, BodyEnd.refusal Fr₁ Fr₂ r₁ r₂ K₁ K₂ (by decide) ax₁ ax₂ bad₁ bad₂,
    SameObs.run_app p₁.run p₂.run S T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
