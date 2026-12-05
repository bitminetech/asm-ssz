import SszProofs.X86_64.ssz_decode_value.DecodePubCases

/-! The paired dispatch of a part between the container child and the entry decoder. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Crypto.ARM64.Imported (DataAccess)

structure PartState (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link 387
  atPart : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s
  dest : u.regs.get .r14 = nv r
  base : u.regs.get .r15 = nv b
  scope : u.regs.get .rbp = nv (scope m a)
  cursor : CurAt e m a u s

def partTarget (m : Bytes) (a : Args) : Nat :=
  if (nd m a).kind = kindContainer then 398 else 492

structure PartHead (e : Env) (m : Bytes) (a : Args) (v : Cpu) (r b : Nat) (s : DState) : Prop where
  core : Core e m a v
  pc : v.rip = pcOf dv e.link (partTarget m a)
  atPart : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s
  dest : v.regs.get .r14 = nv r
  base : v.regs.get .r15 = nv b
  scope : v.regs.get .rbp = nv (scope m a)
  kind : v.regs.get .rcx = nv (nd m a).kind
  cursor : CurAt e m a v s

private theorem part_head_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : PartState e m a u r b s) :
    ∃ t v, DPiece e m a u v t 3 ∧ PartHead e m a v r b s ∧
      t.map Prod.snd = [i387, i392, i396] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x40, 8⟩] := by
  obtain ⟨tr, w, P, live, pc, mem, regs, kind, test, code, acc⟩ := h.d_head_observed L.core L.pc
  have text : TextLoaded e.link w.mem := by rw [mem]; exact L.core.fr.text
  have sp : w.regs.get .rsp = SP e := by rw [regs _ (by decide)]; exact L.core.fr.rsp
  have flag : Cc.ne.eval w.flags = !decide ((nd m a).kind = kindContainer) := by
    rw [test]
    exact congrArg Bool.not (decide_eq_decide.mpr (nv_eq_lit (kind_lt m a) (by decide)))
  obtain ⟨v, Q⟩ : ∃ v, DPiece e m a w v [(w.rip, i396)] 1 ∧
      v.rip = pcOf dv e.link (partTarget m a) ∧ v.mem = w.mem ∧ v.regs = w.regs ∧ v.ms = w.ms := by
    by_cases container : (nd m a).kind = kindContainer
    · have fall : Cc.ne.eval w.flags = false := by simp [flag, container]
      exact ⟨_, jcc_fall_piece (m := m) (a := a) 396 .ne 0x5e#64 2 i396_l w pc live text fall
        (by rw [sp]; exact h.dsp), by simp [partTarget, container], rfl, rfl, rfl⟩
    · have take : Cc.ne.eval w.flags = true := by simp [flag, container]
      exact ⟨_, jcc_taken_piece (m := m) (a := a) 396 .ne 0x5e#64 2 i396_l 492 (by decide)
        (by rw [offset_eq]; rfl) w pc live text take (by rw [sp]; exact h.dsp) h.adm.valid,
        by simp [partTarget, container], rfl, rfl, rfl⟩
  obtain ⟨Q, dest, mem', regs', live'⟩ := Q
  have m : v.mem = u.mem := mem'.trans mem
  have keep : ∀ g, g ≠ .rcx → v.regs.get g = u.regs.get g := by
    intro g ne
    rw [regs', regs g ne]
  have DF : v.flags.df = false := by rw [Q.run.df, P.run.df]; exact L.core.fr.df
  have core := Core.same L.core m (live'.trans live) DF (keep _ (by decide)) (keep _ (by decide))
    (keep _ (by decide)) (keep _ (by decide))
  refine ⟨_, v, P.append Q, ⟨core, dest, L.atPart, ?_, ?_, ?_, ?_, CurAt.same L.cursor m⟩, ?_, ?_⟩
  · rw [keep _ (by decide), L.dest]
  · rw [keep _ (by decide), L.base]
  · rw [keep _ (by decide), L.scope]
  · rw [regs', kind]
  · rw [List.map_append, code]
    rfl
  · simpa only [List.append_nil] using
      piece_access_append P Q acc (show accessList (observe w [i396]) = [] by
        simp [accessList, observe, accessOf_jcc])

theorem part_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : PartState e₁ m₁ a u₁ r b s₁) (L₂ : PartState e₂ m₂ a u₂ r b s₂) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 3 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 3 ∧
      PartHead e₁ m₁ a v₁ r b s₁ ∧ PartHead e₂ m₂ a v₂ r b s₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, p₁, C₁, i₁, a₁⟩ := part_head_run h₁ L₁
  obtain ⟨t₂, v₂, p₂, C₂, i₂, a₂⟩ := part_head_run h₂ L₂
  refine ⟨_, _, _, _, p₁, p₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [a₁, a₂, sp]

end Ssz.X86_64.ssz_decode_value.DecodePub
