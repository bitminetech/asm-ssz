import SszProofs.X86_64.ssz_decode_value.DecodePubPartHead

/-! Byte-list, bit-list, and sequence parts are selected through two public kind tests. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub)

structure PartLabel (e : Env) (m : Bytes) (a : Args) (v : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  core : Core e m a v
  pc : v.rip = pcOf dv e.link j
  dest : v.regs.get .r14 = nv r
  base : v.regs.get .r15 = nv b
  scope : v.regs.get .rbp = nv (scope m a)
  kind : v.regs.get .rcx = nv (nd m a).kind
  cursor : CurAt e m a v s

def otherPartTarget (m : Bytes) (a : Args) : Nat :=
  if (nd m a).kind = kindByteList then 498 else if (nd m a).kind = kindBitList then 609 else 1360

private theorem compare_kind {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} {j len d dst k : Nat} {delta : Val}
    (L : PartLabel e m a u r b s j)
    (listedCmp : listed dv j [⟨.bin .cmp .q (.reg .rcx) (.imm (nv k)), len⟩] = true)
    (listedJump : listed dv (j + len) [⟨.jcc .ne delta, d⟩] = true)
    (bound : dst < 2164)
    (target : nv (dv.offset + (j + len)) + nv d + delta = nv (dv.offset + dst))
    (fit : k < 2 ^ 64) :
    ∃ tr v, DPiece e m a u v tr 2 ∧
      PartLabel e m a v r b s (if (nd m a).kind = k then j + len + d else dst) ∧
      tr.map Prod.snd = [⟨.bin .cmp .q (.reg .rcx) (.imm (nv k)), len⟩, ⟨.jcc .ne delta, d⟩] := by
  obtain ⟨t, v, p, c, mem, regs, pc, code⟩ := compare_dispatch h L.core listedCmp L.pc rfl rfl
    (accessOf_binRegImm u len .cmp .q .rcx (nv k)) (cmpRegImm_step u L.core.fr.live .rcx (nv k) len)
    listedJump bound target
  have test : decide (nv (nd m a).kind = nv k) = decide ((nd m a).kind = k) :=
    decide_eq_decide.mpr (nv_eq_lit (kind_lt m a) fit)
  rw [ne_sub, L.kind, test] at pc
  have dest : v.rip = pcOf dv e.link (if (nd m a).kind = k then j + len + d else dst) := by
    by_cases eq : (nd m a).kind = k <;> simpa [eq] using pc
  exact ⟨_, _, p, ⟨c, dest, by rw [regs, L.dest], by rw [regs, L.base], by rw [regs, L.scope],
    by rw [regs, L.kind], CurAt.same L.cursor mem⟩, code⟩

private theorem kind_same {e₁ e₂ : Env} (E : SameEnv e₁ e₂)
    {u₁ u₂ : Cpu} {t₁ t₂ : List (Val × Instr)} {len d k : Nat} {delta : Val}
    (c₁ : t₁.map Prod.snd = [⟨.bin .cmp .q (.reg .rcx) (.imm (nv k)), len⟩, ⟨.jcc .ne delta, d⟩])
    (c₂ : t₂.map Prod.snd = [⟨.bin .cmp .q (.reg .rcx) (.imm (nv k)), len⟩, ⟨.jcc .ne delta, d⟩]) :
    SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E c₁ c₂ ?_ ?_
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · simp [observe, accessList, accessOf_binRegImm, accessOf_jcc]

set_option maxHeartbeats 1500000 in
theorem other_part_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PartHead e₁ m₁ a u₁ r b s₁) (L₂ : PartHead e₂ m₂ a u₂ r b s₂)
    (other : (nd m₁ a).kind ≠ kindContainer) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      PartLabel e₁ m₁ a v₁ r b s₁ (otherPartTarget m₁ a) ∧
      PartLabel e₂ m₂ a v₂ r b s₂ (otherPartTarget m₁ a) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have other₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [node]
  let S₁ : PartLabel e₁ m₁ a u₁ r b s₁ 492 :=
    ⟨L₁.core, by simpa [partTarget, other] using L₁.pc, L₁.dest, L₁.base, L₁.scope, L₁.kind, L₁.cursor⟩
  let S₂ : PartLabel e₂ m₂ a u₂ r b s₂ 492 :=
    ⟨L₂.core, by simpa [partTarget, other₂] using L₂.pc, L₂.dest, L₂.base, L₂.scope, L₂.kind, L₂.cursor⟩
  obtain ⟨t₁, v₁, P₁, B₁, i₁⟩ := compare_kind h₁ S₁ (k := kindByteList) i492_l i496_l
    (dst := 599) (by decide) (by rw [offset_eq]; rfl) (by decide)
  obtain ⟨t₂, v₂, P₂, B₂, i₂⟩ := compare_kind h₂ S₂ (k := kindByteList) i492_l i496_l
    (dst := 599) (by decide) (by rw [offset_eq]; rfl) (by decide)
  have H := kind_same (u₁ := u₁) (u₂ := u₂) E i₁ i₂
  rw [node] at B₂
  by_cases hb : (nd m₁ a).kind = kindByteList
  · exact ⟨2, _, _, _, _, P₁, P₂, by simpa [otherPartTarget, hb] using B₁,
      by simpa [otherPartTarget, hb] using B₂, H⟩
  · have C₁ : PartLabel e₁ m₁ a v₁ r b s₁ 599 := by simpa [hb] using B₁
    have C₂ : PartLabel e₂ m₂ a v₂ r b s₂ 599 := by simpa [hb] using B₂
    obtain ⟨x₁, z₁, Q₁, D₁, j₁⟩ := compare_kind h₁ C₁ (k := kindBitList) i599_l i603_l
      (dst := 1360) (by decide) (by rw [offset_eq]; rfl) (by decide)
    obtain ⟨x₂, z₂, Q₂, D₂, j₂⟩ := compare_kind h₂ C₂ (k := kindBitList) i599_l i603_l
      (dst := 1360) (by decide) (by rw [offset_eq]; rfl) (by decide)
    rw [node] at D₂
    exact ⟨_, _, _, _, _, P₁.append Q₁, P₂.append Q₂, by simpa [otherPartTarget, hb] using D₁,
      by simpa [otherPartTarget, hb] using D₂, SameObs.run_app P₁.run P₂.run H (kind_same E j₁ j₂)⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
