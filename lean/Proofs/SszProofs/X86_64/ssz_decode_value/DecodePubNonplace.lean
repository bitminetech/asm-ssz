import SszProofs.X86_64.ssz_decode_value.DecodePubPlace

/-! For a non-placed value the decoder computes the allocation cursor from the public slot and
node before it dispatches to the container or part path. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (piece_trace_eq)
open Ssz.X86_64.ssz_level_root (nv)

private theorem mapped_one {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (C : Core e m a u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (code : listed dv j [i] = true) : t.map Prod.snd = [i] := by
  obtain rfl := piece_trace_eq P (one_run dv member e.link j i code u pc C.fr.live C.fr.text) rfl
  rfl

def nonplaceTarget (node : TypeNode) : Nat := if node.kind = kindContainer then 842 else 387

def nonplaceDst (slot : SlotRef) (node : TypeNode) : Nat :=
  if node.kind = kindContainer then slot.p else slot.p + 8

def nonplaceBase (slot : SlotRef) (node : TypeNode) : Nat :=
  if node.kind = kindContainer then slot.b else slot.p

private def nonplaceCode (node : TypeNode) : List Instr :=
  [i79, i84, i87, i91, i95] ++ if node.kind = kindContainer then [] else [i101, i104, i108]

private theorem nonplace_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (B : BodyStart e m a u) (place : (slotRef m a).form ≠ formPlace) :
    ∃ n t v, DPiece e m a u v t n ∧ Core e m a v ∧
      v.rip = pcOf dv e.link (nonplaceTarget (nd m a)) ∧
      v.regs.get .r14 = nv (nonplaceDst (slotRef m a) (nd m a)) ∧
      v.regs.get .r15 = nv (nonplaceBase (slotRef m a) (nd m a)) ∧
      v.regs.get .rbp = nv (scope m a) ∧
      v.mem = u.mem.writeSize .q (nv (a.cursor + 8)) (nv ((slotRef m a).p + (nd m a).valueFixed)) ∧
      t.map Prod.snd = nonplaceCode (nd m a) := by
  have pc : u.rip = pcOf dv e.link 79 := by
    have H := B.rip
    unfold bodyStart at H
    rwa [if_neg place] at H
  obtain ⟨t₁, s₁, p₁, c₁, m₁, pc₁, r₁⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 48)
    (V := (nd m a).valueFixed) B.core i79_l pc (by decide) (by rw [B.core.r12, node_self h.entry])
    (fun i hi => h.pa_node_allowed 48 (by omega) i hi) (h.pa_node_read B.core B.cursor 48 (by omega))
  have i₁ := mapped_one p₁ B.core pc i79_l
  have rax₁ : s₁.regs.get .rax = nv (nd m a).valueFixed := by rw [r₁, Regs.get_set_same]
  have r14₁ : s₁.regs.get .r14 = nv (slotRef m a).p := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), B.dst]
  have st₂ := ssz_get_generalized_index.addRR_step s₁ c₁.fr.live .rax .r14 3
  obtain ⟨t₂, s₂, p₂, c₂, m₂, pc₂, r₂, _⟩ := h.pa_regstep c₁ i84_l pc₁ rfl rfl
    (accessOf_binRegReg s₁ 3 .add .q .rax .r14) (len := 3) (dst := .rax) (by decide)
    (v := nv ((slotRef m a).p + (nd m a).valueFixed))
    (by
      rw [st₂]
      show s₁.regs.set .rax (s₁.regs.get .rax + s₁.regs.get .r14) = _
      rw [rax₁, r14₁, ← BitVec.ofNat_add, Nat.add_comm])
    (by rw [st₂]; show s₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [st₂]) (by rw [st₂]; exact c₁.fr.live)
  have i₂ := mapped_one p₂ c₁ pc₁ i84_l
  have rax₂ : s₂.regs.get .rax = nv ((slotRef m a).p + (nd m a).valueFixed) := by
    rw [r₂, Regs.get_set_same]
  obtain ⟨t₃, s₃, p₃, c₃, pc₃, r₃, m₃⟩ := h.pa_store_cur (d := 8) c₂ (Or.inr rfl) i87_l pc₂
  have i₃ := mapped_one p₃ c₂ pc₂ i87_l
  have write₃ : s₃.mem = u.mem.writeSize .q (nv (a.cursor + 8))
      (nv ((slotRef m a).p + (nd m a).valueFixed)) := by
    rw [m₃, m₂, m₁, rax₂]
  have regs₃ : ∀ g, g ≠ .rax → s₃.regs.get g = u.regs.get g := by
    intro g ne
    rw [r₃, r₂, Regs.get_set_ne _ _ _ _ (Ne.symm ne), r₁, Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
  have rcx₃ : s₃.regs.get .rcx = nv (nd m a).kind := (regs₃ _ (by decide)).trans B.kind
  obtain ⟨t₄, s₄, p₄, c₄, m₄, r₄, pc₄, i₄⟩ := compare_dispatch h c₃ i91_l pc₃ rfl rfl
    (accessOf_binRegImm s₃ 4 .cmp .q .rcx 9) (cmpRegImm_step s₃ c₃.fr.live .rcx 9 4)
    i95_l (T := 842) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.e.eval (Flags.sub .q (nv (nd m a).kind) 9 s₃.flags) =
      decide ((nd m a).kind = kindContainer) := pa_e_cmp (kind_lt m a) (by decide : 9 < 2 ^ 64) _
  rw [rcx₃, flag] at pc₄
  have front := ((p₁.append p₂).append p₃).append p₄
  have regs₄ : ∀ g, g ≠ .rax → s₄.regs.get g = u.regs.get g := fun g ng => by
    rw [r₄]; exact regs₃ g ng
  have dst₄ : s₄.regs.get .r14 = nv (slotRef m a).p := (regs₄ _ (by decide)).trans B.dst
  by_cases kind : (nd m a).kind = kindContainer
  · refine ⟨_, _, _, front, c₄, ?_, ?_, ?_, (regs₄ _ (by decide)).trans B.scope, m₄.trans write₃, ?_⟩
    · simpa [nonplaceTarget, kind] using pc₄
    · simpa [nonplaceDst, kind] using dst₄
    · simpa [nonplaceBase, kind] using (regs₄ _ (by decide : GPR.r15 ≠ .rax)).trans B.base
    · simp [nonplaceCode, kind, i₁, i₂, i₃, i₄]
  have pc₄' : s₄.rip = pcOf dv e.link 101 := by simpa [kind] using pc₄
  have st₅ := movReg_step s₄ c₄.fr.live .r15 .r14 3
  obtain ⟨t₅, s₅, p₅, c₅, m₅, pc₅, r₅, _⟩ := h.pa_regstep c₄ i101_l pc₄' rfl rfl
    (accessOf_movReg s₄ 3 .r15 .r14) (len := 3) (dst := .r15) (by decide) (v := nv (slotRef m a).p)
    (by rw [st₅]; show s₄.regs.set .r15 (s₄.regs.get .r14) = _; rw [dst₄])
    (by rw [st₅]; show s₄.rip + _ = _; rw [pc₄', pcOf_next]) (by rw [st₅]) (by rw [st₅]; exact c₄.fr.live)
  have i₅ := mapped_one p₅ c₄ pc₄' i101_l
  have dst₅ : s₅.regs.get .r14 = nv (slotRef m a).p := by rw [r₅, Regs.get_set_ne _ _ _ _ (by decide), dst₄]
  have st₆ := Ssz.X86_64.addRI_step s₅ c₅.fr.live .r14 0x8#64 4
  obtain ⟨t₆, s₆, p₆, c₆, m₆, pc₆, r₆, _⟩ := h.pa_regstep c₅ i104_l pc₅ rfl rfl
    (accessOf_binRegImm s₅ 4 .add .q .r14 0x8#64) (len := 4) (dst := .r14) (by decide)
    (v := nv ((slotRef m a).p + 8))
    (by rw [st₆]; show s₅.regs.set .r14 (s₅.regs.get .r14 + 0x8#64) = _; rw [dst₅, ← BitVec.ofNat_add])
    (by rw [st₆]; show s₅.rip + _ = _; rw [pc₅, pcOf_next]) (by rw [st₆]) (by rw [st₆]; exact c₅.fr.live)
  have i₆ := mapped_one p₆ c₅ pc₅ i104_l
  obtain ⟨t₇, s₇, p₇, c₇, m₇, r₇, pc₇⟩ := h.pa_jmp c₆ i108_l pc₆ 387 (by decide) (by rw [offset_eq]; rfl)
  have i₇ := mapped_one p₇ c₆ pc₆ i108_l
  have sameMem : s₇.mem = s₃.mem := m₇.trans (m₆.trans (m₅.trans m₄))
  refine ⟨_, _, _, ((front.append p₅).append p₆).append p₇, c₇, ?_, ?_, ?_, ?_, sameMem.trans write₃, ?_⟩
  · simpa [nonplaceTarget, kind] using pc₇
  · rw [r₇, r₆, Regs.get_set_same, nonplaceDst, if_neg kind]
  · rw [r₇, r₆, Regs.get_set_ne _ _ _ _ (by decide), r₅, Regs.get_set_same, nonplaceBase, if_neg kind]
  · rw [r₇, r₆, Regs.get_set_ne _ _ _ _ (by decide), r₅, Regs.get_set_ne _ _ _ _ (by decide)]
    exact (regs₄ _ (by decide)).trans B.scope
  · simp [nonplaceCode, kind, i₁, i₂, i₃, i₄, i₅, i₆, i₇]

private theorem nonplace_access {e : Env} {m : Bytes} {a : Args} {s : Cpu} (C : Core e m a s) :
    accessList (observe s (nonplaceCode (nd m a))) =
      [⟨false, nv a.node + 48, 8⟩, ⟨true, nv a.cursor + 8, 8⟩] := by
  let s₁ := X86.step i79 s
  have step₁ : s₁ = _ := movLoad_step s C.fr.live .rax .r12 48 5
  have live₁ : s₁.ms = none := by rw [step₁]; exact C.fr.live
  let s₂ := X86.step i84 s₁
  have step₂ : s₂ = _ := ssz_get_generalized_index.addRR_step s₁ live₁ .rax .r14 3
  have r13₂ : (X86.step i84 (X86.step i79 s)).regs.get .r13 = nv a.cursor := by
    change s₂.regs.get .r13 = _
    rw [step₂, step₁]
    simp [Regs.get_set_ne, C.fr.r13]
  by_cases k : (nd m a).kind = kindContainer <;>
    simp [nonplaceCode, k, observe, accessList, accessOf_load, accessOf_store, accessOf_binRegReg,
      accessOf_binRegImm, accessOf_jcc, accessOf_jmp, accessOf_movReg, C.r12, r13₂]

theorem nonplace_dispatch_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (B₁ : BodyStart e₁ m₁ a u₁) (B₂ : BodyStart e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form ≠ formPlace) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      Core e₁ m₁ a v₁ ∧ Core e₂ m₂ a v₂ ∧
      v₁.rip = pcOf dv e₁.link (nonplaceTarget (nd m₁ a)) ∧ v₂.rip = pcOf dv e₂.link (nonplaceTarget (nd m₁ a)) ∧
      v₁.regs.get .r14 = nv (nonplaceDst (slotRef m₁ a) (nd m₁ a)) ∧
      v₂.regs.get .r14 = nv (nonplaceDst (slotRef m₁ a) (nd m₁ a)) ∧
      v₁.regs.get .r15 = nv (nonplaceBase (slotRef m₁ a) (nd m₁ a)) ∧
      v₂.regs.get .r15 = nv (nonplaceBase (slotRef m₁ a) (nd m₁ a)) ∧
      v₁.regs.get .rbp = nv (scope m₁ a) ∧ v₂.regs.get .rbp = nv (scope m₁ a) ∧
      v₁.mem = u₁.mem.writeSize .q (nv (a.cursor + 8)) (nv ((slotRef m₁ a).p + (nd m₁ a).valueFixed)) ∧
      v₂.mem = u₂.mem.writeSize .q (nv (a.cursor + 8)) (nv ((slotRef m₁ a).p + (nd m₁ a).valueFixed)) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨n₁, t₁, v₁, p₁, c₁, pc₁, dst₁, base₁, scope₁, m₁', i₁⟩ := nonplace_run h₁ B₁ place
  obtain ⟨n₂, t₂, v₂, p₂, c₂, pc₂, dst₂, base₂, scope₂, m₂', i₂⟩ := nonplace_run h₂ B₂ (by rwa [A.slot])
  have q : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  rw [q] at pc₂ i₂
  rw [q, A.slot] at dst₂ base₂ m₂'
  rw [A.scope] at scope₂
  have n : n₁ = n₂ := by
    rw [← p₁.len, ← p₂.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), i₁, i₂]
  refine ⟨_, _, _, _, _, p₁, n.symm ▸ p₂, c₁, c₂, pc₁, pc₂, dst₁, dst₂, base₁, base₂, scope₁, scope₂, m₁', m₂',
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    unfold nonplaceCode at hi
    by_cases k : (nd m₁ a).kind = kindContainer
    · simp [k] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp [k] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have q₁ := nonplace_access B₁.core
    have q₂ := nonplace_access B₂.core
    rw [q] at q₂
    rw [q₁, q₂]

end Ssz.X86_64.ssz_decode_value.DecodePub
