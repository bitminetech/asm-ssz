import SszProofs.X86_64.ssz_decode_value.DecodePubCases
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! A fixed-size leaf refuses a mismatched public scope before reading the encoding. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.MerkleWalkBounds (u64At_lt)

private theorem leaf_scope_jump {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : PlacedState e m a u) (pc : u.rip = pcOf dv e.link 143) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      v.rip = pcOf dv e.link (if scope m a = (nd m a).sszSize then 152 else 2028) ∧
      t.map Prod.snd = [i143, i146] := by
  obtain ⟨t, v, p, C, mem, regs, dest, inst⟩ := compare_dispatch h L.core i143_l pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rbp .rdx) (cmpRegReg_step u L.core.fr.live .rbp .rdx 3)
    i146_l (T := 2028) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ne.eval (Flags.sub .q (nv (scope m a)) (nv (nd m a).sszSize) u.flags) =
      !decide (scope m a = (nd m a).sszSize) := pa_ne_cmp (u64At_lt _ _) (u64At_lt _ _) _
  rw [L.scope, L.size, flag] at dest
  refine ⟨_, _, p, C, mem, regs, ?_, inst⟩
  by_cases sc : scope m a = (nd m a).sszSize <;> simpa [sc] using dest

private theorem leaf_scope_error {m : Bytes} {a : Args}
    (place : (slotRef m a).form = formPlace) (fixed : (nd m a).sszSize ≠ 0)
    (cont : (nd m a).kind ≠ kindContainer) (vec : (nd m a).kind ≠ kindVector)
    (bad : scope m a ≠ (nd m a).sszSize) :
    walk m a = .error Ssz.Status.SCOPE := by
  rw [walk_step, pa_step_leaf place fixed cont vec]
  unfold decLeaf
  rw [if_pos bad]
  rfl

set_option maxHeartbeats 800000 in
/-- The failing scope check reaches the common rollback in two paired blocks. -/
theorem leaf_scope_refusal {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (bad : scope m₁ a ≠ (nd m₁ a).sszSize) (mode₁ : writes m₁ a = false) (mode₂ : writes m₂ a = false) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have pc₁ : u₁.rip = pcOf dv e₁.link 143 := by simpa [placedTarget, fixed, cont, vec] using L₁.pc
  have pc₂ : u₂.rip = pcOf dv e₂.link 143 := by simpa [node, placedTarget, fixed, cont, vec] using L₂.pc
  obtain ⟨t₁, v₁, p₁, C₁, m₁', _, r₁, i₁⟩ := leaf_scope_jump h₁ L₁ pc₁
  obtain ⟨t₂, v₂, p₂, C₂, m₂', _, r₂, i₂⟩ := leaf_scope_jump h₂ L₂ pc₂
  have bad' : scope m₂ a ≠ (nd m₂ a).sszSize := by rwa [A.scope, node]
  rw [if_neg bad] at r₁
  rw [if_neg bad'] at r₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  obtain ⟨x₁, s₁, x₂, s₂, q₁, q₂, F₁, F₂, pcr₁, pcr₂, mem₁, mem₂, ax₁, ax₂, T⟩ :=
    refusal_code_same h₁ h₂ E C₁.fr C₂.fr (c := Ssz.Status.SCOPE) i2028_l i2033_l (by decide)
      (by rw [offset_eq]; rfl) r₁ r₂
  have keep₁ : KeepM e₁ m₁ a s₁.mem := by rw [mem₁, m₁']; exact L₁.cursor.keepM mode₁
  have keep₂ : KeepM e₂ m₂ a s₂.mem := by rw [mem₂, m₂']; exact L₂.cursor.keepM mode₂
  have bad₁ : walk m₁ a = .error Ssz.Status.SCOPE := leaf_scope_error place fixed cont vec bad
  have bad₂ : walk m₂ a = .error Ssz.Status.SCOPE := by
    rw [walk_eq] at bad₁ ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad₁
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂,
    BodyEnd.refusal F₁ F₂ pcr₁ pcr₂ keep₁ keep₂ (by decide) ax₁ ax₂ bad₁ bad₂,
    SameObs.run_app p₁.run p₂.run S T⟩

private theorem mapped_one {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (C : Core e m a u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (code : listed dv j [i] = true) : t.map Prod.snd = [i] := by
  obtain rfl := DeSer.piece_trace_eq P (one_run dv member e.link j i code u pc C.fr.live C.fr.text) rfl
  rfl

/-- The label after checking scope and input length for a fixed-size leaf. -/
def leafBoundsTarget (m : Bytes) (a : Args) : Nat :=
  if endAddr m a - pos m a < (nd m a).sszSize then 2035 else 172

structure LeafBoundsState (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link (leafBoundsTarget m a)
  dst : u.regs.get .r14 = nv (slotRef m a).p
  kind : u.regs.get .rcx = nv (nd m a).kind
  size : u.regs.get .rdx = nv (nd m a).sszSize
  pos : u.regs.get .rsi = nv (pos m a)
  cursor : CurAt e m a u (st0 m a)

theorem leaf_end_address {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : LeafBoundsState e m a u) (enough : ¬endAddr m a - pos m a < (nd m a).sszSize) :
    ∃ t s, DPiece e m a u s t 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.rip = pcOf dv e.link 176 ∧
      s.regs = u.regs.set .rdi (nv (pos m a + (nd m a).sszSize)) ∧ t.map Prod.snd = [i172] := by
  have pc : u.rip = pcOf dv e.link 172 := by simpa [leafBoundsTarget, enough] using L.pc
  have st := ssz_get_generalized_index.leaIdx_step u L.core.fr.live .rdi .rsi .rdx 0x0#64 4
  have noAccess : accessOf i172 u = [] :=
    accessOf_lea u 4 .rdi {base := some .rsi, index := some .rdx, scale := Scale.s1, disp := 0x0#64}
  obtain ⟨t, s, p, C, mem, npc, r, _⟩ := h.pa_regstep L.core i172_l pc rfl rfl noAccess
    (len := 4) (dst := .rdi) (by decide) (v := nv (pos m a + (nd m a).sszSize))
    (by
      rw [st]
      show u.regs.set .rdi (u.regs.get .rsi + u.regs.get .rdx * 1 + 0x0#64) = _
      rw [L.pos, L.size, pa_lea_val])
    (by rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]) (by rw [st]) (by rw [st]; exact L.core.fr.live)
  exact ⟨_, _, p, C, mem, npc, r, mapped_one p L.core pc i172_l⟩

private theorem access_append {e : Env} {m : Bytes} {a : Args} {u v w : Cpu}
    {ts xs : List (Val × Instr)} {b c : List DataAccess} {n k : Nat}
    (P : DPiece e m a u v ts n) (Q : DPiece e m a v w xs k)
    (bp : accessList (observe u (ts.map Prod.snd)) = b) (cp : accessList (observe v (xs.map Prod.snd)) = c) :
    accessList (observe u ((ts ++ xs).map Prod.snd)) = b ++ c := by
  rw [List.map_append, observe_append, Run.final P.run, accessList_append, bp, cp]

private def boundsAccess (a : Args) : List DataAccess :=
  [⟨false, nv a.cursor + 0, 8⟩, ⟨false, nv a.ctx + 24, 8⟩]

set_option maxHeartbeats 2000000 in
private theorem leaf_bounds_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : PlacedState e m a u) (pc : u.rip = pcOf dv e.link 143) (sc : scope m a = (nd m a).sszSize) :
    ∃ t v, DPiece e m a u v t 7 ∧ LeafBoundsState e m a v ∧
      t.map Prod.snd = [i143, i146, i152, i156, i160, i163, i166] ∧
      accessList (observe u (t.map Prod.snd)) = boundsAccess a := by
  obtain ⟨t₁, s₁, p₁, c₁, m₁, r₁, pc₁, i₁⟩ := leaf_scope_jump h L pc
  rw [if_pos sc] at pc₁
  obtain ⟨t₂, s₂, p₂, c₂, m₂, pc₂, r₂⟩ := h.pa_load (X := a.cursor) (k := 0) (V := pos m a) (base := .r13)
    c₁ i152_l pc₁ (by decide) c₁.fr.r13 (fun i hi => h.pa_cur_allowed 0 (Or.inl rfl) i hi)
    (by rw [m₁]; exact h.pa_cur_read L.cursor)
  have i₂ := mapped_one p₂ c₁ pc₁ i152_l
  obtain ⟨t₃, s₃, p₃, c₃, m₃, pc₃, r₃⟩ := h.pa_load (X := a.ctx) (k := 24) (V := endAddr m a) (base := .rbx)
    c₂ i156_l pc₂ (by decide) c₂.rbx (fun i hi => h.pa_ctx_allowed 24 (by omega) i hi)
    (by rw [m₂, m₁]; exact h.pa_ctx_read L.cursor 24 (by omega))
  have i₃ := mapped_one p₃ c₂ pc₂ i156_l
  have rsi₃ : s₃.regs.get .rsi = nv (pos m a) := by
    rw [r₃, Regs.get_set_ne _ _ _ _ (by decide), r₂, Regs.get_set_same]
  have rdi₃ : s₃.regs.get .rdi = nv (endAddr m a) := by rw [r₃, Regs.get_set_same]
  have pe : pos m a ≤ endAddr m a := h.entry.2.2.2.2.2.2.1
  have endFit : endAddr m a < 2 ^ 64 := u64At_lt _ _
  have st₄ := subRR_step s₃ c₃.fr.live .rdi .rsi 3
  obtain ⟨t₄, s₄, p₄, c₄, m₄, pc₄, r₄, _⟩ := h.pa_regstep c₃ i160_l pc₃ rfl rfl
    (accessOf_binRegReg s₃ 3 .sub .q .rdi .rsi) (len := 3) (dst := .rdi) (by decide)
    (v := nv (endAddr m a - pos m a))
    (by
      rw [st₄]
      show s₃.regs.set .rdi (s₃.regs.get .rdi - s₃.regs.get .rsi) = _
      rw [rdi₃, rsi₃, pa_nv_sub pe endFit])
    (by rw [st₄]; show s₃.rip + _ = _; rw [pc₃, pcOf_next]) (by rw [st₄]) (by rw [st₄]; exact c₃.fr.live)
  have i₄ := mapped_one p₄ c₃ pc₃ i160_l
  have rdi₄ : s₄.regs.get .rdi = nv (endAddr m a - pos m a) := by rw [r₄, Regs.get_set_same]
  have regs₄ : ∀ g, g ≠ .rdi → g ≠ .rsi → s₄.regs.get g = u.regs.get g := by
    intro g d s
    rw [r₄, Regs.get_set_ne _ _ _ _ (Ne.symm d), r₃, Regs.get_set_ne _ _ _ _ (Ne.symm d), r₂,
      Regs.get_set_ne _ _ _ _ (Ne.symm s), r₁]
  have rdx₄ : s₄.regs.get .rdx = nv (nd m a).sszSize := (regs₄ _ (by decide) (by decide)).trans L.size
  obtain ⟨t₅, s₅, p₅, c₅, m₅, r₅, pc₅, i₅⟩ := compare_dispatch h c₄ i163_l pc₄ rfl rfl
    (accessOf_binRegReg s₄ 3 .cmp .q .rdi .rdx) (cmpRegReg_step s₄ c₄.fr.live .rdi .rdx 3)
    i166_l (T := 2035) (by decide) (by rw [offset_eq]; rfl)
  have szFit : (nd m a).sszSize < 2 ^ 64 := u64At_lt _ _
  have flag : Cc.b.eval (Flags.sub .q (nv (endAddr m a - pos m a)) (nv (nd m a).sszSize) s₄.flags) =
      decide (endAddr m a - pos m a < (nd m a).sszSize) := pa_b_cmp (by omega) szFit _
  rw [rdi₄, rdx₄, flag] at pc₅
  refine ⟨_, s₅, ((((p₁.append p₂).append p₃).append p₄).append p₅), ⟨c₅, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [leafBoundsTarget] using pc₅
  · rw [r₅, regs₄ _ (by decide) (by decide), L.dst]
  · rw [r₅, regs₄ _ (by decide) (by decide), L.kind]
  · rw [r₅, rdx₄]
  · rw [r₅, r₄, Regs.get_set_ne _ _ _ _ (by decide), rsi₃]
  · exact CurAt.same L.cursor (m₅.trans (m₄.trans (m₃.trans (m₂.trans m₁))))
  · simp [i₁, i₂, i₃, i₄, i₅]
  · have a₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by
      rw [i₁]
      simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
    have a₂ : accessList (observe s₁ (t₂.map Prod.snd)) = [⟨false, nv a.cursor + 0, 8⟩] := by
      rw [i₂]
      simp [observe, accessList, accessOf_load, c₁.fr.r13]
    have a₃ : accessList (observe s₂ (t₃.map Prod.snd)) = [⟨false, nv a.ctx + 24, 8⟩] := by
      rw [i₃]
      simp [observe, accessList, accessOf_load, c₂.rbx]
    have a₄ : accessList (observe s₃ (t₄.map Prod.snd)) = [] := by
      rw [i₄]
      simp [observe, accessList, accessOf_binRegReg]
    have a₅ : accessList (observe s₄ (t₅.map Prod.snd)) = [] := by
      rw [i₅]
      simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
    have a₁₂ := access_append p₁ p₂ a₁ a₂
    have a₁₃ := access_append (p₁.append p₂) p₃ a₁₂ a₃
    have a₁₄ := access_append ((p₁.append p₂).append p₃) p₄ a₁₃ a₄
    exact access_append (((p₁.append p₂).append p₃).append p₄) p₅ a₁₄ a₅

theorem leaf_bounds_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (fixed : (nd m₁ a).sszSize ≠ 0) (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (sc : scope m₁ a = (nd m₁ a).sszSize) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 7 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 7 ∧
      LeafBoundsState e₁ m₁ a v₁ ∧ LeafBoundsState e₂ m₂ a v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have pc₁ : u₁.rip = pcOf dv e₁.link 143 := by simpa [placedTarget, fixed, cont, vec] using L₁.pc
  have pc₂ : u₂.rip = pcOf dv e₂.link 143 := by simpa [node, placedTarget, fixed, cont, vec] using L₂.pc
  obtain ⟨t₁, v₁, p₁, c₁, i₁, a₁⟩ := leaf_bounds_run h₁ L₁ pc₁ sc
  obtain ⟨t₂, v₂, p₂, c₂, i₂, a₂⟩ := leaf_bounds_run h₂ L₂ pc₂ (by rwa [A.scope, node])
  refine ⟨_, _, _, _, p₁, p₂, c₁, c₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    rw [a₁, a₂]

set_option maxHeartbeats 800000 in
theorem leaf_short_refusal {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (sc : scope m₁ a = (nd m₁ a).sszSize) (short : endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (mode₁ : writes m₁ a = false) (mode₂ : writes m₂ a = false) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have pc₁ : u₁.rip = pcOf dv e₁.link 2035 := by simpa [leafBoundsTarget, short] using L₁.pc
  have pc₂ : u₂.rip = pcOf dv e₂.link 2035 := by
    simpa [leafBoundsTarget, node, A.endAddr, A.cursorPos, short] using L₂.pc
  obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, F₁, F₂, r₁, r₂, m₁', m₂', x₁, x₂, T⟩ :=
    refusal_code_same h₁ h₂ E L₁.core.fr L₂.core.fr (c := Ssz.Status.TRUNCATED) i2035_l i2040_l (by decide)
      (by rw [offset_eq]; rfl) pc₁ pc₂
  have K₁ : KeepM e₁ m₁ a v₁.mem := by rw [m₁']; exact L₁.cursor.keepM mode₁
  have K₂ : KeepM e₂ m₂ a v₂.mem := by rw [m₂']; exact L₂.cursor.keepM mode₂
  have pe : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
  have ended : endAddr m₁ a < (st0 m₁ a).pos + (nd m₁ a).sszSize := by
    change endAddr m₁ a < pos m₁ a + (nd m₁ a).sszSize
    omega
  have bad₁ : walk m₁ a = .error Ssz.Status.TRUNCATED := by
    rw [walk_step, pa_step_leaf place fixed cont vec]
    unfold decLeaf
    rw [if_neg (fun h => h sc), if_pos ended]
    rfl
  have bad₂ : walk m₂ a = .error Ssz.Status.TRUNCATED := by
    rw [walk_eq] at bad₁ ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad₁
  exact ⟨_, _, _, _, _, p₁, p₂, BodyEnd.refusal F₁ F₂ r₁ r₂ K₁ K₂ (by decide) x₁ x₂ bad₁ bad₂, T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
