import SszProofs.X86_64.ssz_decode_value.DecodePubPartOther
import SszProofs.X86_64.ssz_decode_value.PathB4

/-! The common byte-list and bit-list read span checks. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.X86_64.DeSer (piece_trace_eq)

theorem mapped_one {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (C : Core e m a u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (code : listed dv j [i] = true) : t.map Prod.snd = [i] := by
  obtain rfl := piece_trace_eq P (one_run dv member e.link j i code u pc C.fr.live C.fr.text) rfl
  rfl

def spanCode (dst : GPR) (d : Val) : List Instr :=
  [⟨.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 0#64}), 4⟩,
    ⟨.mov .q (.reg dst) (.mem {base := some .rbx, disp := 0x18#64}), 4⟩,
    ⟨.bin .sub .q (.reg dst) (.reg .rsi), 3⟩, ⟨.bin .cmp .q (.reg dst) (.reg .rbp), 3⟩,
    ⟨.jcc .b d, 6⟩]

structure SpanCode (j : Nat) (dst : GPR) (d : Val) : Prop where
  dstKeep : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx
  notRsi : dst ≠ .rsi
  notRbp : dst ≠ .rbp
  notR14 : dst ≠ .r14
  notR15 : dst ≠ .r15
  notRcx : dst ≠ .rcx
  pos : listed dv j [⟨.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 0#64}), 4⟩] = true
  endWord : listed dv (j + 4) [⟨.mov .q (.reg dst) (.mem {base := some .rbx, disp := 0x18#64}), 4⟩] = true
  sub : listed dv (j + 8) [⟨.bin .sub .q (.reg dst) (.reg .rsi), 3⟩] = true
  cmp : listed dv (j + 11) [⟨.bin .cmp .q (.reg dst) (.reg .rbp), 3⟩] = true
  branch : listed dv (j + 14) [⟨.jcc .b d, 6⟩] = true
  trunc : nv (dv.offset + (j + 14)) + nv 6 + d = nv (dv.offset + 2035)


set_option maxHeartbeats 2500000 in
private theorem span_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} {j : Nat} {dst : GPR} {d : Val}
    (code : SpanCode j dst d) (L : PartLabel e m a u r b s j) (le : s.pos ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 5 ∧ v.mem = u.mem ∧ v.regs.get .rsi = nv s.pos ∧
      PartLabel e m a v r b s (if endAddr m a < s.pos + scope m a then 2035 else j + 20) ∧
      t.map Prod.snd = spanCode dst d ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.ctx + 0x18#64, 8⟩] := by
  have v0 : u.mem.readSize .q (nv (a.cursor + 0)) = nv s.pos := by
    simpa only [Nat.add_zero, L.core.fr.r13, BitVec.add_zero] using h.cur0_word L.core L.cursor
  obtain ⟨t₁, x, p₁, c₁, m₁, pc₁, r₁⟩ := h.pa_load (X := a.cursor) (k := 0) (V := s.pos)
    L.core code.pos L.pc (by decide) L.core.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 0 i (Or.inl rfl) hi)))) v0
  have i₁ := mapped_one p₁ L.core L.pc code.pos
  have cx := CurAt.same L.cursor m₁
  have v24 : x.mem.readSize .q (nv (a.ctx + 24)) = nv (endAddr m a) := by
    rw [show nv (a.ctx + 24) = nv a.ctx + 0x18#64 by rw [← BitVec.ofNat_add]]
    simpa only [c₁.rbx] using h.end_word c₁ cx
  obtain ⟨t₂, y, p₂, c₂, m₂, pc₂, r₂⟩ := h.pa_load (X := a.ctx) (k := 24) (V := endAddr m a)
    c₁ code.endWord pc₁ code.dstKeep c₁.rbx (fun i hi => h.pa_ctx_allowed 24 (by omega) i hi) v24
  have i₂ := mapped_one p₂ c₁ pc₁ code.endWord
  have regsi : y.regs.get .rsi = nv s.pos := by rw [r₂, Regs.get_set_ne _ _ _ _ code.notRsi, r₁, Regs.get_set_same]
  have regax : y.regs.get dst = nv (endAddr m a) := by rw [r₂, Regs.get_set_same]
  have endFit : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have scopeFit : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have step := subRR_step y c₂.fr.live dst .rsi 3
  obtain ⟨t₃, z, p₃, c₃, m₃, pc₃, r₃, _⟩ := h.pa_regstep c₂ code.sub pc₂ rfl rfl
    (accessOf_binRegReg y 3 .sub .q dst .rsi) (len := 3) (dst := dst) code.dstKeep
    (v := nv (endAddr m a - s.pos))
    (by rw [step]; show y.regs.set dst (y.regs.get dst - y.regs.get .rsi) = _; rw [regsi, regax, nv_sub le endFit])
    (by rw [step]; show y.rip + _ = _; rw [pc₂, pcOf_next]) (by rw [step]) (by rw [step]; exact c₂.fr.live)
  have i₃ := mapped_one p₃ c₂ pc₂ code.sub
  obtain ⟨t₄, v, p₄, c₄, m₄, r₄, pc₄, i₄⟩ := compare_dispatch h c₃ code.cmp pc₃ rfl rfl
    (accessOf_binRegReg z 3 .cmp .q dst .rbp) (cmpRegReg_step z c₃.fr.live dst .rbp 3)
    code.branch (T := 2035) (by decide) code.trunc
  have rg : ∀ g, g ≠ dst → g ≠ .rsi → v.regs.get g = u.regs.get g := by
    intro g ha hs
    rw [r₄, r₃, Regs.get_set_ne _ _ _ _ (Ne.symm ha), r₂, Regs.get_set_ne _ _ _ _ (Ne.symm ha),
      r₁, Regs.get_set_ne _ _ _ _ (Ne.symm hs)]
  have rbp : z.regs.get .rbp = nv (scope m a) := by rw [← r₄, rg _ code.notRbp.symm (by decide), L.scope]
  have rax : z.regs.get dst = nv (endAddr m a - s.pos) := by rw [r₃, Regs.get_set_same]
  have flag : Cc.b.eval (Flags.sub .q (z.regs.get dst) (z.regs.get .rbp) z.flags) =
      decide (endAddr m a < s.pos + scope m a) := by
    rw [b_sub, rax, rbp, toNat_ofNat_lt (show endAddr m a - s.pos < 2 ^ 64 by omega), toNat_ofNat_lt scopeFit]
    exact decide_eq_decide.mpr (by omega)
  rw [flag] at pc₄
  have pc : v.rip = pcOf dv e.link (if endAddr m a < s.pos + scope m a then 2035 else j + 20) := by
    by_cases z : endAddr m a < s.pos + scope m a <;> simpa [z] using pc₄
  have mem := m₄.trans (m₃.trans (m₂.trans m₁))
  have scan := ((p₁.append p₂).append p₃).append p₄
  have o₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [i₁, observe, accessList, accessOf_load, L.core.fr.r13]
  have o₂ : accessList (observe x (t₂.map Prod.snd)) = [⟨false, nv a.ctx + 0x18#64, 8⟩] := by
    simp [i₂, observe, accessList, accessOf_load, c₁.rbx]
  have o₃ : accessList (observe y (t₃.map Prod.snd)) = [] := by
    simp [i₃, observe, accessList, accessOf_binRegReg]
  have o₄ : accessList (observe z (t₄.map Prod.snd)) = [] := by
    simp [i₄, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have O := piece_access_append ((p₁.append p₂).append p₃) p₄
    (piece_access_append (p₁.append p₂) p₃ (piece_access_append p₁ p₂ o₁ o₂) o₃) o₄
  refine ⟨_, v, scan, mem, by rw [r₄, r₃, Regs.get_set_ne _ _ _ _ code.notRsi]; exact regsi,
    ⟨c₄, pc, (rg _ code.notR14.symm (by decide)).trans L.dest, (rg _ code.notR15.symm (by decide)).trans L.base,
      (rg _ code.notRbp.symm (by decide)).trans L.scope, (rg _ code.notRcx.symm (by decide)).trans L.kind, CurAt.same L.cursor mem⟩,
    ?_, O⟩
  rw [List.map_append, List.map_append, List.map_append, i₁, i₂, i₃, i₄, spanCode] <;> rfl

set_option maxHeartbeats 2500000 in
theorem part_span_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {j : Nat} {dst : GPR} {d : Val} (code : SpanCode j dst d) (pos : s₂.pos = s₁.pos)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ j) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ j) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 5 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 5 ∧
      PartLabel e₁ m₁ a v₁ r b s₁ (if endAddr m₁ a < s₁.pos + scope m₁ a then 2035 else j + 20) ∧
      PartLabel e₂ m₂ a v₂ r b s₂ (if endAddr m₁ a < s₁.pos + scope m₁ a then 2035 else j + 20) ∧
      v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧ v₁.regs.get .rsi = nv s₁.pos ∧ v₂.regs.get .rsi = nv s₂.pos ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have le₁ : s₁.pos ≤ endAddr m₁ a := (partAt_facts h₁.entry at₁).2.1 ▸ pe_of_entry h₁.entry
  have le₂ : s₂.pos ≤ endAddr m₂ a := (partAt_facts h₂.entry at₂).2.1 ▸ pe_of_entry h₂.entry
  obtain ⟨t₁, v₁, P₁, M₁, rsi₁, c₁, i₁, a₁⟩ := span_run h₁ code L₁ le₁
  obtain ⟨t₂, v₂, P₂, M₂, rsi₂, c₂, i₂, a₂⟩ := span_run h₂ code L₂ le₂
  rw [A.endAddr, A.scope, pos] at c₂
  refine ⟨_, _, _, _, P₁, P₂, c₁, c₂, M₁, M₂, rsi₁, rsi₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [spanCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    rw [a₁, a₂]

end Ssz.X86_64.ssz_decode_value.DecodePub
