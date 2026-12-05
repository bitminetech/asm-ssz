import SszProofs.X86_64.ssz_decode_value.DecodePubLeafFinish
import SszProofs.X86_64.ssz_decode_value.PathA5

/-! A fixed Boolean leaf bases its acceptance branch on the public payload byte. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.MerkleWalkBounds (u64At_lt)

private def booleanCode (bad : Bool) : List Instr :=
  [i172, i176, i180, i182, i185] ++ if bad then [] else [i191]

set_option maxHeartbeats 1200000 in
private theorem boolean_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : LeafBoundsState e m a u) (enough : ¬endAddr m a - pos m a < (nd m a).sszSize)
    (fixed : (nd m a).sszSize ≠ 0) (bool : (nd m a).kind = kindBoolean) :
    let bad := decide (1 < (byteAt m (pos m a)).toNat)
    ∃ t v, DPiece e m a u v t (if bad then 5 else 6) ∧ Core e m a v ∧
      v.rip = pcOf dv e.link (if bad then 2042 else 223) ∧ CurAt e m a v (st0 m a) ∧
      LRegs m a v ∧ t.map Prod.snd = booleanCode bad ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv (pos m a) + 0, 1⟩] := by
  have pe : pos m a ≤ endAddr m a := h.entry.2.2.2.2.2.2.1
  have readPos : pos m a < endAddr m a := by omega
  have endFit : endAddr m a < 2 ^ 64 := u64At_lt _ _
  obtain ⟨t₁, s₁, p₁, c₁, m₁, pc₁, r₁, i₁⟩ := leaf_end_address h L enough
  have rcx₁ : s₁.regs.get .rcx = nv (nd m a).kind := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), L.kind]
  obtain ⟨t₂, s₂, p₂, c₂, m₂, r₂, pc₂, i₂⟩ := compare_dispatch h c₁ i176_l pc₁ rfl rfl
    (accessOf_binRegImm s₁ 4 .cmp .q .rcx 2) (cmpRegImm_step s₁ c₁.fr.live .rcx 2 4)
    i180_l (T := 193) (by decide) (by rw [offset_eq]; rfl)
  have flag₂ : Cc.ne.eval (Flags.sub .q (nv (nd m a).kind) 2 s₁.flags) =
      !decide ((nd m a).kind = kindBoolean) := pa_ne_cmp (kind_lt m a) (by decide : 2 < 2 ^ 64) _
  rw [rcx₁, flag₂] at pc₂
  have pc₂' : s₂.rip = pcOf dv e.link 182 := by simpa [bool] using pc₂
  have front := p₁.append p₂
  have frontCode : (t₁ ++ t₂).map Prod.snd = [i172, i176, i180] := by
    simp only [List.map_append, i₁, i₂, List.cons_append, List.nil_append]
  have noReads : accessList (observe u ((t₁ ++ t₂).map Prod.snd)) = [] := by
    rw [frontCode]
    simp [observe, accessList, accessOf_lea, accessOf_binRegImm, accessOf_jcc]
  have rsi₂ : s₂.regs.get .rsi = nv (pos m a) := by
    rw [r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.pos]
  have m₂' : s₂.mem = u.mem := m₂.trans m₁
  have read : s₂.mem.readSize .b (nv (pos m a)) = nv (byteAt m (pos m a)).toNat :=
    h.pa_enc_read L.cursor m₂' (Nat.le_refl _) readPos endFit
  have addr : s₂.regs.get .rsi + 0x0#64 = nv (pos m a) := by rw [rsi₂]; bv_omega
  have step := pa_cmpMIb_step s₂ c₂.fr.live .rsi 0x0#64 0x1#64 3
  have safe : SafeAcc e (Allowed m a) (accessOf i182 s₂) := by
    rw [show accessOf i182 s₂ = _ from Machine.accessOf_cmpMIb s₂ 3 .rsi 0x0#64 0x1#64]
    intro acc hacc i hi
    simp only [List.mem_singleton] at hacc
    subst acc
    right; right
    simp only at hi ⊢
    have z : i = 0 := by omega
    subst i
    rw [addr, show nv (pos m a) + BitVec.ofNat 64 0 = nv (pos m a) by bv_omega]
    exact h.pa_enc_allowed (Nat.le_refl _) readPos endFit
  have flag : Cc.a.eval (Flags.sub .b (s₂.mem.readSize .b (s₂.regs.get .rsi + 0x0#64)) (0x1#64 &&& Size.b.mask)
      s₂.flags) = decide (1 < (byteAt m (pos m a)).toNat) := by
    have fit := pa_byte_lt m (pos m a)
    have byteNat : (nv (byteAt m (pos m a)).toNat).toNat = (byteAt m (pos m a)).toNat :=
      toNat_ofNat_lt (by omega)
    have byteFit : (nv (byteAt m (pos m a)).toNat).toNat < 256 := by rwa [byteNat]
    rw [addr, read, pa_a_sub_b _ _ _ byteFit (by decide)]
    have one : (0x1#64 &&& Size.b.mask).toNat = 1 := rfl
    rw [one, byteNat]
  let after := X86.step i182 s₂
  have afterPC : after.rip = pcOf dv e.link 185 := by
    change (X86.step i182 s₂).rip = _
    rw [step]
    show s₂.rip + BitVec.ofNat 64 3 = _
    rw [pc₂', pcOf_next]
  have afterLive : after.ms = none := by change (X86.step i182 s₂).ms = _; rw [step]; exact c₂.fr.live
  have afterText : TextLoaded e.link after.mem := by
    change TextLoaded e.link (X86.step i182 s₂).mem
    rw [step]
    exact c₂.fr.text
  have exactTest := (one_run dv member e.link 182 i182 i182_l s₂ pc₂' c₂.fr.live c₂.fr.text).append
    (one_run dv member e.link 185 i185 i185_l after afterPC afterLive afterText)
  have observed : accessList (observe s₂ [i182, i185]) = [⟨false, nv (pos m a) + 0, 1⟩] := by
    simp [observe, accessList, Machine.accessOf_cmpMIb, accessOf_jcc, rsi₂]
  by_cases bad : 1 < (byteAt m (pos m a)).toNat
  · obtain ⟨t₃, s₃, p₃, c₃, m₃, r₃, pc₃⟩ := h.pa_cjs_taken c₂ i182_l pc₂' rfl rfl safe step i185_l 2042
      (by decide) (by rw [offset_eq]; rfl) (by rw [flag]; exact decide_eq_true bad)
    have i₃ : t₃.map Prod.snd = [i182, i185] := by
      obtain rfl := DeSer.piece_trace_eq p₃ exactTest rfl
      rfl
    refine ⟨(t₁ ++ t₂) ++ t₃, s₃, ?_, c₃, ?_, CurAt.same L.cursor (m₃.trans m₂'), ?_, ?_, ?_⟩
    · simpa only [bad, decide_true, ite_true] using front.append p₃
    · simpa [bad] using pc₃
    · exact ⟨by rw [r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.dst],
        by rw [r₃]; exact rsi₂,
        by rw [r₃, r₂, r₁, Regs.get_set_same],
        by rw [r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.size]⟩
    · simp [booleanCode, bad, i₁, i₂, i₃]
    · rw [List.map_append, observe_append, Run.final front.run, accessList_append, noReads, i₃, observed]
      rfl
  · obtain ⟨t₃, s₃, p₃, c₃, m₃, r₃, pc₃⟩ := h.pa_cjs_fall c₂ i182_l pc₂' rfl rfl safe step i185_l
      (by rw [flag]; exact decide_eq_false bad)
    have i₃ : t₃.map Prod.snd = [i182, i185] := by
      obtain rfl := DeSer.piece_trace_eq p₃ exactTest rfl
      rfl
    obtain ⟨t₄, s₄, p₄, c₄, m₄, r₄, pc₄⟩ := h.pa_jmp c₃ i191_l pc₃ 223 (by decide) (by rw [offset_eq]; rfl)
    have i₄ : t₄.map Prod.snd = [i191] := by
      obtain rfl := DeSer.piece_trace_eq p₄ (one_run dv member e.link 191 i191 i191_l s₃ pc₃ c₃.fr.live c₃.fr.text) rfl
      rfl
    refine ⟨((t₁ ++ t₂) ++ t₃) ++ t₄, s₄, ?_, c₄, ?_, CurAt.same L.cursor (m₄.trans (m₃.trans m₂')), ?_, ?_, ?_⟩
    · simpa only [bad, decide_false, Bool.false_eq_true, ite_false] using (front.append p₃).append p₄
    · simpa [bad] using pc₄
    · exact ⟨by rw [r₄, r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.dst],
        by rw [r₄, r₃]; exact rsi₂,
        by rw [r₄, r₃, r₂, r₁, Regs.get_set_same],
        by rw [r₄, r₃, r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide), L.size]⟩
    · simp [booleanCode, bad, i₁, i₂, i₃, i₄]
    · rw [List.map_append, observe_append, Run.final (front.append p₃).run, accessList_append, i₄]
      have noJumpReads : accessList (observe s₃ [i191]) = [] := by simp [observe, accessList, accessOf_jmp]
      rw [noJumpReads, List.append_nil, List.map_append, observe_append, Run.final front.run,
        accessList_append, noReads, i₃, observed]
      rfl

set_option maxHeartbeats 2000000 in
theorem leaf_boolean_of_finish {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (bool : (nd m₁ a).kind = kindBoolean) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (close : LeafFinishPair e₁ e₂ m₁ m₂ a) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have enough₂ : ¬endAddr m₂ a - pos m₂ a < (nd m₂ a).sszSize := by rwa [node, A.endAddr, A.cursorPos]
  have fix₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [node]
  have bool₂ : (nd m₂ a).kind = kindBoolean := by rwa [node]
  have bytesPos : 0 < endAddr m₁ a - pos m₁ a := by omega
  have byte : byteAt m₂ (pos m₂ a) = byteAt m₁ (pos m₁ a) := by
    rw [A.cursorPos]
    simpa only [Nat.add_zero] using Ssz.Proofs.Reference.Frame.byteAt_same A.payload 0 bytesPos
  obtain ⟨t₁, v₁, p₁, c₁, pc₁, cu₁, d₁, i₁, a₁⟩ := boolean_run h₁ L₁ enough fixed bool
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, cu₂, d₂, i₂, a₂⟩ := boolean_run h₂ L₂ enough₂ fix₂ bool₂
  rw [byte] at p₂ pc₂ i₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      unfold booleanCode at hi
      split at hi <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      · rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, A.cursorPos]
  have posEnd : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
  have boundEnd : pos m₁ a + (nd m₁ a).sszSize ≤ endAddr m₁ a := by omega
  by_cases bad : 1 < (byteAt m₁ (pos m₁ a)).toNat
  · have stop₁ : v₁.rip = pcOf dv e₁.link 2042 := by simpa [bad] using pc₁
    have stop₂ : v₂.rip = pcOf dv e₂.link 2042 := by simpa [bad] using pc₂
    have bad₁ : walk m₁ a = .error Ssz.Status.NOT_A_BIT := by
      have cont : (nd m₁ a).kind ≠ kindContainer := by rw [bool]; decide
      have vec : (nd m₁ a).kind ≠ kindVector := by rw [bool]; decide
      rw [walk_step, pa_step_leaf place fixed cont vec]
      unfold decLeaf
      have fit : ¬endAddr m₁ a < (st0 m₁ a).pos + (nd m₁ a).sszSize := by
        change ¬endAddr m₁ a < pos m₁ a + _
        omega
      rw [if_neg (fun hb => hb sc), if_neg fit, if_pos (show (nd m₁ a).kind = kindBoolean ∧
        1 < (byteAt m₁ (st0 m₁ a).pos).toNat from ⟨bool, bad⟩)]
      rfl
    have bad₂ : walk m₂ a = .error Ssz.Status.NOT_A_BIT := by
      rw [walk_eq] at bad₁ ⊢
      exact ((walk_same A h₁.entry).1 _).mpr bad₁
    obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, F₁, F₂, r₁, r₂, m₁', m₂', ax₁, ax₂, U⟩ :=
      refusal_code_same h₁ h₂ E c₁.fr c₂.fr (c := Ssz.Status.NOT_A_BIT) i2042_l i2047_l (by decide)
        (by rw [offset_eq]; rfl) stop₁ stop₂
    have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [m₁']; exact cu₁.keepM (pa_meas_of_err h₁.entry bad₁)
    have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [m₂']; exact cu₂.keepM (pa_meas_of_err h₂.entry bad₂)
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, BodyEnd.refusal F₁ F₂ r₁ r₂ K₁ K₂ (by decide) ax₁ ax₂ bad₁ bad₂,
      SameObs.run_app p₁.run p₂.run S U⟩
  · have stop₁ : v₁.rip = pcOf dv e₁.link 223 := by simpa [bad] using pc₁
    have stop₂ : v₂.rip = pcOf dv e₂.link 223 := by simpa [bad] using pc₂
    have fit : pos m₁ a + (nd m₁ a).sszSize < 2 ^ 64 := Nat.lt_of_le_of_lt boundEnd (u64At_lt _ _)
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, U⟩ := close c₁ c₂ stop₁ stop₂ cu₁ cu₂ d₁ d₂
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S U⟩

theorem leaf_boolean_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (bool : (nd m₁ a).kind = kindBoolean) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have fit : pos m₁ a + (nd m₁ a).sszSize < 2 ^ 64 := by
    have pe := h₁.entry.2.2.2.2.2.2.1
    have et := u64At_lt m₁ (a.ctx + 24)
    change endAddr m₁ a < 2 ^ 64 at et
    omega
  exact leaf_boolean_of_finish h₁ h₂ E A L₁ L₂ place fixed bool sc enough
    (fun c₁ c₂ pc₁ pc₂ cu₁ cu₂ r₁ r₂ => leaf_finish_same h₁ h₂ E A c₁ c₂ pc₁ pc₂ cu₁ cu₂ fit r₁.rdi r₂.rdi mode₁ mode₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
