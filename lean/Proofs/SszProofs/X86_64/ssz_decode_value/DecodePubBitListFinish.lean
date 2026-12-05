import SszProofs.X86_64.ssz_decode_value.DecodePubBitListStore
import SszProofs.X86_64.ssz_decode_value.PathB5

/-! The bit-list delimiter check and final allocation-cursor update in measurement mode. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (e_sub)

theorem delimiter_check {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} {d : Nat} (L : BitStoreEnd e m a u s d 778) (fit : d < 2 ^ 64) :
    ∃ t v, DPiece e m a u v t 2 ∧ BitStoreEnd e m a v s d (if d = 0 then 817 else 786) ∧
      v.regs = u.regs ∧ v.mem = u.mem ∧ t.map Prod.snd = [i778, i784] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x60#64, 8⟩] := by
  let w := X86.step i778 u
  have step : w = _ := ssz_get_generalized_index.cmpMI_step u L.core.fr.live .rsp 0x60#64 0#64 6
  have access : accessOf i778 u = [⟨false, SP e + 0x60#64, 8⟩] := by
    rw [show accessOf i778 u = _ from accessOf_cmpMI .rsp 0x60#64 0#64 6 u, L.core.fr.rsp]
  have P := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 778 i778 i778_l
    u L.pc L.core.fr.live L.core.fr.text rfl rfl (by
      rw [access]
      intro acc mem k hk
      simp only [List.mem_singleton] at mem
      subst acc
      left
      exact h.stack_local 0x60 (by decide) k hk)
    (by rw [L.core.fr.rsp]; exact h.dsp)
  have pc : w.rip = pcOf dv e.link 784 := by
    rw [step]
    show u.rip + nv 6 = _
    rw [L.pc, pcOf_next]
  have mem : w.mem = u.mem := by rw [step]
  have regs : w.regs = u.regs := by rw [step]
  have live : w.ms = none := by rw [step]; exact L.core.fr.live
  have text : TextLoaded e.link w.mem := by rw [mem]; exact L.core.fr.text
  have dep : (e.cpu.regs.get .rsp + 8 - w.regs.get .rsp).toNat ≤ e.bound := by
    rw [regs, L.core.fr.rsp]
    exact h.dsp
  have flag : Cc.e.eval w.flags = decide (d = 0) := by
    rw [step]
    show Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x60#64)) 0#64 u.flags) = _
    rw [e_sub, L.core.fr.rsp, h.sp_add, L.delimiter]
    exact decide_eq_decide.mpr (nv_eq_lit fit (by decide))
  obtain ⟨v, Q, endPc, R, M, U⟩ :
    ∃ v, DPiece e m a w v [(w.rip, i784)] 1 ∧ v.rip = pcOf dv e.link (if d = 0 then 817 else 786) ∧
      v.regs = w.regs ∧ v.mem = w.mem ∧ v.ms = w.ms := by
    by_cases z : d = 0
    · exact ⟨_, jcc_taken_piece (m := m) (a := a) 784 .e 0x1f#64 2 i784_l 817 (by decide)
        (by rw [offset_eq]; rfl) w pc live text (by simp [flag, z]) dep h.adm.valid,
        by simp [z], rfl, rfl, rfl⟩
    · exact ⟨_, jcc_fall_piece (m := m) (a := a) 784 .e 0x1f#64 2 i784_l w pc live text
        (by simp [flag, z]) dep, by simp [z], rfl, rfl, rfl⟩
  have R' := R.trans regs
  have M' := M.trans mem
  have C : Core e m a v := Core.same L.core M' (U.trans live)
    (by rw [Q.run.df, P.run.df]; exact L.core.fr.df) (congrArg (fun g => g.get .rsp) R')
    (congrArg (fun g => g.get .r13) R') (congrArg (fun g => g.get .rbx) R') (congrArg (fun g => g.get .r12) R')
  refine ⟨_, _, P.append Q, ⟨C, endPc, CurAt.same L.cursor M', by rw [M', L.delimiter]⟩, R', M', rfl, ?_⟩
  change accessList (observe u [i778, i784]) = _
  simp [accessList, observe, access, accessOf_jcc]

set_option maxHeartbeats 2500000 in
private theorem bit_round {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState} {d : Nat}
    (L : BitStoreEnd e m a u s d 817) :
    ∃ t v s', DPiece e m a u v t 6 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v s' ∧
      t.map Prod.snd = [i817, i822, i826, i830, i833, i837] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩, ⟨true, nv a.cursor + 8#64, 8⟩] := by
  obtain ⟨t₁, v₁, P₁, C₁, pc₁, M₁, I₁, Z₁⟩ := stack_load h L.core (d := 0x50) (by decide) (by decide) i817_l L.pc
  have step₂ := addRI_step' v₁ C₁.fr.live .rax 7#64 4
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, _, _⟩ := h.pa_regstep C₁ i822_l pc₁ rfl rfl
    (accessOf_binRegImm v₁ 4 .add .q .rax 7#64) (len := 4) (dst := .rax) (by decide)
    (by rw [step₂]) (by rw [step₂]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [step₂]) (by rw [step₂]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i822_l
  have Z₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, accessOf_binRegImm]
  have step₃ := andRI_step' v₂ C₂.fr.live .rax 0xfffffffffffffff8#64 4
  obtain ⟨t₃, v₃, P₃, C₃, M₃, pc₃, _, _⟩ := h.pa_regstep C₂ i826_l pc₂ rfl rfl
    (accessOf_binRegImm v₂ 4 .and .q .rax 0xfffffffffffffff8#64) (len := 4) (dst := .rax) (by decide)
    (by rw [step₃]) (by rw [step₃]; show v₂.rip + _ = _; rw [pc₂, pcOf_next])
    (by rw [step₃]) (by rw [step₃]; exact C₂.fr.live)
  have I₃ := mapped_one P₃ C₂ pc₂ i826_l
  have Z₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [I₃, observe, accessList, accessOf_binRegImm]
  have step₄ := ssz_get_generalized_index.addRR_step v₃ C₃.fr.live .rax .r8 3
  obtain ⟨t₄, v₄, P₄, C₄, M₄, pc₄, _, _⟩ := h.pa_regstep C₃ i830_l pc₃ rfl rfl
    (accessOf_binRegReg v₃ 3 .add .q .rax .r8) (len := 3) (dst := .rax) (by decide)
    (by rw [step₄]) (by rw [step₄]; show v₃.rip + _ = _; rw [pc₃, pcOf_next])
    (by rw [step₄]) (by rw [step₄]; exact C₃.fr.live)
  have I₄ := mapped_one P₄ C₃ pc₃ i830_l
  have Z₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_binRegReg]
  obtain ⟨t₅, v₅, P₅, C₅, pc₅, _, M₅⟩ := h.pa_store_cur (d := 8) C₄ (Or.inr rfl) i833_l pc₄
  have I₅ := mapped_one P₅ C₄ pc₄ i833_l
  have Z₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [⟨true, nv a.cursor + 8#64, 8⟩] := by
    simp [I₅, observe, accessList, accessOf_store, C₄.fr.r13]
  have cur := cursor_next_after h (CurAt.same L.cursor (M₄.trans (M₃.trans (M₂.trans M₁)))) M₅
  have P₆ := jmp_piece (m := m) (a := a) 837 0x480#64 5 i837_l 1994 (by decide) (by rw [offset_eq]; rfl)
    v₅ pc₅ C₅.fr.live C₅.fr.text (by rw [C₅.fr.rsp]; exact h.dsp) h.adm.valid
  have C₆ : Core e m a {v₅ with rip := pcOf dv e.link 1994} :=
    Core.same C₅ rfl C₅.fr.live C₅.fr.df rfl rfl rfl rfl
  have Z₆ : accessList (observe v₅ [i837]) = [] := by simp [observe, accessList, accessOf_jmp]
  have p₂ := P₁.append P₂
  have p₃ := p₂.append P₃
  have p₄ := p₃.append P₄
  have p₅ := p₄.append P₅
  have o₂ := piece_access_append P₁ P₂ Z₁ Z₂
  have o₃ := piece_access_append p₂ P₃ o₂ Z₃
  have o₄ := piece_access_append p₃ P₄ o₃ Z₄
  have o₅ := piece_access_append p₄ P₅ o₄ Z₅
  refine ⟨_, _, _, p₅.append P₆, C₆, rfl, CurAt.same cur rfl, ?_, ?_⟩
  · change (((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅) ++ [(v₅.rip, i837)]).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, I₄, I₅, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Prod.snd]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append p₅ P₆ o₅ Z₆

theorem round_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState} {d : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : BitStoreEnd e₁ m₁ a u₁ s₁ d 817) (L₂ : BitStoreEnd e₂ m₂ a u₂ s₂ d 817) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, _, P₁, C₁, pc₁, U₁, I₁, A₁⟩ := bit_round h₁ L₁
  obtain ⟨t₂, v₂, _, P₂, C₂, pc₂, U₂, I₂, A₂⟩ := bit_round h₂ L₂
  refine ⟨_, _, _, _, _, P₁, P₂, BodyEnd.success C₁ C₂ pc₁ pc₂ U₁ U₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

private theorem skip_clear_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState} {d : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (L₁ : BitStoreEnd e₁ m₁ a u₁ s₁ d 786) (L₂ : BitStoreEnd e₂ m₂ a u₂ s₂ d 786) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, pc₁, M₁, _, I₁, A₁⟩ := mode_jump h₁ L₁.core L₁.cursor L₁.pc mode₁
    (d := 24) i786_l i791_l (T := 817) (by decide) (by rw [offset_eq]; rfl)
  obtain ⟨t₂, v₂, P₂, C₂, pc₂, M₂, _, I₂, A₂⟩ := mode_jump h₂ L₂.core L₂.cursor L₂.pc mode₂
    (d := 24) i786_l i791_l (T := 817) (by decide) (by rw [offset_eq]; rfl)
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂]
  exact paired_prefix P₁ P₂ S (round_same h₁ h₂ E
    ⟨C₁, pc₁, CurAt.same L₁.cursor M₁, by rw [M₁, L₁.delimiter]⟩
    ⟨C₂, pc₂, CurAt.same L₂.cursor M₂, by rw [M₂, L₂.delimiter]⟩)

private theorem bit_finish_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState} {d : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (L₁ : BitStoreEnd e₁ m₁ a u₁ s₁ d 778) (L₂ : BitStoreEnd e₂ m₂ a u₂ s₂ d 778)
    (fit : d < 2 ^ 64) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, _, _, I₁, A₁⟩ := delimiter_check h₁ L₁ fit
  obtain ⟨t₂, v₂, P₂, C₂, _, _, I₂, A₂⟩ := delimiter_check h₂ L₂ fit
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [A₁, A₂, sp]
  apply paired_prefix P₁ P₂ S
  by_cases z : d = 0
  · exact round_same h₁ h₂ E (by simpa [z] using C₁) (by simpa [z] using C₂)
  · exact skip_clear_same h₁ h₂ E mode₁ mode₂ (by simpa [z] using C₁) (by simpa [z] using C₂)

theorem bit_list_store_same (m₁ : Bytes) (a : Args) : BitListStoreAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ s₁ s₂ h₁ h₂ E mode₁ mode₂ delim L₁ L₂
  obtain ⟨t₁, v₁, _, P₁, C₁, I₁, A₁⟩ := bit_store_run h₁ L₁ mode₁
  obtain ⟨t₂, v₂, _, P₂, C₂, I₂, A₂⟩ := bit_store_run h₂ L₂ mode₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [A₁, A₂, sp]
  have lt : lastB m₁ a s₁ < 256 := (byteAt m₁ (s₁.pos + scope m₁ a - 1)).toBitVec.isLt
  have fit : Nat.log2 (lastB m₁ a s₁) < 2 ^ 64 := by have := Nat.log2_le_self (lastB m₁ a s₁); omega
  rw [delim] at C₂
  exact paired_prefix P₁ P₂ S (bit_finish_same h₁ h₂ E mode₁ mode₂ C₁ C₂ fit)

end Ssz.X86_64.ssz_decode_value.DecodePub
