import SszProofs.X86_64.ssz_decode_value.DecodePubBitListHead

/-! The common scan of encodings whose last byte is zero. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (inc_step acc_inc)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

structure BitScan (e : Env) (m : Bytes) (a : Args) (u : Cpu) (s : DState) (k j : Nat) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link j
  cur : CurAt e m a u s
  ptr : u.regs.get .rcx = nv (s.pos + k)
  stop : u.regs.get .rdi = nv (s.pos + scope m a)

private theorem scan_init {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : BitListLabel e m a u r b s 650) :
    ∃ t v, DPiece e m a u v t 1 ∧ BitScan e m a v s 0 653 ∧ t.map Prod.snd = [i650] := by
  have st := movReg_step u L.label.core.fr.live .rcx .rsi 3
  obtain ⟨t, v, P, C, M, pc, regs, _⟩ := h.pa_regstep L.label.core i650_l L.label.pc rfl rfl
    (accessOf_movReg u 3 .rcx .rsi) (len := 3) (dst := .rcx) (by decide)
    (by rw [st]) (by rw [st]; show u.rip + _ = _; rw [L.label.pc, pcOf_next])
    (by rw [st]) (by rw [st]; exact L.label.core.fr.live)
  exact ⟨_, v, P, ⟨C, pc, CurAt.same L.label.cursor M, by rw [regs, Regs.get_set_same, L.start, Nat.add_zero],
    by rw [regs, Regs.get_set_ne _ _ _ _ (by decide), L.stop]⟩, mapped_one P L.label.core L.label.pc i650_l⟩

private theorem scan_check {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState} {k : Nat}
    (L : BitScan e m a u s k 653) (kle : k ≤ scope m a) (span : ¬endAddr m a < s.pos + scope m a) :
    ∃ t v, DPiece e m a u v t 2 ∧ BitScan e m a v s k (if scope m a ≤ k then 2070 else 662) ∧
      t.map Prod.snd = [i653, i656] := by
  obtain ⟨t, v, P, C, M, regs, pc, I⟩ := compare_dispatch h L.core i653_l L.pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rcx .rdi) (cmpRegReg_step u L.core.fr.live .rcx .rdi 3)
    i656_l (T := 2070) (by decide) (by rw [offset_eq]; rfl)
  have bound := e56_of_entry h.entry
  have test : Cc.ae.eval (Flags.sub .q (u.regs.get .rcx) (u.regs.get .rdi) u.flags) =
      decide (scope m a ≤ k) := by
    rw [ae_sub, L.ptr, L.stop, toNat_ofNat_lt (show s.pos + scope m a < 2 ^ 64 by omega),
      toNat_ofNat_lt (show s.pos + k < 2 ^ 64 by omega)]
    exact decide_eq_decide.mpr (by omega)
  rw [test] at pc
  exact ⟨_, _, P, ⟨C, by simpa using pc, CurAt.same L.cur M, by rw [regs, L.ptr], by rw [regs, L.stop]⟩, I⟩

private theorem scan_byte {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState} {k : Nat}
    (L : BitScan e m a u s k 662) (lt : k < scope m a) (span : ¬endAddr m a < s.pos + scope m a)
    (posEq : s.pos = pos m a) :
    ∃ t v, DPiece e m a u v t 4 ∧ BitScan e m a v s (k + 1) (if (byteAt m (s.pos + k)).toNat = 0 then 653 else 672) ∧
      t.map Prod.snd = [i662, i665, i668, i670] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv (s.pos + k), 1⟩] := by
  have bound := e56_of_entry h.entry
  have inside : Within (pos m a) (endAddr m a - pos m a) (nv (s.pos + k)) := by
    unfold Within
    rw [toNat_ofNat_lt (by omega)]
    omega
  obtain ⟨t₁, x, P₁, C₁, M₁, pc₁, regs₁, I₁, A₁⟩ :=
    enc_byte_load h L.core L.cur i662_l L.pc (by decide) (by rw [L.ptr, BitVec.add_zero]) inside
  have st := inc_step x C₁.fr.live .rcx 3
  have ptr : x.regs.get .rcx = nv (s.pos + k) := by rw [regs₁, Regs.get_set_ne _ _ _ _ (by decide), L.ptr]
  obtain ⟨t₂, y, P₂, C₂, M₂, pc₂, regs₂, _⟩ := h.pa_regstep C₁ i665_l pc₁ rfl rfl
    (acc_inc x 3 .rcx) (len := 3) (dst := .rcx) (by decide) (v := nv (s.pos + (k + 1)))
    (by rw [st]; show x.regs.set .rcx (x.regs.get .rcx + 1#64) = _; rw [ptr, ← BitVec.ofNat_add, Nat.add_assoc])
    (by rw [st]; show x.rip + _ = _; rw [pc₁, pcOf_next]) (by rw [st]) (by rw [st]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i665_l
  have A₂ : accessList (observe x (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, acc_inc]
  have byte : y.regs.get .rdx = nv (byteAt m (s.pos + k)).toNat := by
    rw [regs₂, Regs.get_set_ne _ _ _ _ (by decide), regs₁, Regs.get_set_same]
  have x32 : (byteAt m (s.pos + k)).toNat < 2 ^ 32 :=
    lt_trans (show (byteAt m (s.pos + k)).toNat < 256 from (byteAt m (s.pos + k)).toBitVec.isLt) (by decide)
  obtain ⟨t₃, v, P₃, C₃, M₃, regs₃, pc₃, I₃, A₃⟩ := test_eq32_jump h C₂ false pc₂ i668_l i670_l
    (T := 653) (by decide) (by rw [offset_eq]; rfl) byte x32
  have pc : v.rip = pcOf dv e.link (if (byteAt m (s.pos + k)).toNat = 0 then 653 else 672) := by simpa using pc₃
  have cur := CurAt.same L.cur (M₃.trans (M₂.trans M₁))
  have curPos : v.regs.get .rcx = nv (s.pos + (k + 1)) := by rw [regs₃, regs₂, Regs.get_set_same]
  have stop : v.regs.get .rdi = nv (s.pos + scope m a) := by
    rw [regs₃, regs₂, Regs.get_set_ne _ _ _ _ (by decide), regs₁, Regs.get_set_ne _ _ _ _ (by decide), L.stop]
  refine ⟨_, _, (P₁.append P₂).append P₃, ⟨C₃, pc, cur, curPos, stop⟩, ?_, ?_⟩
  · rw [List.map_append, List.map_append, I₁, I₂, I₃] <;> rfl
  · simpa only [List.append_nil] using piece_access_append (P₁.append P₂) P₃
      (piece_access_append P₁ P₂ A₁ A₂) A₃

private theorem scan_trailing {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState} {k : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (L₁ : BitScan e₁ m₁ a u₁ s₁ k 672) (L₂ : BitScan e₂ m₂ a u₂ s₂ k 672)
    (bad : walk m₁ a = .error Ssz.Status.TRAILING_ZEROS) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have P₁ := jmp_piece (m := m₁) (a := a) 672 0x578#64 5 i672_l 2077 (by decide) (by rw [offset_eq]; rfl)
    u₁ L₁.pc L₁.core.fr.live L₁.core.fr.text (by rw [L₁.core.fr.rsp]; exact h₁.dsp) h₁.adm.valid
  have P₂ := jmp_piece (m := m₂) (a := a) 672 0x578#64 5 i672_l 2077 (by decide) (by rw [offset_eq]; rfl)
    u₂ L₂.pc L₂.core.fr.live L₂.core.fr.text (by rw [L₂.core.fr.rsp]; exact h₂.dsp) h₂.adm.valid
  let v₁ : Cpu := {u₁ with rip := pcOf dv e₁.link 2077}
  let v₂ : Cpu := {u₂ with rip := pcOf dv e₂.link 2077}
  have C₁ : Core e₁ m₁ a v₁ := Core.same L₁.core rfl L₁.core.fr.live L₁.core.fr.df rfl rfl rfl rfl
  have C₂ : Core e₂ m₂ a v₂ := Core.same L₂.core rfl L₂.core.fr.live L₂.core.fr.df rfl rfl rfl rfl
  have O : SameObs e₁ e₂ (observe u₁ [i672]) (observe u₂ [i672]) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E (T₁ := [(u₁.rip, i672)])
      (T₂ := [(u₂.rip, i672)]) (blk := [i672]) rfl rfl ?_ ?_
    · intro i hi
      simp only [List.mem_singleton] at hi
      subst i
      rfl
    · simp [observe, accessList, accessOf_jmp]
  exact paired_prefix P₁ P₂ O (paired_refusal_stub h₁ h₂ E A C₁ C₂ (CurAt.same L₁.cur rfl)
    (CurAt.same L₂.cur rfl) mode₁ mode₂ rfl rfl bad (by decide) i2077_l i2082_l (by decide) (by rw [offset_eq]; rfl))

set_option maxHeartbeats 3000000 in
private theorem scan_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {s₁ s₂ : DState} {r b : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (kind : (nd m₁ a).kind = kindBitList) (span₁ : ¬endAddr m₁ a < s₁.pos + scope m₁ a)
    (nz : scope m₁ a ≠ 0) (last : lastB m₁ a s₁ = 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {k : Nat}, k + d = scope m₁ a →
      (∀ i < k, (byteAt m₁ (s₁.pos + i)).toNat = 0) →
      BitScan e₁ m₁ a u₁ s₁ k 653 → BitScan e₂ m₂ a u₂ s₂ k 653 →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have pos₁ := (partAt_facts h₁.entry at₁).2.1
  have pos₂ := (partAt_facts h₂.entry at₂).2.1
  have posEq : s₂.pos = s₁.pos := pos₂.trans (A.cursorPos.trans pos₁.symm)
  have span₂ : ¬endAddr m₂ a < s₂.pos + scope m₂ a := by rwa [A.endAddr, A.scope, posEq]
  induction d with
  | zero =>
    intro u₁ u₂ k eq all L₁ L₂
    have le₁ : k ≤ scope m₁ a := by omega
    have le₂ : k ≤ scope m₂ a := by rwa [A.scope]
    obtain ⟨t₁, v₁, P₁, C₁, j₁⟩ := scan_check h₁ L₁ le₁ span₁
    obtain ⟨t₂, v₂, P₂, C₂, j₂⟩ := scan_check h₂ L₂ le₂ span₂
    have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E j₁ j₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
    have done₁ : scope m₁ a ≤ k := by omega
    have done₂ : scope m₂ a ≤ k := by rwa [A.scope]
    have end₁ : BitScan e₁ m₁ a v₁ s₁ k 2070 := by simpa [done₁] using C₁
    have end₂ : BitScan e₂ m₂ a v₂ s₂ k 2070 := by simpa [done₂] using C₂
    have listZero : (List.range (scope m₁ a)).all (fun i => (byteAt m₁ (s₁.pos + i)).toNat = 0) = true := by
      rw [List.all_eq_true]
      intro i hi
      exact decide_eq_true (all i (by have := List.mem_range.mp hi; omega))
    have bad : walk m₁ a = .error Ssz.Status.NO_DELIMITER := by
      rw [step_bits_zero at₁ kind span₁ nz last, if_pos listZero]
      rfl
    exact paired_prefix P₁ P₂ S (paired_refusal_stub h₁ h₂ E A end₁.core end₂.core end₁.cur end₂.cur mode₁ mode₂
      end₁.pc end₂.pc bad (by decide) i2070_l i2075_l (by decide) (by rw [offset_eq]; rfl))
  | succ d IH =>
    intro u₁ u₂ k eq all L₁ L₂
    have lt₁ : k < scope m₁ a := by omega
    have lt₂ : k < scope m₂ a := by rwa [A.scope]
    obtain ⟨t₁, v₁, P₁, C₁, j₁⟩ := scan_check h₁ L₁ (Nat.le_of_lt lt₁) span₁
    obtain ⟨t₂, v₂, P₂, C₂, j₂⟩ := scan_check h₂ L₂ (Nat.le_of_lt lt₂) span₂
    have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E j₁ j₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
    have A₁ : BitScan e₁ m₁ a v₁ s₁ k 662 := by simpa [show ¬scope m₁ a ≤ k by omega] using C₁
    have A₂ : BitScan e₂ m₂ a v₂ s₂ k 662 := by simpa [show ¬scope m₂ a ≤ k by omega] using C₂
    obtain ⟨x₁, w₁, Q₁, W₁, i₁, d₁⟩ := scan_byte h₁ A₁ lt₁ span₁ pos₁
    obtain ⟨x₂, w₂, Q₂, W₂, i₂, d₂⟩ := scan_byte h₂ A₂ lt₂ span₂ pos₂
    have lookup : byteAt m₂ (s₂.pos + k) = byteAt m₁ (s₁.pos + k) := by
      rw [posEq, pos₁]
      exact Ssz.Proofs.Reference.Frame.byteAt_same A.payload _ (by omega)
    rw [lookup] at W₂
    have U : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E i₁ i₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl
      · rw [i₁] at d₁
        rw [i₂] at d₂
        rw [d₁, d₂, posEq]
    apply paired_prefix P₁ P₂ S
    apply paired_prefix Q₁ Q₂ U
    by_cases z : (byteAt m₁ (s₁.pos + k)).toNat = 0
    · have all' : ∀ i < k + 1, (byteAt m₁ (s₁.pos + i)).toNat = 0 := by
        intro i hi
        by_cases same : i = k
        · simpa [same] using z
        · exact all i (by omega)
      exact IH (by omega) all' (by simpa [z] using W₁) (by simpa [z] using W₂)
    · have has : ¬(List.range (scope m₁ a)).all (fun i => (byteAt m₁ (s₁.pos + i)).toNat = 0) = true := by
        intro h
        exact z (of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr lt₁)))
      have bad : walk m₁ a = .error Ssz.Status.TRAILING_ZEROS := by
        rw [step_bits_zero at₁ kind span₁ nz last, if_neg has]
        rfl
      exact scan_trailing h₁ h₂ E A mode₁ mode₂ (by simpa [z] using W₁) (by simpa [z] using W₂) bad

theorem bit_list_zero_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (kind : (nd m₁ a).kind = kindBitList) (span : ¬endAddr m₁ a < s₁.pos + scope m₁ a)
    (nz : scope m₁ a ≠ 0) (last : lastB m₁ a s₁ = 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : BitListLabel e₁ m₁ a u₁ r b s₁ 650) (L₂ : BitListLabel e₂ m₂ a u₂ r b s₂ 650) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁⟩ := scan_init h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂⟩ := scan_init h₂ L₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_singleton] at hi
      subst i
      rfl
    · simp [observe, accessList, accessOf_movReg]
  exact paired_prefix P₁ P₂ O (scan_loop h₁ h₂ E A mode₁ mode₂ kind span nz last at₁ at₂ (scope m₁ a)
    (by omega) (fun i hi => (Nat.not_lt_zero i hi).elim) C₁ C₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
