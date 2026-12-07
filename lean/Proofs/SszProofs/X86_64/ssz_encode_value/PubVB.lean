import SszProofs.X86_64.ssz_encode_value.PubVA
import SszProofs.X86_64.ssz_encode_value.VarI

/-! Public trace of the variable size elements (label 70), two runs: the entry (offsets 804 to
826), the head of label 71 (835 to 845) with its exit, and the offset check (847 to 866).

Each piece: a `PathOk` of every run (copied from the one-run proof, see `Setup.var_entry`,
`Setup.var_test`, `Setup.var_chk`), equal access lists (`PathAcc`), `pathN_two`, and the end
states and their facts from the one-run piece of the same length (`TwoN.of_piece`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- The path of `var_entry`, from the entry of label 70. -/
theorem var_entry_ok {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : AtVar e m a u ee c (A % 2 ^ 64)) :
    PathOk e m a pV0 u := by
  have hb := V.base
  have r0 := h.rR
  have room := h.outRoom
  have cf := h.cursorFits
  have dsp := h.depth_sub 136 (by decide)
  have hw := h.w0_nest hbd hs
  have c4 : 4 * c ≤ encodedLength m a := by
    rw [h.len_eq, hw]; exact h.nest_size_le
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a) := by
    rw [h.cursor_read, V.out0.1, ByteArray.size_empty, Nat.add_zero]
  have C40 := h.local_read u.mem 40 (by decide)
  rw [V.cnt] at C40
  set M1 := u.mem.writeSize .q (nv (R e - 136 + 64)) (nv (out m a)) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_store hb.mem 64 (by decide) _
  have C40' : M1.readSize .q (nv (R e - 136 + 40)) = nv c := by
    rw [h.local_read _ 40 (by decide), hM1, h.local_other _ 64 40 (by omega) (by omega) (by omega), V.cnt]
  have ok2 : MemOK e m a (M1.writeSize .q (nv a.cursor) (nv (out m a + 4 * c))) := h.memOK_cursor ok1 _
  have cl : c < 2 ^ 64 := by omega
  have hc4 : (nv c * 4 : Val).toNat = 4 * c := by
    rw [BitVec.toNat_mul, nv_toNat cl]; simp; omega
  simp only [pV0]
  ev_path [hb.live, V.rip, hb.rsp, hb.r13, dsp, SP, h.text_of hb.mem, CR, ← hM1, C40', h.text_of ok1, leaIdx4_step',
    hc4]
  exact ⟨h.cursor_safe_r, h.safe_frame true 64 8 (by decide), h.safe_frame false 40 8 (by decide), h.cursor_safe_w,
    h.text_of ok2, h.safe_frame true 56 8 (by decide)⟩

set_option maxHeartbeats 4000000 in
/-- The path of `var_test` (offsets 835 to 845), at the loop head after `k` elements. -/
theorem var_head_ok {ee c A k : Nat} {u : Cpu} (L : LoopV e m a u ee c A k) :
    PathOk e m a pV1 u ∧ (runPath pV1 u).rip = pcAt e.link 845 ∧ (runPath pV1 u).ms = none ∧
      (runPath pV1 u).mem = u.mem := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pV1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  all_goals ev_path [pV1, hb.live, L.rip, hb.rsp, SP, I56, I40]

/-- Offsets 847 to 862 of `var_chk` and the state after them. -/
theorem ref_ok {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 947) : PathOk e m a [(947, i947)] f := by
  have dsp := h.depth_sub 136 (by decide)
  ev_path [hb.live, pc, hb.rsp, dsp, SP, h.text_of hb.mem]

set_option maxHeartbeats 4000000 in
theorem var_chk_ok {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 847) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) :
    PathOk e m a pChk u ∧ Base e m a (runPath pChk u) ∧ (runPath pChk u).rip = pcAt e.link 866 ∧
      Cc.ne.eval (runPath pChk u).flags = decide (2 ^ 32 ≤ o) := by
  have dsp := h.depth_sub 136 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a + o) := by rw [h.cursor_read, hcur]
  have I64 : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by rw [h.local_read _ 64 (by decide), hst]
  have hsub := sub_out (out m a) o ho
  have ol : o < 2 ^ 64 := by omega
  have pA : PathOk e m a pChk u := by
    simp only [pChk]
    ev_path [hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, h.text_of hb.mem]
    exact ⟨h.cursor_safe_r, h.safe_frame false 64 8 (by decide)⟩
  set ua := runPath pChk u with hua
  have fa : ua.rip = pcAt e.link 866 ∧ Cc.ne.eval ua.flags = decide (2 ^ 32 ≤ o) ∧ ua.mem = u.mem ∧
      ua.flags.df = false ∧ ua.ms = none ∧
      (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, ne_shr]
      exact ne32 o ol
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, hb.df, df_sub, df_shift]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · intro g n1 n2 n3
      ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol,
        Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  have ne := fa.2.2.2.2.2
  have hba : Base e m a ua := ⟨fa.2.2.2.2.1, fa.2.2.2.1, by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rbx,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r12,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem,
    by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  exact ⟨pA, hba, fa.1, fa.2.1⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The hypotheses of run 2 from those of run 1. -/
theorem Pr.body₂ (P : Pr e₁ e₂ m₁ m₂ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (Ssz.Reference.nodeRec (D m₁ a) ee).sszSize = 0) :
    encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems ee c A ∧
      (Ssz.Reference.nodeRec (D m₂ a) ee).sszSize = 0 := by
  refine ⟨by rw [P.body]; exact hbd, ?_⟩
  rw [P.nodeRec (P.h₁.elems_lt hbd)]; exact hs

/-- Label 70 (offsets 804 to 826) in both runs. -/
theorem two_var_entry (P : Pr e₁ e₂ m₁ m₂ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (nodeRec (D m₁ a) ee).sszSize = 0) {u₁ u₂ : Cpu}
    (V₁ : AtVar e₁ m₁ a u₁ ee c (A % 2 ^ 64)) (V₂ : AtVar e₂ m₂ a u₂ ee c (A % 2 ^ 64)) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ LoopV e₁ m₁ a t₁ ee c A 0 ∧ LoopV e₂ m₂ a t₂ ee c A 0 := by
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  have hR := P.hR
  obtain ⟨tr₁, t₁, p₁, L₁⟩ := P.h₁.var_entry hbd hs V₁
  obtain ⟨tr₂, t₂, p₂, L₂⟩ := P.h₂.var_entry hbd₂ hs₂ V₂
  have pa : PathAcc pV0 u₁ u₂ := by
    simp only [pV0]
    ev_path [PathAcc, V₁.base.live, V₁.rip, V₁.base.rsp, V₁.base.r13, V₂.base.live, V₂.rip, V₂.base.rsp,
      V₂.base.r13, SP, hR, leaIdx4_step']
  have T := pathN_two P.E pV0 u₁ u₂ l_pV0 (P.h₁.var_entry_ok hbd hs V₁) (P.h₂.var_entry_ok hbd₂ hs₂ V₂) pa
  exact ⟨t₁, t₂, T.of_piece p₁ p₂, L₁, L₂⟩

/-- The head of label 71 (offsets 835 to 845) in both runs: three instructions. -/
theorem two_var_head (P : Pr e₁ e₂ m₁ m₂ a) {ee c A k : Nat} {u₁ u₂ : Cpu}
    (L₁ : LoopV e₁ m₁ a u₁ ee c A k) (L₂ : LoopV e₂ m₂ a u₂ ee c A k) :
    TwoN e₁ e₂ u₁ {runPath pV1 u₁ with rip := pcAt e₁.link (if Cc.ae.eval (runPath pV1 u₁).flags then 943 else 845 + 2)}
      u₂ {runPath pV1 u₂ with rip := pcAt e₂.link (if Cc.ae.eval (runPath pV1 u₂).flags then 943 else 845 + 2)} 3 := by
  have hR := P.hR
  obtain ⟨A₁, r₁, l₁, m₁'⟩ := P.h₁.var_head_ok L₁
  obtain ⟨A₂, r₂, l₂, m₂'⟩ := P.h₂.var_head_ok L₂
  have pa : PathAcc pV1 u₁ u₂ := by
    simp only [pV1]
    ev_path [PathAcc, L₁.base.live, L₁.rip, L₁.base.rsp, L₂.base.live, L₂.rip, L₂.base.rsp, SP, hR]
  have T := pathN_two P.E pV1 u₁ u₂ l_pV1 A₁ A₂ pa
  have J := twoN_jcc P.E 845 .ae 0x60 2 l_845 943 (by decide) (by rw [ev_offset]; decide) r₁ r₂ l₁ l₂
    (by rw [m₁']; exact P.h₁.text_of L₁.base.mem) (by rw [m₂']; exact P.h₂.text_of L₂.base.mem)
    P.h₁.adm.valid P.h₂.adm.valid
  exact (T.append J).cast rfl

/-- The loop test falls through when `k < c` (both runs). -/
theorem two_var_test (P : Pr e₁ e₂ m₁ m₂ a) {ee c A k : Nat} {u₁ u₂ : Cpu}
    (L₁ : LoopV e₁ m₁ a u₁ ee c A k) (L₂ : LoopV e₂ m₂ a u₂ ee c A k) (hk : k < c) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
      (Base e₁ m₁ a t₁ ∧ t₁.rip = pcAt e₁.link 847 ∧ t₁.mem = u₁.mem ∧ t₁.regs = u₁.regs.set .rax (nv k)) ∧
      (Base e₂ m₂ a t₂ ∧ t₂.rip = pcAt e₂.link 847 ∧ t₂.mem = u₂.mem ∧ t₂.regs = u₂.regs.set .rax (nv k)) := by
  obtain ⟨tr₁, t₁, p₁, f₁⟩ := P.h₁.var_test L₁ hk
  obtain ⟨tr₂, t₂, p₂, f₂⟩ := P.h₂.var_test L₂ hk
  exact ⟨t₁, t₂, (two_var_head P L₁ L₂).of_piece p₁ p₂, f₁, f₂⟩

/-- The loop test exits when `k = c` (both runs): label 90. -/
theorem two_var_exit (P : Pr e₁ e₂ m₁ m₂ a) {ee c A : Nat} {u₁ u₂ : Cpu}
    (L₁ : LoopV e₁ m₁ a u₁ ee c A c) (L₂ : LoopV e₂ m₂ a u₂ ee c A c) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ Done e₁ m₁ a t₁ (nestBefore m₁ (cw m₁ a) ee c A c .empty) ∧
      Done e₂ m₂ a t₂ (nestBefore m₂ (cw m₂ a) ee c A c .empty) := by
  obtain ⟨tr₁, t₁, p₁, d₁⟩ := P.h₁.var_exit L₁
  obtain ⟨tr₂, t₂, p₂, d₂⟩ := P.h₂.var_exit L₂
  exact ⟨t₁, t₂, (two_var_head P L₁ L₂).of_piece p₁ p₂, d₁, d₂⟩

/-- The offset check (offsets 847 to 866) in both runs: it passes, or both refuse. -/
theorem two_var_chk (P : Pr e₁ e₂ m₁ m₂ a) {u₁ u₂ : Cpu} (b₁ : Base e₁ m₁ a u₁) (b₂ : Base e₂ m₂ a u₂)
    (r₁ : u₁.rip = pcAt e₁.link 847) (r₂ : u₂.rip = pcAt e₂.link 847) {o : Nat}
    (c₁ : u64At u₁.mem.read a.cursor = out m₁ a + o) (c₂ : u64At u₂.mem.read a.cursor = out m₂ a + o)
    (ho : out m₁ a + o < 2 ^ 64)
    (s₁ : u64At u₁.mem.read (R e₁ - 136 + 64) = out m₁ a) (s₂ : u64At u₂.mem.read (R e₂ - 136 + 64) = out m₂ a) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
      ((o < 2 ^ 32 ∧
        (Base e₁ m₁ a t₁ ∧ t₁.rip = pcAt e₁.link 868 ∧ t₁.mem = u₁.mem ∧
          t₁.regs.get .rcx = nv o ∧ t₁.regs.get .rdx = nv (out m₁ a) ∧
          (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → t₁.regs.get g = u₁.regs.get g)) ∧
        (Base e₂ m₂ a t₂ ∧ t₂.rip = pcAt e₂.link 868 ∧ t₂.mem = u₂.mem ∧
          t₂.regs.get .rcx = nv o ∧ t₂.regs.get .rdx = nv (out m₂ a) ∧
          (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → t₂.regs.get g = u₂.regs.get g))) ∨
       (2 ^ 32 ≤ o ∧ Refused e₁ m₁ a t₁ 31 ∧ Refused e₂ m₂ a t₂ 31)) := by
  have hR := P.hR
  have ho₂ : out m₂ a + o < 2 ^ 64 := by rw [P.outEq]; exact ho
  obtain ⟨tr₁, t₁, n₁, p₁, cs₁⟩ := P.h₁.var_chk b₁ r₁ c₁ ho s₁
  obtain ⟨tr₂, t₂, n₂, p₂, cs₂⟩ := P.h₂.var_chk b₂ r₂ c₂ ho₂ s₂
  obtain ⟨A₁, B₁, i₁, f₁⟩ := P.h₁.var_chk_ok b₁ r₁ c₁ ho s₁
  obtain ⟨A₂, B₂, i₂, f₂⟩ := P.h₂.var_chk_ok b₂ r₂ c₂ ho₂ s₂
  have pa : PathAcc pChk u₁ u₂ := by
    simp only [pChk]
    ev_path [PathAcc, b₁.live, r₁, b₁.r13, b₁.rsp, b₂.live, r₂, b₂.r13, b₂.rsp, SP, hR]
  have T0 := pathN_two P.E pChk u₁ u₂ l_pChk A₁ A₂ pa
  have J := twoN_jcc P.E 866 .ne 0x4f 2 l_866 947 (by decide) (by rw [ev_offset]; decide) i₁ i₂ B₁.live B₂.live
    (P.h₁.text_of B₁.mem) (P.h₂.text_of B₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  have T6 := T0.append J
  by_cases hlt : o < 2 ^ 32
  · rcases cs₁ with ⟨_, n6₁, bb₁, ri₁, mm₁, rc₁, rd₁, rg₁⟩ | ⟨hge, _⟩
    swap
    · omega
    rcases cs₂ with ⟨_, n6₂, bb₂, ri₂, mm₂, rc₂, rd₂, rg₂⟩ | ⟨hge, _⟩
    swap
    · omega
    subst n6₁ n6₂
    exact ⟨t₁, t₂, (T6.cast rfl).of_piece p₁ p₂, Or.inl ⟨hlt, ⟨bb₁, ri₁, mm₁, rc₁, rd₁, rg₁⟩, ⟨bb₂, ri₂, mm₂, rc₂, rd₂, rg₂⟩⟩⟩
  · have hge : 2 ^ 32 ≤ o := by omega
    rcases cs₁ with ⟨hlt', _⟩ | ⟨_, n7₁, Rf₁⟩
    · omega
    rcases cs₂ with ⟨hlt', _⟩ | ⟨_, n7₂, Rf₂⟩
    · omega
    subst n7₁ n7₂
    have T6' : TwoN e₁ e₂ u₁ {runPath pChk u₁ with rip := pcAt e₁.link 947} u₂
        {runPath pChk u₂ with rip := pcAt e₂.link 947} (pChk.length + 1) := by
      have := T6
      simp only [f₁, f₂, decide_eq_true hge, ↓reduceIte] at this
      exact this
    have bX₁ := B₁.rip (pcAt e₁.link 947)
    have bX₂ := B₂.rip (pcAt e₂.link 947)
    have pa2 : PathAcc [(947, i947)] {runPath pChk u₁ with rip := pcAt e₁.link 947}
        {runPath pChk u₂ with rip := pcAt e₂.link 947} := by
      ev_path [PathAcc, bX₁.live, bX₂.live]
    have T7 := T6'.append (pathN_two P.E [(947, i947)] _ _ (by decide +kernel)
      (P.h₁.ref_ok bX₁ rfl) (P.h₂.ref_ok bX₂ rfl) pa2)
    exact ⟨t₁, t₂, (T7.cast rfl).of_piece p₁ p₂, Or.inr ⟨hge, Rf₁, Rf₂⟩⟩

end

end Ssz.X86_64.ssz_encode_value
