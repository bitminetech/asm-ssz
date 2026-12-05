import SszProofs.X86_64.ssz_encode_value.PubC3

/-! Public trace of the container, part 4: pass 2 in both runs: the loop test, the variable flag,
a fixed field, the end, and the offset of a variable field (check, hole, refusal). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 16000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The loop test of pass 2 (offsets 526 to 536). -/
theorem pc_cmp2 {v k : Nat} {u : Cpu} (L : LoopF2 e m a u v k) :
    PathOk e m a pG1 u ∧ Base e m a (runPath pG1 u) ∧ (runPath pG1 u).rip = pcAt e.link 536 ∧
      Cc.ae.eval (runPath pG1 u).flags = decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pG1 u := by
    simp only [pG1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  set ua := runPath pG1 u with hua
  have fa : ua.rip = pcAt e.link 536 ∧ Cc.ae.eval ua.flags = decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv k) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  exact ⟨pA, hba, fa.1, fa.2.1⟩

/-- Offsets 542 to 559 (`pG2`, `pG3`): the paths, `rcx`, the state before the jump. -/
theorem pc_test2 {k : Nat} {u1 : Cpu} (hb1 : Base e m a u1) (rip1 : u1.rip = pcAt e.link 542)
    (hj : (nd m a).element + k < (D m a).fieldsCount) (rax1 : u1.regs.get .rax = nv k)
    (rbp1 : u1.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element)) :
    PathOk e m a pG2 u1 ∧ (runPath pG2 u1).regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      PathOk e m a pG3 (runPath pG2 u1) ∧ Base e m a (runPath pG3 (runPath pG2 u1)) ∧
      (runPath pG3 (runPath pG2 u1)).rip = pcAt e.link 559 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have k5 : ((nv k <<< 5) * 1 : Val).toNat = 32 * k := shl5_toNat k (by
    have := h.fieldJ_bytes hj 0 (by decide); have := h.layout.1
    unfold Descriptor.fieldAddr fieldStride at *; omega)
  have pB : PathOk e m a pG2 u1 := by
    simp only [pG2]
    ev_path [hb1.live, rip1, hb1.rsp, SP, h.text_of hb1.mem, dsp, rax1]
  set ub := runPath pG2 u1 with hub
  have fb : ub.rip = pcAt e.link 551 ∧ ub.mem = u1.mem ∧ ub.ms = none ∧ ub.flags.df = false ∧
      ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → ub.regs.get g = u1.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (ev_path [pG2, hub, hb1.live, rip1, rax1, rbp1, hb1.df, df_shift, k5, fieldAddr_add])
    intro g n1 n2
    ev_path [pG2, hub, hb1.live, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  have hbb : Base e m a ub := ⟨fb.2.2.1, fb.2.2.2.1, by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rsp,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rbx,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r12,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r13, by rw [fb.2.1]; exact hb1.mem,
    by rw [fb.2.1]; exact hb1.kind,
      by rw [fb.2.1]; exact hb1.saved⟩
  have FL := h.fieldJ_load hbb.mem hj 24 (by decide)
  have pC : PathOk e m a pG3 ub := by
    simp only [pG3]
    ev_path [hbb.live, fb.1, fb.2.2.2.2.1, FL, h.text_of hbb.mem, hbb.rsp, SP, dsp]
    exact h.fieldJ_safe hj 24 (by decide)
  set uc := runPath pG3 ub with huc
  have fc : uc.rip = pcAt e.link 559 ∧ uc.mem = ub.mem ∧ uc.regs = ub.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG3, huc, hbb.live, fb.1, fb.2.2.2.2.1, FL, fb.2.2.2.1, df_logic,
        ssz_get_generalized_index.e_logic]
    all_goals rfl
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbb.rsp,
    by rw [fc.2.2.1]; exact hbb.rbx, by rw [fc.2.2.1]; exact hbb.r12, by rw [fc.2.2.1]; exact hbb.r13,
    by rw [fc.2.1]; exact hbb.mem, by rw [fc.2.1]; exact hbb.kind,
      by rw [fc.2.1]; exact hbb.saved⟩
  exact ⟨pB, fb.2.2.2.2.1, pC, hbc, fc.1⟩

/-- Pass 2 for a fixed field after the test: the path and the jump back to the loop head. -/
theorem pc_fixed2 {v k : Nat} {u u1 : Cpu} (L : LoopF2 e m a u v k) (hb1 : Base e m a u1)
    (rip1 : u1.rip = pcAt e.link 661) (mem1 : u1.mem = u.mem) :
    PathOk e m a pG4 u1 ∧ Base e m a (runPath pG4 u1) ∧ (runPath pG4 u1).rip = pcAt e.link 666 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 : u1.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), mem1, L.idx]
  have pB : PathOk e m a pG4 u1 := by
    simp only [pG4]
    ev_path [hb1.live, rip1, hb1.rsp, SP, dsp, I56, h.text_of hb1.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  set uc := runPath pG4 u1 with huc
  set M2 := u1.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc.rip = pcAt e.link 666 ∧ uc.mem = M2 ∧ uc.regs = u1.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG4, huc, hb1.live, rip1, hb1.rsp, SP, I56, hb1.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hb1.mem 56 (by decide) _
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hb1.rsp,
    by rw [fc.2.2.1]; exact hb1.rbx, by rw [fc.2.2.1]; exact hb1.r12, by rw [fc.2.2.1]; exact hb1.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hb1.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hb1.saved⟩
  exact ⟨pB, hbc, fc.1⟩

/-- The sizes of the walk state of a variable field in pass 2. -/
theorem pc_o64 {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = true) :
    out m a + (varBefore (cw m a) v (FS m a) k .empty).size < 2 ^ 64 ∧
      (FS m a)[k].sszOffset + 4 ≤ (varBefore (cw m a) v (FS m a) k .empty).size := by
  have room := h.outRoom
  have cf := h.cursorFits
  have hole := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry h.entry hbd hk hv
  have pl := h.pass_le_var (v := v) k
  have olen : (varBefore (cw m a) v (FS m a) k .empty).size ≤ encodedLength m a := h.var_le_w0 hbd k
  have hole' : ((FS m a)[k]'hk).sszOffset + 4 ≤ (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size := hole
  have pl' : (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size ≤
      (varBefore (cw m a) v (FS m a) k ByteArray.empty).size := pl
  have hat := Nat.le_trans hole' pl'
  exact ⟨by omega, hat⟩

/-- Offsets 561 to 580 (`pChk2`): the path and the state before the jump. -/
theorem pc_chk2 {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 561) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) :
    PathOk e m a pChk2 u ∧ Base e m a (runPath pChk2 u) ∧ (runPath pChk2 u).rip = pcAt e.link 580 ∧
      Cc.ne.eval (runPath pChk2 u).flags = decide (2 ^ 32 ≤ o) := by
  have dsp := h.depth_sub 136 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a + o) := by rw [h.cursor_read, hcur]
  have I64 : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by rw [h.local_read _ 64 (by decide), hst]
  have hsub := sub_out (out m a) o ho
  have ol : o < 2 ^ 64 := by omega
  have pA : PathOk e m a pChk2 u := by
    simp only [pChk2]
    ev_path [hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, h.text_of hb.mem]
    exact ⟨h.cursor_safe_r, h.safe_frame false 64 8 (by decide)⟩
  set ua := runPath pChk2 u with hua
  have fa : ua.rip = pcAt e.link 580 ∧ Cc.ne.eval ua.flags = decide (2 ^ 32 ≤ o) ∧ ua.mem = u.mem ∧
      ua.flags.df = false ∧ ua.ms = none ∧
      (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, ne_shr]
      exact ne32 o ol
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, hb.df, df_sub, df_shift]
    · ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · intro g n1 n2 n3
      ev_path [pChk2, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol,
        Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  have ne : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g := fa.2.2.2.2.2
  have hba : Base e m a ua := ⟨fa.2.2.2.2.1, fa.2.2.2.1, by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rbx,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r12,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem,
    by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  exact ⟨pA, hba, fa.1, fa.2.1⟩

/-- The check with the offset below 2^32: the one-run piece with its step count. -/
theorem pc_chk2lt {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 561) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) (hlt : o < 2 ^ 32) :
    ∃ tr t, Piece e m a u t tr 6 ∧ (Base e m a t ∧ t.rip = pcAt e.link 586 ∧ t.mem = u.mem ∧
        t.regs.get .rax = nv o ∧ t.regs.get .rdx = nv (out m a) ∧
        (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → t.regs.get g = u.regs.get g)) := by
  obtain ⟨tr, t, n, P, cs⟩ := h.f2_chk hb rip hcur ho hst
  rcases cs with ⟨_, n6, b, r, mm, ra, rd, rg⟩ | ⟨hge, _, _⟩
  · subst n6; exact ⟨tr, t, P, b, r, mm, ra, rd, rg⟩
  · omega

/-- The check with the offset at least 2^32: the refusal. -/
theorem pc_chk2ge {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 561) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) (hge : 2 ^ 32 ≤ o) :
    ∃ tr t, Piece e m a u t tr 7 ∧ Refused e m a t 31 := by
  obtain ⟨tr, t, n, P, cs⟩ := h.f2_chk hb rip hcur ho hst
  rcases cs with ⟨hlt, _, _⟩ | ⟨_, n7, Rf⟩
  · omega
  · subst n7; exact ⟨tr, t, P, Rf⟩

/-- The path of label 281. -/
theorem pc_ref {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 947) : PathOk e m a [(947, i947)] f := by
  have dsp := h.depth_sub 136 (by decide)
  ev_path [hb.live, pc, hb.rsp, dsp, SP, h.text_of hb.mem]

/-- Offsets 586 to 600: the write flag and the offset written into the hole. -/
theorem pc_wr {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u u2 : Cpu}
    (L : LoopF2 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = true)
    (hb1 : Base e m a u2) (rip1 : u2.rip = pcAt e.link 586) (hmem : u2.mem = u.mem)
    (hrg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → u2.regs.get g = u.regs.get g)
    (hrcx : u2.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)))
    (rax2 : u2.regs.get .rax = nv (varBefore (cw m a) v (FS m a) k .empty).size)
    (rdx2 : u2.regs.get .rdx = nv (out m a))
    (hlt : (varBefore (cw m a) v (FS m a) k .empty).size < 2 ^ 32) :
    PathOk e m a pH0 u2 ∧ Base e m a (runPath pH0 u2) ∧ (runPath pH0 u2).rip = pcAt e.link 591 ∧
      (writes m a = false → Cc.e.eval (runPath pH0 u2).flags = true ∧
        MidF e m a {runPath pH0 u2 with rip := pcAt e.link 600} v k) ∧
      (writes m a = true → Cc.e.eval (runPath pH0 u2).flags = false ∧
        (runPath pH0 u2).mem.readSize .q (nv ((D m a).fieldAddr ((nd m a).element + k) + 16)) =
          nv (FS m a)[k].sszOffset ∧
        PathOk e m a pH1 {runPath pH0 u2 with rip := pcAt e.link (591 + 2)} ∧
        Base e m a (runPath pH1 {runPath pH0 u2 with rip := pcAt e.link (591 + 2)}) ∧
        (runPath pH1 {runPath pH0 u2 with rip := pcAt e.link (591 + 2)}).rip = pcAt e.link 600 ∧
        MidF e m a (runPath pH1 {runPath pH0 u2 with rip := pcAt e.link (591 + 2)}) v k) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  have hj := h.fk_lt hbd hk
  obtain ⟨_, _, voff⟩ := h.field_vals (v := v) hk
  set o := varBefore (cw m a) v (FS m a) k .empty with ho
  obtain ⟨ho64, hat⟩ := h.pc_o64 hbd hk hv
  have olen : o.size ≤ encodedLength m a := h.var_le_w0 hbd k
  have W := h.ctx_load hb1.mem 16 (by decide)
  have pB : PathOk e m a pH0 u2 := by
    simp only [pH0]
    ev_path [hb1.live, rip1, hb1.rbx, hb1.rsp, dsp, SP, W, h.text_of hb1.mem]
    exact h.ctx_safe 16 (by decide)
  set ub := runPath pH0 u2 with hub
  have fb : ub.rip = pcAt e.link 591 ∧ Cc.e.eval ub.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      ub.mem = u2.mem ∧ ub.regs = u2.regs ∧ ub.flags.df = false ∧ ub.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pH0, hub, hb1.live, rip1, hb1.rbx, W, ssz_get_generalized_index.e_sub, df_sub, hb1.df]
    rfl
  have hbb : Base e m a ub := ⟨fb.2.2.2.2.2, fb.2.2.2.2.1, by rw [fb.2.2.2.1]; exact hb1.rsp,
    by rw [fb.2.2.2.1]; exact hb1.rbx, by rw [fb.2.2.2.1]; exact hb1.r12, by rw [fb.2.2.2.1]; exact hb1.r13,
    by rw [fb.2.2.1]; exact hb1.mem, by rw [fb.2.2.1]; exact hb1.kind,
      by rw [fb.2.2.1]; exact hb1.saved⟩
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ub.regs.get g = u.regs.get g := fun g n1 n2 n3 n4 => by
    rw [fb.2.2.2.1, hrg g n1 n2 n3 n4]
  have mb : ub.mem = u.mem := by rw [fb.2.2.1, hmem]
  have rcxb : ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) := by
    rw [fb.2.2.2.1]; exact hrcx
  have raxv : ub.regs.get .rax = nv o.size := by rw [fb.2.2.2.1]; exact rax2
  have rdxv : ub.regs.get .rdx = nv (out m a) := by rw [fb.2.2.2.1]; exact rdx2
  have hb := L.base
  have hpre := var_pre_eq (cw m a) v (FS m a) k hk
  have F16 := h.fieldJ_load hbb.mem hj 16 (by decide)
  refine ⟨pB, hbb, fb.1, fun hw => ?_, fun hw => ?_⟩
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      have c0 : ctxWrite m a.ctx = 0 := by
        by_contra c1
        have := h.writes_iff.mpr c1
        simp [hw] at this
      rw [c0]; rfl
    refine ⟨by rw [fb.2.1, hz], ?_⟩
    have psz : (varPre (cw m a) v (FS m a) k .empty).size = o.size := by
      rw [hpre]; exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ hat
    refine ⟨hbb.rip _, rfl,
      by show ub.regs.get .rcx = _; exact rcxb,
      by show ub.regs.get .rbp = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by show ub.regs.get .r14 = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.cnt, by show u64At ub.mem.read _ = _; rw [mb]; exact L.idx,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.start, ?_, hk⟩
    show OutH m a ub.mem _ _
    rw [mb]
    exact outH_nowrite hw L.out psz
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0
      exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    refine ⟨by rw [fb.2.1, hz], by rw [F16, voff], ?_⟩
    set uc := {ub with rip := pcAt e.link (591 + 2)} with huc
    have offl := u64_lt m ((D m a).fieldAddr ((nd m a).element + k) + 16)
    have hat' := hat
    rw [voff] at hat'
    change u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) + 4 ≤ o.size at hat'
    have h1 : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * Scale.s1.toVal).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := by
      rw [BitVec.toNat_mul, nv_toNat offl, show (Scale.s1.toVal).toNat = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt offl]
    have h1' : (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) * 1 : Val).toNat =
        u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := h1
    have wr : ∀ j < 4, writable m a (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) + j)) := fun j hj => by
      rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have pC : PathOk e m a pH1 uc := by
      simp only [pH1]
      ev_path [huc, hbb.live, hbb.rsp, dsp, SP, rcxb, F16, h1, raxv, rdxv, stIdx1_step', acc_stIdx1,
        h.text_of hbb.mem]
      exact ⟨h.fieldJ_safe hj 16 (by decide), h.safe_write _ 4 (by omega) wr⟩
    set ud := runPath pH1 uc with hud
    set M' := u.mem.writeSize .d (nv (out m a + u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)))
      (nv o.size &&& Size.d.mask) with hM'
    have F16u : u.mem.readSize .q (nv ((D m a).fieldAddr ((nd m a).element + k) + 16)) =
        nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16)) := by rw [← mb]; exact F16
    have fd : ud.rip = pcAt e.link 600 ∧ ud.mem = M' ∧ ud.flags.df = false ∧ ud.ms = none ∧
        (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = ub.regs.get g) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, rcxb, raxv, rdxv, mb, F16u, h1, h1', stIdx1_step']
        exact hM'.symm
      · ev_path [pH1, hud, huc, hbb.live, fb.2.2.2.2.1, df_sub, stIdx1_step']
      · ev_path [pH1, hud, huc, hbb.live, stIdx1_step']
      intro g n1 n2 n3
      ev_path [pH1, hud, huc, hbb.live, stIdx1_step', Regs.get_set_ne _ _ _ _ (Ne.symm n1),
        Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
    have ok' : MemOK e m a M' := h.memOK_dword hb.mem _ (by omega) wr _
    have rd : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = u.regs.get g :=
      fun g n0 n1 n2 n3 => by rw [fd.2.2.2.2 g n0 n2 n3, rg g n0 n1 n2 n3]
    have lo : ∀ d, d + 8 ≤ 144 → u64At ud.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
      fun d hd => by rw [fd.2.1, hM', h.local_dword _ _ (by omega) wr d hd]
    have hbd' : Base e m a ud := ⟨fd.2.2.2.1, fd.2.2.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
      by rw [fd.2.1]; exact ok', by rw [lo 32 (by decide)]; exact hb.kind,
      by rw [lo 72 (by decide)]; exact hb.saved⟩
    refine ⟨pC, hbd', fd.1, ⟨hbd', fd.1,
      by rw [fd.2.2.2.2 _ (by decide) (by decide) (by decide)]; exact rcxb,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
      by rw [lo 40 (by decide)]; exact L.cnt, by rw [lo 56 (by decide)]; exact L.idx,
      by rw [lo 64 (by decide)]; exact L.start, ?_, hk⟩⟩
    rw [fd.2.1, hpre, voff]
    exact outH_mono (h.outH_patch hw L.out hat' olen o.size (by omega))
      (fun i hi => holes2_var _ k hk i (by rw [voff]; exact hi))

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The loop test of pass 2 up to and with the jump at 536. -/
theorem pc_two_cmp2 (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat} {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v k)
    (L₂ : LoopF2 e₂ m₂ a u₂ v k) :
    PcN e₁ e₂ u₁ {runPath pG1 u₁ with rip := pcAt e₁.link (if Cc.ae.eval (runPath pG1 u₁).flags then 943 else 536 + 6)}
      u₂ {runPath pG1 u₂ with rip := pcAt e₂.link (if Cc.ae.eval (runPath pG1 u₂).flags then 943 else 536 + 6)} 3 := by
  obtain ⟨pk₁, bs₁, rp₁, -⟩ := P.h₁.pc_cmp2 L₁
  obtain ⟨pk₂, bs₂, rp₂, -⟩ := P.h₂.pc_cmp2 L₂
  have pa : PathAcc pG1 u₁ u₂ := by
    ev_path [PathAcc, pG1, L₁.base.live, L₂.base.live, L₁.rip, L₂.rip, L₁.base.rsp, L₂.base.rsp, P.cR, P.cSP, SP]
  have T := (pc_path P.E pG1 u₁ u₂ l_pG1 pk₁ pk₂ pa).append
    (pc_jcc P.E 536 .ae 0x191 6 l_536 943 (by decide) (by rw [ev_offset]; decide) rp₁ rp₂ bs₁.live bs₂.live
      (P.h₁.text_of bs₁.mem) (P.h₂.text_of bs₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  exact T.congr rfl rfl (by decide)

/-- Pass 2, field `k` below the count: the test of the loop. -/
theorem pc_two_f2cmp (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat} {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v k)
    (L₂ : LoopF2 e₂ m₂ a u₂ v k) (hk : k < (FS m₁ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 3 ∧
      (Base e₁ m₁ a t₁ ∧ t₁.rip = pcAt e₁.link 542 ∧ t₁.mem = u₁.mem ∧ t₁.regs = u₁.regs.set .rax (nv k)) ∧
      (Base e₂ m₂ a t₂ ∧ t₂.rip = pcAt e₂.link 542 ∧ t₂.mem = u₂.mem ∧ t₂.regs = u₂.regs.set .rax (nv k)) := by
  have hk₂ : k < (FS m₂ a).length := P.lt₂ hk
  obtain ⟨T, c₁, c₂⟩ := pc_lift (pc_two_cmp2 P L₁ L₂) (P.h₁.f2_cmp L₁ hk) (P.h₂.f2_cmp L₂ hk₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- The end of pass 2 (offsets 526 to 536, jump to label 90) in both runs. -/
theorem pc_two_f2exit (P : Pr e₁ e₂ m₁ m₂ a) {v : Nat} {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v (FS m₁ a).length)
    (L₂ : LoopF2 e₂ m₂ a u₂ v (FS m₁ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 3 ∧
      Done e₁ m₁ a t₁ (varBefore (cw m₁ a) v (FS m₁ a) (FS m₁ a).length .empty) ∧
      Done e₂ m₂ a t₂ (varBefore (cw m₂ a) v (FS m₂ a) (FS m₂ a).length .empty) := by
  have L₂' : LoopF2 e₂ m₂ a u₂ v (FS m₂ a).length := by rw [P.fsLen]; exact L₂
  obtain ⟨-, -, -, fl₁⟩ := P.h₁.pc_cmp2 L₁
  obtain ⟨-, -, -, fl₂⟩ := P.h₂.pc_cmp2 L₂
  have T0 := pc_two_cmp2 P L₁ L₂
  rw [fl₁] at T0
  rw [fl₂, P.fsLen] at T0
  have T1 : PcN e₁ e₂ u₁ {runPath pG1 u₁ with rip := pcAt e₁.link 943} u₂ {runPath pG1 u₂ with rip := pcAt e₂.link 943} 3 :=
    T0.congr (by simp) (by simp) rfl
  obtain ⟨T, c₁, c₂⟩ := pc_lift T1 (P.h₁.f2_exit L₁) (P.h₂.f2_exit L₂')
  exact ⟨_, _, T, c₁, c₂⟩

/-- Pass 2, field `k`: the test of the variable flag (offsets 526 to 559). -/
theorem pc_two_f2test (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v k) (L₂ : LoopF2 e₂ m₂ a u₂ v k) (hk₁ : k < (FS m₁ a).length)
    (hk₂ : k < (FS m₂ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 7 ∧ PcTestC e₁ m₁ a k hk₁ 561 661 u₁ t₁ ∧ PcTestC e₂ m₂ a k hk₂ 561 661 u₂ t₂ := by
  have hbd₂ := P.bodyEq hbd
  obtain ⟨s₁, s₂, Tc, ⟨hb₁, rip₁, mem₁, regs₁⟩, ⟨hb₂, rip₂, mem₂, regs₂⟩⟩ := pc_two_f2cmp P L₁ L₂ hk₁
  have rax₁ : s₁.regs.get .rax = nv k := by rw [regs₁, Regs.get_set_same]
  have rax₂ : s₂.regs.get .rax = nv k := by rw [regs₂, Regs.get_set_same]
  have rbp₁ : s₁.regs.get .rbp = nv ((D m₁ a).fieldAddr (nd m₁ a).element) := by
    rw [regs₁, Regs.get_set_ne _ _ _ _ (by decide)]; exact L₁.rbp
  have rbp₂ : s₂.regs.get .rbp = nv ((D m₂ a).fieldAddr (nd m₂ a).element) := by
    rw [regs₂, Regs.get_set_ne _ _ _ _ (by decide)]; exact L₂.rbp
  obtain ⟨pB₁, rcx₁, pC₁, bc₁, rc₁⟩ := P.h₁.pc_test2 hb₁ rip₁ (P.h₁.fk_lt hbd hk₁) rax₁ rbp₁
  obtain ⟨pB₂, rcx₂, pC₂, bc₂, rc₂⟩ := P.h₂.pc_test2 hb₂ rip₂ (P.h₂.fk_lt hbd₂ hk₂) rax₂ rbp₂
  have pa2 : PathAcc pG2 s₁ s₂ := by
    ev_path [PathAcc, pG2, hb₁.live, hb₂.live, rip₁, rip₂]
  have pa3 : PathAcc pG3 (runPath pG2 s₁) (runPath pG2 s₂) := by
    ev_path [PathAcc, pG3, rcx₁, rcx₂, P.fieldAddrEq, P.ndEq]
  have T := ((Tc.append (pc_path P.E pG2 s₁ s₂ l_pG2 pB₁ pB₂ pa2)).append
    (pc_path P.E pG3 _ _ l_pG3 pC₁ pC₂ pa3)).append
    (pc_jcc P.E 559 .e 0x64 2 l_559 661 (by decide) (by rw [ev_offset]; decide) rc₁ rc₂ bc₁.live bc₂.live
      (P.h₁.text_of bc₁.mem) (P.h₂.text_of bc₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  obtain ⟨T, c₁, c₂⟩ := pc_lift (C₁ := PcTestC e₁ m₁ a k hk₁ 561 661 u₁) (C₂ := PcTestC e₂ m₂ a k hk₂ 561 661 u₂)
    (T.congr rfl rfl (by decide)) (P.h₁.f2_test hbd L₁ hk₁) (P.h₂.f2_test hbd₂ L₂ hk₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- Pass 2 for a fixed field `k`: nothing but the next index. -/
theorem pc_two_f2fixed (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v k) (L₂ : LoopF2 e₂ m₂ a u₂ v k) (hk₁ : k < (FS m₁ a).length)
    (hk₂ : k < (FS m₂ a).length) (hv₁ : fieldVariable (FS m₁ a)[k] = false) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 9 ∧ LoopF2 e₁ m₁ a t₁ v (k + 1) ∧ LoopF2 e₂ m₂ a t₂ v (k + 1) := by
  have hbd₂ := P.bodyEq hbd
  have hv₂ : fieldVariable (FS m₂ a)[k] = false := by rw [P.fieldEq hbd hk₁ hk₂]; exact hv₁
  obtain ⟨s₁, s₂, Tt, ⟨hb₁, rip₁, mem₁, -⟩, ⟨hb₂, rip₂, mem₂, -⟩⟩ := pc_two_f2test P hbd L₁ L₂ hk₁ hk₂
  rw [hv₁] at rip₁
  rw [hv₂] at rip₂
  simp only [Bool.false_eq_true, if_false] at rip₁ rip₂
  obtain ⟨pB₁, bc₁, rc₁⟩ := P.h₁.pc_fixed2 L₁ hb₁ rip₁ mem₁
  obtain ⟨pB₂, bc₂, rc₂⟩ := P.h₂.pc_fixed2 L₂ hb₂ rip₂ mem₂
  have pa : PathAcc pG4 s₁ s₂ := by
    ev_path [PathAcc, pG4, hb₁.live, hb₂.live, hb₁.rsp, hb₂.rsp, P.cR, P.cSP, SP]
  have T := (Tt.append (pc_path P.E pG4 s₁ s₂ l_pG4 pB₁ pB₂ pa)).append
    (pc_jmp P.E 666 0xffffffffffffff6f 5 l_666 526 (by decide) (by rw [ev_offset]; decide) rc₁ rc₂ bc₁.live bc₂.live
      (P.h₁.text_of bc₁.mem) (P.h₂.text_of bc₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  obtain ⟨T, c₁, c₂⟩ := pc_lift (C₁ := fun t => LoopF2 e₁ m₁ a t v (k + 1)) (C₂ := fun t => LoopF2 e₂ m₂ a t v (k + 1))
    (T.congr rfl rfl (by decide)) (P.h₁.f2_fixed hbd L₁ hk₁ hv₁) (P.h₂.f2_fixed hbd₂ L₂ hk₂ hv₂)
  exact ⟨_, _, T, c₁, c₂⟩

end

end Ssz.X86_64.ssz_encode_value
