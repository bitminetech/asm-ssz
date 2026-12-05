import SszProofs.X86_64.ssz_encode_value.PubVB

/-! Public trace of the variable size elements, two runs: the write mode test and the offset
store (offsets 868 to 876), in both runs.

`Setup.var_mid_tail` is the second half of `Setup.var_mid` with the exact length and the paths
exposed (`PathOk` of the test and, in write mode, of the store). `two_var_mid` runs both. -/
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
/-- Offsets 868 to 876 (`var_mid` after the offset check): the paths, and the state at offset 878. -/
theorem var_mid_tail {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u u1 u2 : Cpu} (L : LoopV e m a u ee c A k) (hk : k < c)
    (mem1 : u1.mem = u.mem) (regs1 : u1.regs = u.regs.set .rax (nv k))
    (hb1 : Base e m a u2) (rip1 : u2.rip = pcAt e.link 868) (mem2 : u2.mem = u1.mem)
    (rcx2 : u2.regs.get .rcx = nv (nestBefore m (cw m a) ee c A k .empty).size)
    (rdx2 : u2.regs.get .rdx = nv (out m a))
    (rg2 : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → u2.regs.get g = u1.regs.get g)
    (hlt : (nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32) :
    (PathOk e m a pV2 u2 ∧ (runPath pV2 u2).rip = pcAt e.link 873 ∧ (runPath pV2 u2).ms = none ∧
      (runPath pV2 u2).mem = u2.mem ∧ (runPath pV2 u2).regs = u2.regs ∧
      (writes m a = true → PathOk e m a pV3
        {runPath pV2 u2 with rip := pcAt e.link (if Cc.e.eval (runPath pV2 u2).flags then 878 else 873 + 2)})) ∧
    ∃ tr t n, Piece e m a u2 t tr n ∧ MidV e m a t 878 ee c A k ∧
      (writes m a = true ∧ n = 3 ∨ writes m a = false ∧ n = 2) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  set o := nestBefore m (cw m a) ee c A k .empty with ho
  have pc0 : PCall m a ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) := .elemVar hbd hs hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have psz := h.nest_pre_size (ee := ee) (A := A) hk
  have olen : o.size ≤ encodedLength m a := by
    rw [ho]; omega
  have o4 : 4 * c ≤ o.size := h.nest_size_le
  have W := h.ctx_load hb1.mem 16 (by decide)
  have pB : PathOk e m a pV2 u2 := by
    simp only [pV2]
    ev_path [hb1.live, rip1, hb1.rbx, hb1.rsp, dsp, SP, W, h.text_of hb1.mem]
    exact h.ctx_safe 16 (by decide)
  obtain ⟨trB, qB⟩ := path_piece _ u2 l_pV2 pB
  set ub := runPath pV2 u2 with hub
  have fb : ub.rip = pcAt e.link 873 ∧ Cc.e.eval ub.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      ub.mem = u2.mem ∧ ub.regs = u2.regs ∧ ub.flags.df = false ∧ ub.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV2, hub, hb1.live, rip1, hb1.rbx, W, ssz_get_generalized_index.e_sub, df_sub, hb1.df]
    rfl
  have hbb : Base e m a ub := ⟨fb.2.2.2.2.2, fb.2.2.2.2.1, by rw [fb.2.2.2.1]; exact hb1.rsp,
    by rw [fb.2.2.2.1]; exact hb1.rbx, by rw [fb.2.2.2.1]; exact hb1.r12, by rw [fb.2.2.2.1]; exact hb1.r13,
    by rw [fb.2.2.1]; exact hb1.mem, by rw [fb.2.2.1]; exact hb1.kind,
      by rw [fb.2.2.1]; exact hb1.saved⟩
  have pj := h.jcc_base hbb 873 .e 0x3 2 l_873 878 (by decide) (by rw [ev_offset]; decide) fb.1
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ub.regs.get g = u.regs.get g := fun g hg h2 h3 h4 => by
    rw [fb.2.2.2.1, rg2 g h2 h3 h4, regs1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have mb : ub.mem = u.mem := by rw [fb.2.2.1, mem2, mem1]
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0
      exact (h.writes_iff.mp hw) ((nv_eq_iff (u64_lt _ _) (by decide)).mp c0)
    have pj' := pj
    rw [fb.2.1, hz] at pj'
    simp only [Bool.false_eq_true, if_false] at pj'
    set uc := {ub with rip := pcAt e.link (873 + 2)} with huc
    have rax : ub.regs.get .rax = nv k := by
      rw [fb.2.2.2.1, rg2 .rax (by decide) (by decide) (by decide), regs1, Regs.get_set_same]
    have rcxv : ub.regs.get .rcx = nv o.size := by rw [fb.2.2.2.1]; exact rcx2
    have rdxv : ub.regs.get .rdx = nv (out m a) := by rw [fb.2.2.2.1]; exact rdx2
    have hk4 : (nv k * 4 : Val).toNat = 4 * k := by
      rw [BitVec.toNat_mul, nv_toNat (by omega)]; simp; omega
    have wr : ∀ j < 4, writable m a (nv (out m a + 4 * k + j)) := fun j hj => by
      rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have pC : PathOk e m a pV3 uc := by
      simp only [pV3]
      ev_path [huc, hbb.live, hbb.rsp, SP, dsp, rcxv, rdxv, rax, hk4, Scale.toVal, h.text_of hbb.mem]
      exact h.safe_write _ 4 (by omega) wr
    obtain ⟨trC, qC⟩ := path_piece _ uc l_pV3 pC
    set ud := runPath pV3 uc with hud
    set M' := u.mem.writeSize .d (nv (out m a + 4 * k)) (nv o.size &&& Size.d.mask) with hM'
    have fd : ud.rip = pcAt e.link 878 ∧ ud.mem = M' ∧ ud.flags.df = false ∧ ud.ms = none ∧
        (∀ g, g ≠ .rcx → g ≠ .rdx → ud.regs.get g = ub.regs.get g) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ev_path [pV3, hud, huc, hbb.live, stIdx4_step']
      · ev_path [pV3, hud, huc, hbb.live, rcxv, rdxv, rax, hk4, mb, stIdx4_step']
        exact hM'.symm
      · ev_path [pV3, hud, huc, hbb.live, fb.2.2.2.2.1, df_sub, stIdx4_step']
      · ev_path [pV3, hud, huc, hbb.live, stIdx4_step']
      intro g n1 n2
      ev_path [pV3, hud, huc, hbb.live, stIdx4_step', Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
    have ok' : MemOK e m a M' := h.memOK_dword L.base.mem _ (by omega) wr _
    have rd : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ud.regs.get g = u.regs.get g := fun g n0 n1 n2 n3 => by
      rw [fd.2.2.2.2 g n1 n2, rg g n0 n1 n2 n3]
    have lo : ∀ d, d + 8 ≤ 144 → u64At ud.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
      fun d hd => by rw [fd.2.1, hM', h.local_dword _ _ (by omega) wr d hd]
    have hb := L.base
    refine ⟨⟨pB, fb.1, fb.2.2.2.2.2, fb.2.2.1, fb.2.2.2.1, fun _ => ?_⟩, _, _, _, (qB.append pj').append qC,
      ⟨⟨fd.2.2.2.1, fd.2.2.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
      by rw [fd.2.1]; exact ok', by rw [lo 32 (by decide)]; exact hb.kind,
      by rw [lo 72 (by decide)]; exact hb.saved⟩, fd.1,
      by rw [rd _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by rw [lo 40 (by decide)]; exact L.cnt, by rw [lo 48 (by decide)]; exact L.ptr,
      by rw [lo 56 (by decide)]; exact L.idx, by rw [lo 64 (by decide)]; exact L.start, ?_, hk⟩, Or.inl ⟨hw, rfl⟩⟩
    · rw [fb.2.1, hz]
      simpa only [Bool.false_eq_true, if_false] using pC
    · rw [fd.2.1, h.nest_pre_eq]
      have o4' := h.nest_size_le (ee := ee) (c := c) (A := A) (k := k)
      exact outH_mono (h.outH_patch hw L.out (at_ := 4 * k) (by omega) olen o.size (by omega)) (holes_next k c)
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      have c0 : ctxWrite m a.ctx = 0 := by
        by_contra c1; exact hw (h.writes_iff.mpr c1)
      rw [c0]; rfl
    rw [fb.2.1, hz] at pj
    simp only [if_true] at pj
    have hb := L.base
    refine ⟨⟨pB, fb.1, fb.2.2.2.2.2, fb.2.2.1, fb.2.2.2.1, fun hw' => absurd hw' hw⟩, _, _, _, qB.append pj,
      ⟨hbb.rip _, rfl,
      by show ub.regs.get .rbp = _; rw [rg _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.cnt, by show u64At ub.mem.read _ = _; rw [mb]; exact L.ptr,
      by show u64At ub.mem.read _ = _; rw [mb]; exact L.idx, by show u64At ub.mem.read _ = _; rw [mb]; exact L.start,
      ?_, hk⟩, Or.inr ⟨Bool.eq_false_iff.mpr hw, rfl⟩⟩
    show OutH m a ub.mem _ _
    rw [mb]
    exact outH_nowrite (Bool.eq_false_iff.mpr hw) L.out (by rw [h.nest_pre_size hk])

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Offsets 868 to 876 in both runs: the write mode test and the offset store. -/
theorem two_var_mid (P : Pr e₁ e₂ m₁ m₂ a) {ee c A k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (nodeRec (D m₁ a) ee).sszSize = 0) {u₁ u₂ u1₁ u1₂ u2₁ u2₂ : Cpu}
    (L₁ : LoopV e₁ m₁ a u₁ ee c A k) (L₂ : LoopV e₂ m₂ a u₂ ee c A k) (hk : k < c)
    (mem1₁ : u1₁.mem = u₁.mem) (regs1₁ : u1₁.regs = u₁.regs.set .rax (nv k))
    (mem1₂ : u1₂.mem = u₂.mem) (regs1₂ : u1₂.regs = u₂.regs.set .rax (nv k))
    (hb₁ : Base e₁ m₁ a u2₁) (rip₁ : u2₁.rip = pcAt e₁.link 868) (mem2₁ : u2₁.mem = u1₁.mem)
    (hb₂ : Base e₂ m₂ a u2₂) (rip₂ : u2₂.rip = pcAt e₂.link 868) (mem2₂ : u2₂.mem = u1₂.mem) {o : Nat}
    (ho₁ : (nestBefore m₁ (cw m₁ a) ee c A k .empty).size = o)
    (ho₂ : (nestBefore m₂ (cw m₂ a) ee c A k .empty).size = o)
    (rcx₁ : u2₁.regs.get .rcx = nv o) (rcx₂ : u2₂.regs.get .rcx = nv o)
    (rdx₁ : u2₁.regs.get .rdx = nv (out m₁ a)) (rdx₂ : u2₂.regs.get .rdx = nv (out m₂ a))
    (rg₁ : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → u2₁.regs.get g = u1₁.regs.get g)
    (rg₂ : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → u2₂.regs.get g = u1₂.regs.get g)
    (hlt : o < 2 ^ 32) :
    ∃ t₁ t₂, Two e₁ e₂ u2₁ t₁ u2₂ t₂ ∧ MidV e₁ m₁ a t₁ 878 ee c A k ∧ MidV e₂ m₂ a t₂ 878 ee c A k := by
  have hR := P.hR
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  obtain ⟨⟨pB₁, r₁, l₁, mm₁, rgg₁, wr₁⟩, tr₁, t₁, n₁, p₁, M₁, hn₁⟩ := P.h₁.var_mid_tail hbd hs L₁ hk mem1₁ regs1₁
    hb₁ rip₁ mem2₁ (by rw [rcx₁, ho₁]) rdx₁ rg₁ (by rw [ho₁]; exact hlt)
  obtain ⟨⟨pB₂, r₂, l₂, mm₂, rgg₂, wr₂⟩, tr₂, t₂, n₂, p₂, M₂, hn₂⟩ := P.h₂.var_mid_tail hbd₂ hs₂ L₂ hk mem1₂ regs1₂
    hb₂ rip₂ mem2₂ (by rw [rcx₂, ho₂]) rdx₂ rg₂ (by rw [ho₂]; exact hlt)
  have pa : PathAcc pV2 u2₁ u2₂ := by
    simp only [pV2]
    ev_path [PathAcc, hb₁.live, rip₁, hb₁.rbx, hb₂.live, rip₂, hb₂.rbx, SP, hR]
  have T0 := pathN_two P.E pV2 u2₁ u2₂ l_pV2 pB₁ pB₂ pa
  have J := twoN_jcc P.E 873 .e 0x3 2 l_873 878 (by decide) (by rw [ev_offset]; decide) r₁ r₂ l₁ l₂
    (by rw [mm₁]; exact P.h₁.text_of hb₁.mem) (by rw [mm₂]; exact P.h₂.text_of hb₂.mem)
    P.h₁.adm.valid P.h₂.adm.valid
  have T2 := T0.append J
  by_cases hw : writes m₁ a = true
  · have hw₂ : writes m₂ a = true := by rw [P.writesEq]; exact hw
    rcases hn₁ with ⟨_, rfl⟩ | ⟨hw', _⟩
    swap
    · rw [hw] at hw'; exact absurd hw' (by decide)
    rcases hn₂ with ⟨_, rfl⟩ | ⟨hw', _⟩
    swap
    · rw [hw₂] at hw'; exact absurd hw' (by decide)
    have rax₁ : u2₁.regs.get .rax = nv k := by rw [rg₁ .rax (by decide) (by decide) (by decide), regs1₁, Regs.get_set_same]
    have rax₂ : u2₂.regs.get .rax = nv k := by rw [rg₂ .rax (by decide) (by decide) (by decide), regs1₂, Regs.get_set_same]
    have pa3 : PathAcc pV3 {runPath pV2 u2₁ with rip := pcAt e₁.link (if Cc.e.eval (runPath pV2 u2₁).flags then 878 else 873 + 2)}
        {runPath pV2 u2₂ with rip := pcAt e₂.link (if Cc.e.eval (runPath pV2 u2₂).flags then 878 else 873 + 2)} := by
      simp only [pV3]
      ev_path [PathAcc, l₁, l₂, rgg₁, rgg₂, rdx₁, rdx₂, rax₁, rax₂, P.outEq, Scale.toVal]
    have T3 := T2.append (pathN_two P.E pV3 _ _ l_pV3 (wr₁ hw) (wr₂ hw₂) pa3)
    exact ⟨t₁, t₂, (T3.cast rfl).of_piece p₁ p₂, M₁, M₂⟩
  · have hw₂ : writes m₂ a = false := by rw [P.writesEq]; exact Bool.eq_false_iff.mpr hw
    rcases hn₁ with ⟨hw', _⟩ | ⟨_, rfl⟩
    · exact absurd hw' hw
    rcases hn₂ with ⟨hw', _⟩ | ⟨_, rfl⟩
    · rw [hw₂] at hw'; exact absurd hw' (by decide)
    exact ⟨t₁, t₂, (T2.cast rfl).of_piece p₁ p₂, M₁, M₂⟩

end

end Ssz.X86_64.ssz_encode_value
