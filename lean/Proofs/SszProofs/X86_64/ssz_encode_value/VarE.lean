import SszProofs.X86_64.ssz_encode_value.VarD

/-! Label 71 from the loop head to offset 818: the test against the count, the write mode
test, and in write mode the offset store (offsets 784 to 815). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- Offsets 784 to 796: the loop test falls through when `k < c`. -/
theorem var_test {ee c A k : Nat} {u : Cpu} (L : LoopV e m a u ee c A k) (hk : k < c) :
    ∃ tr t, Piece e m a u t tr 3 ∧ Base e m a t ∧ t.rip = pcAt e.link 847 ∧ t.mem = u.mem ∧
      t.regs = u.regs.set .rax (nv k) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pV1 u := by
    simp only [pV1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pV1 pA
  set ua := runPath pV1 u with hua
  have fa : ua.rip = pcAt e.link 845 ∧ Cc.ae.eval ua.flags = decide ((nv c).toNat ≤ (nv k).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv k) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 845 .ae 0x60 2 l_845 943 (by decide) (by rw [ev_offset]; decide) fa.1
  have cl : c < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  have hz : decide ((nv c).toNat ≤ (nv k).toNat) = false := by
    rw [nv_toNat cl, nv_toNat (by omega)]; simp only [decide_eq_false_iff_not]; omega
  rw [fa.2.1, hz] at pj
  simp only [Bool.false_eq_true, if_false] at pj
  exact ⟨_, _, qA.append pj, hba.rip _, rfl, fa.2.2.1, fa.2.2.2.1⟩


end Setup

def pChk : List (Nat × Instr) := [(847, i847), (851, i851), (856, i856), (859, i859), (862, i862)]
theorem l_pChk : pathListed pChk = true := by decide +kernel
theorem l_866 : listed ev 866 [i866] = true := i866_l

theorem shr32 (x : Nat) (hx : x < 2 ^ 64) : nv x >>> (32 % 64) = nv (x / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nv_toNat hx, Nat.shiftRight_eq_div_pow, nv_toNat (by
    have := Nat.div_le_self x (2 ^ 32); omega)]

theorem shr32' (x : Nat) (hx : x < 2 ^ 64) : nv x >>> 32 = nv (x / 2 ^ 32) := shr32 x hx

theorem ne_shr (a res : Val) (n : Nat) (b1 b2 b3 : Bool) (f : Flags) :
    Cc.ne.eval (Flags.shiftFlags .shr .q a res n b1 b2 b3 f) = !decide (res = 0) := by
  have : (Flags.shiftFlags .shr .q a res n b1 b2 b3 f).zf = decide (res = 0) := by
    delta Flags.shiftFlags
    dsimp only
    simp only [Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
    rw [Bool.eq_iff_iff]; simp
  simp only [Cc.eval, this]

theorem ne32 (x : Nat) (hx : x < 2 ^ 64) : (!decide (nv (x / 2 ^ 32) = 0#64)) = decide (2 ^ 32 ≤ x) := by
  have hd : x / 2 ^ 32 < 2 ^ 64 := by have := Nat.div_le_self x (2 ^ 32); omega
  by_cases c : 2 ^ 32 ≤ x
  · have hp : 0 < x / 2 ^ 32 := Nat.div_pos c (by decide)
    have hne : nv (x / 2 ^ 32) ≠ 0#64 := fun e0 => by
      have := congrArg BitVec.toNat e0
      rw [nv_toNat hd] at this; simp at this; omega
    rw [decide_eq_true c, decide_eq_false hne]; rfl
  · have hz : x / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
    have h0 : nv 0 = 0#64 := rfl
    rw [hz, h0, decide_eq_false c]; rfl

theorem ne32' (x : Nat) (hx : x < 2 ^ 64) : (!decide (nv (x / 4294967296) = 0#64)) = decide (4294967296 ≤ x) := by
  have := ne32 x hx; simpa using this

theorem rax31 : (0x1f#64 &&& Size.d.mask &&& Size.d.mask : Val) = nv 31 := by decide

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem l_947 : listed ev 947 [i947] = true := i947_l

/-- Label 281: `mov $SSZ_RANGE, %eax`, falling into label 280. -/
theorem ref_range {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 947) :
    ∃ tr g, Piece e m a f g tr 1 ∧ Refused e m a g 31 := by
  have dsp := h.depth_sub 136 (by decide)
  have pA : PathOk e m a [(947, i947)] f := by
    ev_path [hb.live, pc, hb.rsp, dsp, SP, h.text_of hb.mem]
  obtain ⟨tr, q⟩ := path_piece _ f (by decide +kernel) pA
  set g := runPath [(947, i947)] f with hg
  have fa : g.rip = pcAt e.link 952 ∧ g.ms = none ∧ g.flags.df = false ∧ g.mem = f.mem ∧
      g.regs = f.regs.set .rax (nv 31) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ev_path [hg, hb.live, pc, hb.df, rax31]
  have ne : ∀ x, x ≠ .rax → g.regs.get x = f.regs.get x := fun x hx => by
    rw [fa.2.2.2.2, Regs.get_set_ne _ _ _ _ (Ne.symm hx)]
  refine ⟨_, g, q, ⟨⟨fa.2.1, fa.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp, by rw [ne _ (by decide)]; exact hb.rbx,
    by rw [ne _ (by decide)]; exact hb.r12, by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.2.1]; exact hb.mem,
    by rw [fa.2.2.2.1]; exact hb.kind,
      by rw [fa.2.2.2.1]; exact hb.saved⟩, fa.1,
    by rw [fa.2.2.2.2, Regs.get_set_same], by decide, by decide⟩⟩

set_option maxHeartbeats 4000000 in
/-- Offsets 847 to 866 and the refusal: the offset `o` of an element must be below 2^32. -/
theorem var_chk {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link 847) {o : Nat}
    (hcur : u64At u.mem.read a.cursor = out m a + o) (ho : out m a + o < 2 ^ 64)
    (hst : u64At u.mem.read (R e - 136 + 64) = out m a) :
    ∃ tr t n, Piece e m a u t tr n ∧
      (o < 2 ^ 32 ∧ n = 6 ∧ Base e m a t ∧ t.rip = pcAt e.link 868 ∧ t.mem = u.mem ∧
        t.regs.get .rcx = nv o ∧ t.regs.get .rdx = nv (out m a) ∧
        (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → t.regs.get g = u.regs.get g) ∨
       2 ^ 32 ≤ o ∧ n = 7 ∧ Refused e m a t 31) := by
  have dsp := h.depth_sub 136 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a + o) := by rw [h.cursor_read, hcur]
  have I64 : u.mem.readSize .q (nv (R e - 136 + 64)) = nv (out m a) := by rw [h.local_read _ 64 (by decide), hst]
  have hsub := sub_out (out m a) o ho
  have ol : o < 2 ^ 64 := by omega
  have pA : PathOk e m a pChk u := by
    simp only [pChk]
    ev_path [hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, h.text_of hb.mem]
    exact ⟨h.cursor_safe_r, h.safe_frame false 64 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pChk pA
  set ua := runPath pChk u with hua
  have fa : ua.rip = pcAt e.link 866 ∧ Cc.ne.eval ua.flags = decide (2 ^ 32 ≤ o) ∧ ua.mem = u.mem ∧
      ua.flags.df = false ∧ ua.ms = none ∧ ua.regs.get .rcx = nv o ∧ ua.regs.get .rdx = nv (out m a) ∧
      (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, ne_shr]
      exact ne32 o ol
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol, hb.df, df_sub, df_shift]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol]
    · intro g n1 n2 n3
      ev_path [pChk, hua, hb.live, rip, hb.r13, hb.rsp, dsp, SP, CR, I64, hsub, shr32 o ol, shr32' o ol,
        Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  have ne : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → ua.regs.get g = u.regs.get g := fa.2.2.2.2.2.2.2
  have hba : Base e m a ua := ⟨fa.2.2.2.2.1, fa.2.2.2.1, by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.rbx,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r12,
    by rw [ne _ (by decide) (by decide) (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem,
    by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 866 .ne 0x4f 2 l_866 947 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1] at pj
  by_cases hc : 2 ^ 32 ≤ o
  · rw [decide_eq_true hc, if_pos rfl] at pj
    obtain ⟨trR, g, qR, Rf⟩ := h.ref_range (hba.rip _) rfl
    exact ⟨_, g, 7, (qA.append pj).append qR, Or.inr ⟨hc, rfl, Rf⟩⟩
  · rw [decide_eq_false hc] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    exact ⟨_, _, 6, qA.append pj, Or.inl ⟨by omega, rfl, hba.rip _, rfl, fa.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1, ne⟩⟩

end Setup

end Ssz.X86_64.ssz_encode_value
