import SszProofs.X86_64.ssz_encode_value.FH

/-! Label 46 (pass 2): a fixed field is skipped (offsets 622, 627); a variable field's offset
is stored into its hole in write mode (offsets 544 to 567). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

theorem stIdx1_step' (s : Cpu) (live : s.ms = none) (b i r : GPR) (len : Nat) :
    X86.step ⟨.mov .d (.mem {base := some b, index := some i, scale := Scale.s1, disp := 0x0#64}) (.reg r), len⟩ s =
      {s with mem := s.mem.writeSize .d (s.regs.get b + s.regs.get i * 1) (s.regs.get r &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} :=
  stIdxD_step s live b i r .s1 len

theorem acc_stIdx1 (b i r : GPR) (len : Nat) (s : Cpu) :
    accessOf ⟨.mov .d (.mem {base := some b, index := some i, scale := Scale.s1, disp := 0x0#64}) (.reg r), len⟩ s =
      [⟨true, s.regs.get b + s.regs.get i * 1, 4⟩] :=
  Acc.stIdxD s len b i r .s1

def pH0 : List (Nat × Instr) := [(586, i586)]
theorem l_pH0 : pathListed pH0 = true := by decide +kernel
theorem l_591 : listed ev 591 [i591] = true := by decide +kernel
def pH1 : List (Nat × Instr) := [(561, i561), (565, i565), (570, i570), (593, i593), (597, i597)]
theorem l_pH1 : pathListed pH1 = true := by decide +kernel

/-- Offset 570 in pass 2: field `k`'s offset in its hole, its slot next. -/
structure MidF (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 600
  rcx : u.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k))
  rbp : u.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element)
  r14 : u.regs.get .r14 = nv v
  cnt : u64At u.mem.read (R e - 136 + 40) = (FS m a).length
  idx : u64At u.mem.read (R e - 136 + 56) = k
  start : u64At u.mem.read (R e - 136 + 64) = out m a
  out : OutH m a u.mem (varPre (cw m a) v (FS m a) k .empty) (holes2 (FS m a) (k + 1))
  hk : k < (FS m a).length

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- Pass 2 for a fixed field `k`: nothing but the next index. -/
theorem f2_fixed {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu}
    (L : LoopF2 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = false) :
    ∃ tr t, Piece e m a u t tr 9 ∧ LoopF2 e m a t v (k + 1) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨tr0, u1, q0, hb1, rip1, mem1, rcx1, regs1⟩ := h.f2_test hbd L hk
  rw [hv] at rip1
  simp only [Bool.false_eq_true, if_false] at rip1
  have I56 : u1.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), mem1, L.idx]
  have pB : PathOk e m a pG4 u1 := by
    simp only [pG4]
    ev_path [hb1.live, rip1, hb1.rsp, SP, dsp, I56, h.text_of hb1.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ u1 l_pG4 pB
  set uc := runPath pG4 u1 with huc
  set M2 := u1.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc.rip = pcAt e.link 666 ∧ uc.mem = M2 ∧ uc.regs = u1.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG4, huc, hb1.live, rip1, hb1.rsp, SP, I56, hb1.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hb1.mem 56 (by decide) _
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hb1.rsp,
    by rw [fc.2.2.1]; exact hb1.rbx, by rw [fc.2.2.1]; exact hb1.r12, by rw [fc.2.2.1]; exact hb1.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hb1.kind, by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hb1.saved⟩
  have pE := h.jmp_base hbc 666 0xffffffffffffff6f 2 l_666 526 (by decide) (by rw [ev_offset]; decide) fc.1
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → uc.regs.get g = u.regs.get g := fun g n1 n2 => by
    rw [fc.2.2.1, regs1 g n1 n2]
  have lo : ∀ d, d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), mem1]
  have cl : (FS m a).length < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  refine ⟨_, _, ((q0.append qB).append pE), ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩⟩
  · show uc.regs.get .rbp = _; rw [rg _ (by decide) (by decide)]; exact L.rbp
  · show uc.regs.get .r14 = _; rw [rg _ (by decide) (by decide)]; exact L.r14
  · show u64At uc.mem.read _ = _; rw [lo 40 (by decide) (by decide)]; exact L.cnt
  · show u64At uc.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by omega)]
  · show u64At uc.mem.read _ = _; rw [lo 64 (by decide) (by decide)]; exact L.start
  · show OutH m a uc.mem _ _
    have succ : varBefore (cw m a) v (FS m a) (k + 1) .empty = varBefore (cw m a) v (FS m a) k .empty := by
      rw [var_succ _ _ _ _ hk]; unfold varStep; rw [if_neg (by rw [hv]; decide)]
    rw [succ, fc.2.1, hM2, mem1]
    exact h.outH_frameX (outH_mono L.out (holes2_fixed _ k hk hv)) (h.var_le_w0 hbd k) _ (by omega) (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
