import SszProofs.X86_64.ssz_encode_value.FF

/-! Label 45/46: the end of pass 1 (offsets 403 to 500), the pass 2 loop test (509 to 542),
and pass 2 for a fixed field (622, 627). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

/-- Pass 2 loop head (offset 509) after `k` fields. -/
structure LoopF2 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 526
  rbp : u.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element)
  r14 : u.regs.get .r14 = nv v
  cnt : u64At u.mem.read (R e - 136 + 40) = (FS m a).length
  idx : u64At u.mem.read (R e - 136 + 56) = k
  start : u64At u.mem.read (R e - 136 + 64) = out m a
  out : OutH m a u.mem (varBefore (cw m a) v (FS m a) k .empty) (holes2 (FS m a) k)
  hk : k ≤ (FS m a).length

def pG0 : List (Nat × Instr) := [(517, i517)]
theorem l_pG0 : pathListed pG0 = true := by decide +kernel
def pG1 : List (Nat × Instr) := [(526, i526), (531, i531)]
theorem l_pG1 : pathListed pG1 = true := by decide +kernel
theorem l_536 : listed ev 536 [i536] = true := by decide +kernel
def pG2 : List (Nat × Instr) := [(542, i542), (546, i546)]
theorem l_pG2 : pathListed pG2 = true := by decide +kernel
def pG3 : List (Nat × Instr) := [(551, i551)]
theorem l_pG3 : pathListed pG3 = true := by decide +kernel
theorem l_559 : listed ev 559 [i559] = true := by decide +kernel
def pG4 : List (Nat × Instr) := [(661, i661)]
theorem l_pG4 : pathListed pG4 = true := by decide +kernel
theorem l_666 : listed ev 666 [i666] = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- The end of pass 1: offsets 403 to 413 jump to 500, and 500 starts pass 2 at index 0. -/
theorem f1_exit {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu} (L : LoopF1 e m a u v (FS m a).length) :
    ∃ tr t, Piece e m a u t tr 4 ∧ LoopF2 e m a t v 0 := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pF1 u := by
    simp only [pF1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pF1 pA
  set ua := runPath pF1 u with hua
  have fa : ua.rip = pcAt e.link 421 ∧ Cc.ae.eval ua.flags = decide ((nv (FS m a).length).toNat ≤ (nv (FS m a).length).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv (FS m a).length) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 421 .ae 0x5e 2 l_421 517 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1, decide_eq_true (Nat.le_refl _), if_pos rfl] at pj
  set ub := {ua with rip := pcAt e.link 517} with hub
  have pB : PathOk e m a pG0 ub := by
    simp only [pG0]
    ev_path [hba.live, hub, hba.rsp, SP, dsp, h.text_of hba.mem]
    exact h.safe_frame true 56 8 (by decide)
  obtain ⟨trB, qB⟩ := path_piece _ ub l_pG0 pB
  set uc := runPath pG0 ub with huc
  set M1 := u.mem.writeSize .q (nv (R e - 136 + 56)) 0#64 with hM1
  have fc : uc.rip = pcAt e.link 526 ∧ uc.mem = M1 ∧ uc.regs = ua.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG0, huc, hub, hba.live, hba.rsp, SP, fa.2.2.1, hba.df]
    all_goals rfl
  have ok1 : MemOK e m a M1 := h.memOK_store hb.mem 56 (by decide) _
  have lo : ∀ d, d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd hn
    rw [fc.2.1, hM1, h.local_other _ 56 d (by omega) hd (by omega)]
  have rg : ∀ g, g ≠ .rax → uc.regs.get g = u.regs.get g := fun g hg => by rw [fc.2.2.1, ne g hg]
  refine ⟨_, _, (qA.append pj).append qB, ⟨⟨fc.2.2.2.1, fc.2.2.2.2, by rw [rg _ (by decide)]; exact hb.rsp,
    by rw [rg _ (by decide)]; exact hb.rbx, by rw [rg _ (by decide)]; exact hb.r12,
    by rw [rg _ (by decide)]; exact hb.r13, by rw [fc.2.1]; exact ok1,
    by rw [lo 32 (by decide) (by decide)]; exact hb.kind,
      by rw [lo 72 (by decide) (by decide)]; exact hb.saved⟩, fc.1, by rw [rg _ (by decide)]; exact L.rbp,
    by rw [rg _ (by decide)]; exact L.r14, by rw [lo 40 (by decide) (by decide)]; exact L.cnt,
    by rw [fc.2.1, hM1, h.local_same _ 56 (by decide)]; rfl,
    by rw [lo 64 (by decide) (by decide)]; exact L.start, ?_, Nat.zero_le _⟩⟩
  rw [var_zero, ← fixed_all, fc.2.1, hM1]
  exact outH_mono (h.outH_frameX L.out (h.fixed_le_w0 hbd _) _ (by omega) (by omega) _) (holes12 _)

end Setup

end Ssz.X86_64.ssz_encode_value
