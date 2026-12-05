import SszProofs.X86_64.ssz_deserialize.Head
import SszProofs.X86_64.ssz_hash_tree_root.Mem
import SszProofs.Reference.HashTreeRootWalk

/-! SETUP_CTX: from the head state at 0x35 to the state at 0x88 (`AtC`), 16 instructions.
`CtxWords` (the `Ctx` at `scratch + 96` with its `write` word `wr`, the `sha` header at
`scratch + 8`), `ctxMem` (the memory after SETUP_CTX). `DCode r` holds what the proofs need
of a routine that starts like `ssz_deserialize_size`. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

theorem nv_nv (x y : Nat) : nv x + nv y = nv (x + y) := (BitVec.ofNat_add x y).symm

/-- A routine that starts like `ssz_deserialize_size`: the head code and SETUP_CTX. -/
structure DCode (r : Routine) extends HeadCode r where
  dz : Val
  l_ctx : listed r 0x35 (ctxD dz) = true
  zero_t : BitVec.ofNat 64 (r.offset + 0x7d) + BitVec.ofNat 64 7 + dz = BitVec.ofNat 64 zeroHashesOffset

def dcode : DCode dsr := { hcode with
  dz := 0x24c
  l_ctx := DeSer.l_ctx_r
  zero_t := by decide }

theorem zero_addr {r : Routine} (C : DCode r) (link : Link) :
    pcOf r link 0x7d + BitVec.ofNat 64 7 + C.dz = link.base + BitVec.ofNat 64 zeroHashesOffset := by
  unfold pcOf
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), C.zero_t]

/-- The words of the `Ctx` (with `write` word `wr`) and of the `sha` header. -/
structure CtxWords (e : Env) (m : Bytes) (a : Args) (wr : Nat) (M : Mem) : Prop where
  nodes : M.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset)
  fields : M.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset)
  write : M.readSize .q (nv (a.scratch + 112)) = nv wr
  sha : M.readSize .q (nv (a.scratch + 128)) = nv (a.scratch + 8)
  zero : M.readSize .q (nv (a.scratch + 136)) = nv (e.link.base.toNat + zeroHashesOffset)
  s0 : M.readSize .q (nv (a.scratch + 8)) = nv 88
  s8 : M.readSize .q (nv (a.scratch + 16)) = nv 24
  s16 : M.readSize .q (nv (a.scratch + 24)) = nv 64

/-- The bytes of the `sha` header and of the `Ctx` words SETUP_CTX writes. -/
def CtxBytes (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 24 p ∨ Within (a.scratch + 96) 48 p

theorem CtxWords.transfer {e : Env} {m : Bytes} {a : Args} {wr : Nat} {M M' : Mem} (h : CtxWords e m a wr M)
    (fit : a.scratch + 144 ≤ 2 ^ 64) (s : ∀ p, CtxBytes a p → M'.read p = M.read p) : CtxWords e m a wr M' := by
  have w (x : Nat) (lo : a.scratch + 8 ≤ x ∧ x + 8 ≤ a.scratch + 32 ∨ a.scratch + 96 ≤ x ∧ x + 8 ≤ a.scratch + 144) :
      M'.readSize .q (nv x) = M.readSize .q (nv x) :=
    read_same x (by omega) (fun j hj => s _ (by
      unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega))
  exact ⟨(w _ (by omega)).trans h.nodes, (w _ (by omega)).trans h.fields, (w _ (by omega)).trans h.write,
    (w _ (by omega)).trans h.sha, (w _ (by omega)).trans h.zero, (w _ (by omega)).trans h.s0,
    (w _ (by omega)).trans h.s8, (w _ (by omega)).trans h.s16⟩

/-- The memory after SETUP_CTX, over the memory `M` before it. -/
def ctxMem (e : Env) (m : Bytes) (a : Args) (M : Mem) : Mem :=
  ((((((((M.writeSize .q (nv (a.scratch + 96)) (nv (a.type + (descriptorAt m a.type).nodesOffset))).writeSize .q
    (nv (a.scratch + 104)) (nv (a.type + (descriptorAt m a.type).fieldsOffset))).writeSize .q (nv (a.scratch + 112)) 0).writeSize .q
    (nv (a.scratch + 120)) 0).writeSize .q (nv (a.scratch + 128)) (nv (a.scratch + 8))).writeSize .q
    (nv (a.scratch + 8)) 0x58).writeSize .q (nv (a.scratch + 16)) 0x18).writeSize .q
    (nv (a.scratch + 24)) 0x40).writeSize .q (nv (a.scratch + 136)) (nv (e.link.base.toNat + zeroHashesOffset))

theorem ctx_words {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) :
    CtxWords e m a 0 (ctxMem e m a M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := omega) only [ctxMem, rd_over, load_store] <;> rfl

theorem ctx_keep {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) (p : Val)
    (hp : ¬CtxBytes a p) : (ctxMem e m a M).read p = M.read p := by
  unfold CtxBytes Within at hp
  simp (disch := omega) only [ctxMem, store_nat_outside]

/-- The state after SETUP_CTX (offset 0x88). -/
structure AtC (r : Routine) (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf r e.link 0x88
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv a.serialized
  r14 : u.regs.get .r14 = nv a.value
  r15 : u.regs.get .r15 = e.cpu.regs.get .r15
  rbp : u.regs.get .rbp = nv a.scratch
  mem : u.mem = ctxMem e m a (M1 e)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem scr_big (hb : Big m a) :
    256 ≤ scratchSize m a.scratch ∧ a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 ∧ a.scratch % 8 = 0 := by
  have := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type h.desc_valid
  unfold scratchNeed scrWork at this
  unfold Big at hb
  exact ⟨by omega, h.scratch_fits, h.entry.2.2.1.1⟩

theorem apScrType : Apart a.scratch (scratchSize m a.scratch) a.type (descriptorAt m a.type).size :=
  h.entry.2.2.2.2.2.2.2.2.2.1

theorem scr_w (x : Nat) (lo : a.scratch ≤ x) (hi : x < a.scratch + scratchSize m a.scratch) : writable m a (nv x) := by
  have := h.scratch_fits
  right; show Within a.scratch (scratchSize m a.scratch) _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem ctx_w (hb : Big m a) (p : Val) (cb : CtxBytes a p) : writable m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  right; show Within a.scratch (scratchSize m a.scratch) p
  rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)

/-- Every stack byte lies outside the scratch and the descriptor. -/
theorem stack_out (p : Val) (hp : stack e p) :
    ¬(a.scratch ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) ∧
    ¬(a.type ≤ p.toNat ∧ p.toNat < a.type + (descriptorAt m a.type).size) := by
  refine ⟨fun c => h.writable_not_stack (Or.inr c) hp, fun c => h.readable_not_stack (Or.inl c) hp⟩

theorem zero_nv {r : Routine} (C : DCode r) : pcOf r e.link 0x35 + BitVec.ofNat 64 0x48 + BitVec.ofNat 64 7 + C.dz =
    nv (e.link.base.toNat + zeroHashesOffset) := by
  rw [pcOf_next, zero_addr C]
  have t := h.adm.valid.text
  have : zeroHashesOffset < textSize := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ctxM_eq {r : Routine} (C : DCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ctxM C.dz u = ctxMem e m a (M1 e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have apS := h.apScrType
  unfold Apart at apS
  have k1 := h.keep0_M1
  have wN : (M1 e).readSize .q (nv (a.type + 8)) = nv (descriptorAt m a.type).nodesOffset :=
    h.desc_u64 k1 8 (by omega)
  have wF : (M1 e).readSize .q (nv (a.type + 24)) = nv (descriptorAt m a.type).fieldsOffset :=
    h.desc_u64 k1 24 (by omega)
  have zz := h.zero_nv C
  simp only [ctxM, ctxM1, ctxF, ctxN, ctxMem, hu.rbp, hu.rdi, hu.mem, hu.rip, zz]
  simp only [ofNat_add_lit]
  rw [wN, rd_over _ _ _ _ (by omega) (by omega) (by omega), wF, nv_nv, nv_nv, Nat.add_comm (descriptorAt m a.type).nodesOffset,
    Nat.add_comm (descriptorAt m a.type).fieldsOffset]

theorem ctx_part {r : Routine} (C : DCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, SPiece e m a u v tr 16 ∧ AtC r e m a v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have dsp := h.dsp
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨tr, p⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r C.member 0x35 (ctxD C.dz) C.l_ctx u
    hu.rip (ctx_straight u hu.live C.dz e.link text tw) (ctx_plain C.dz) (by
      rw [ctx_access u hu.live, hu.rbp, hu.rdi]
      intro acc hacc j hj
      right; right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Allowed, Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        simp only [ofNat_add_lit, nv_nv]
      · exact Or.inl (h.desc_r _ (by omega) (by omega))
      · exact h.scr_w _ (by omega) (by omega)
      · exact Or.inl (h.desc_r _ (by omega) (by omega))
      all_goals exact h.scr_w _ (by omega) (by omega))
    (fun x hx => by rw [ctx_rsp u hu.live C.dz x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rbx, rsp, rbp, r12, r14, r15, r13⟩ := ctx_facts u hu.live C.dz
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [rsp, hu.rsp],
    by rw [rbx, hu.rbp, ofNat_add_lit], by rw [r12, hu.r12], by rw [r13, hu.r13], by rw [r14, hu.r14],
    by rw [r15, hu.r15], by rw [rbp, hu.rbp], by rw [mem, h.ctxM_eq C hu hb]⟩⟩

end Setup

end Ssz.X86_64.ssz_deserialize
