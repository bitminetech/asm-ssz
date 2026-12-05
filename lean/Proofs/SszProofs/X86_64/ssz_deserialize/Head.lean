import SszProofs.X86_64.ssz_deserialize.Entry
import SszProofs.X86_64.ssz_deserialize_size.PreBlocks

/-! ENTER 72, the pre block (ROOT_NODE, the scratch size word, the compare) and `jb`: from
the entry to offset 0x35 (the size check passes) or to label 80 (`BUFFER_TOO_SMALL`),
17 instructions. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rootR)
open Crypto.ARM64.Imported (DataAccess)

theorem enter_df (s : Cpu) (live : s.ms = none) (frame : Val) (len : Nat) :
    (runBlock (enterCode frame len) s).flags.df = s.flags.df := by
  simp only [runBlock, enterCode, List.foldl]
  simp only [push_step, subRsp_step, live]
  exact df_sub _ _ _ _

/-- The only callee. -/
def CallOk (c : String) : Prop := c = "ssz_decode_value"

/-- The bytes an access of direction `w` may touch outside the stack: writes the footprint,
reads the readable bytes, the footprint, and the code. -/
def Allowed (e : Env) (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p ∨ code e.link p

/-- A piece of a run. -/
abbrev SPiece (e : Env) (m : Bytes) (a : Args) := Piece e 4000 (Allowed e m a) CallOk

/-- What the head needs of a routine that starts like `ssz_deserialize_size`. -/
structure HeadCode (r : Routine) where
  member : r ∈ routines
  jE : Nat
  dj : Val
  jE_lt : jE < r.bytes.size
  l_enter : listed r 0 (enterCode 0x48 4) = true
  l_pre : listed r 0x0e preD = true
  l_jb : listed r 0x2f [jbI dj] = true
  jb_t : BitVec.ofNat 64 (r.offset + 0x2f) + BitVec.ofNat 64 6 + dj = BitVec.ofNat 64 (r.offset + jE)

theorem jb_target {r : Routine} (C : HeadCode r) (link : Link) :
    pcOf r link 0x2f + BitVec.ofNat 64 6 + C.dj = pcOf r link C.jE :=
  pcOf_jump r link 0x2f 6 C.jE C.dj C.jb_t

/-- The state after the head, at offset `j`. -/
structure Mid (r : Routine) (e : Env) (m : Bytes) (a : Args) (j : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf r e.link j
  rsp : u.regs.get .rsp = SP e
  rdi : u.regs.get .rdi = nv a.type
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv a.serialized
  r14 : u.regs.get .r14 = nv a.value
  rbp : u.regs.get .rbp = nv a.scratch
  r15 : u.regs.get .r15 = e.cpu.regs.get .r15
  rbx : u.regs.get .rbx = e.cpu.regs.get .rbx
  mem : u.mem = M1 e

/-- The size check passes. -/
abbrev Big (m : Bytes) (a : Args) : Prop := ¬scratchSize m a.scratch < (rootNode m a.type).scratch

def hcode : HeadCode dsr where
  member := by simp [routines]
  jE := 0x2bc
  dj := 0x287
  jE_lt := by decide +kernel
  l_enter := DeSer.l_enter_r
  l_pre := DeSer.l_pre_r
  l_jb := DeSer.l_jb_r
  jb_t := by decide

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem desc_facts :
    let D := descriptorAt m a.type
    a.type % 8 = 0 ∧ a.type + D.size ≤ 2 ^ 64 ∧ 48 ≤ D.nodesOffset ∧
      rootAddr m a + 72 ≤ a.type + D.size ∧ rootAddr m a = a.type + D.nodesOffset + 72 * D.root ∧
      a.type + D.nodesOffset ≤ a.type + D.size ∧ a.type + D.fieldsOffset ≤ a.type + D.size := by
  obtain ⟨d8, fit, n48, _, nf, _, ff, hr, _⟩ := h.desc_valid
  unfold Fits at fit
  have : 72 * (descriptorAt m a.type).root + 72 ≤ 72 * (descriptorAt m a.type).nodesCount := by
    have := Nat.mul_le_mul_left 72 (show (descriptorAt m a.type).root + 1 ≤ (descriptorAt m a.type).nodesCount by omega)
    omega
  unfold nodeStride fieldStride at *
  refine ⟨d8, fit, n48, ?_, ?_, ?_, ?_⟩ <;> (try simp only [rootAddr, Descriptor.nodeAddr, nodeStride] at *) <;>
    (try simp only [descriptorAt] at *) <;> omega

theorem desc_readable (k : Nat) (hk : a.type + k < a.type + (descriptorAt m a.type).size) :
    readable m a (nv (a.type + k)) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  refine Or.inl ?_; show Within a.type (descriptorAt m a.type).size _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem desc_r (x : Nat) (lo : a.type ≤ x) (hi : x < a.type + (descriptorAt m a.type).size) : readable m a (nv x) := by
  have := h.desc_readable (x - a.type) (by omega)
  rwa [show a.type + (x - a.type) = x by omega] at this

/-- A word of the descriptor (bytes `[type + k, type + k + 8)`). -/
theorem desc_u64 {M : Mem} (hk : Keep0 e M) (k : Nat) (hk8 : a.type + k + 8 ≤ a.type + (descriptorAt m a.type).size) :
    M.readSize .q (nv (a.type + k)) = nv (u64At m (a.type + k)) := by
  apply h.u64_off hk
  intro j hj
  have := h.desc_readable (k + j) (by omega)
  rw [← Nat.add_assoc] at this
  exact h.readable_not_stack this

theorem rootNode_eq : rootNode m a.type = nodeAt m (rootAddr m a) := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  unfold rootNode Descriptor.node?
  rw [if_pos hr]; rfl

theorem scratch_r (j : Nat) (hj : j < 8) : readable m a (nv (a.scratch + j)) := by
  obtain ⟨_, s8', sf⟩ := h.entry.2.2.1
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  exact within_nv (by unfold Fits at sf; omega) hj

theorem enter_piece (C : HeadCode dsr) : ∃ tr, SPiece e m a e.cpu (runBlock (enterCode 0x48 4) e.cpu) tr 7 := by
  have rm := h.room
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x48 4
  have safe : SafeAcc e (Allowed e m a) (accessList (observe e.cpu (enterCode 0x48 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    have st (d : Nat) (hd : 8 ≤ d ∧ d ≤ 48) (hj : j < 8) : stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
      rw [h.rsp_sub d (by omega), nv_add, toNat_ofNat_lt (by omega)]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj
    · exact st 8 (by omega) hj
    · exact st 16 (by omega) hj
    · exact st 24 (by omega) hj
    · exact st 32 (by omega) hj
    · exact st 40 (by omega) hj
    · exact st 48 (by omega) hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x48 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 4000 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact h.depth_le _ 0 (by omega) (by simp)
    · exact h.depth_le _ 8 (by omega) rfl
    · exact h.depth_le _ 16 (by omega) rfl
    · exact h.depth_le _ 24 (by omega) rfl
    · exact h.depth_le _ 32 (by omega) rfl
    · exact h.depth_le _ 40 (by omega) rfl
    · exact h.depth_le _ 48 (by omega) rfl
  exact block_piece dsr C.member 0 (enterCode 0x48 4) C.l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x48 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

/-- The head: ENTER, the pre block and `jb`, 17 instructions, to 0x35 when the size check
passes, else to label 80. -/
theorem head (C : HeadCode dsr) : ∃ tr u, SPiece e m a e.cpu u tr 17 ∧
    Mid dsr e m a (if scratchSize m a.scratch < (rootNode m a.type).scratch then C.jE else 0x35) u := by
  have rm := h.room
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece C
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x48 4
  generalize hs1 : runBlock (enterCode 0x48 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 120 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcOf dsr e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next dsr e.link 0 14
  have dsp := h.dsp
  obtain ⟨l2, rip2, mem2, r132, r142, rbp, r12, rax, rsp2, rdi2, rbx2, r152, cf2, df2⟩ := pre_facts s1 l1
  obtain ⟨d8, fit, n48, rA, rE, nE, _⟩ := h.desc_facts
  have rdi1 : s1.regs.get .rdi = nv a.type := by rw [g1 .rdi (by decide), h.rdi]
  have rdx1 : s1.regs.get .rdx = nv a.scratch := by rw [g1 .rdx (by decide), h.rdx]
  have w40 : s1.mem.readSize .q (s1.regs.get .rdi + 0x28) = nv (descriptorAt m a.type).root := by
    rw [rdi1, nv_add]; exact h.desc_u64 k1 40 (by omega)
  have w8 : s1.mem.readSize .q (s1.regs.get .rdi + 8) = nv (descriptorAt m a.type).nodesOffset := by
    rw [rdi1, nv_add]; exact h.desc_u64 k1 8 (by omega)
  have hroot : rootR s1 = nv (rootAddr m a) := by
    unfold rootR
    rw [w40, w8, rdi1, rE]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show (0x48 : Val).toNat = 72 from rfl]
    have : a.type + (descriptorAt m a.type).nodesOffset + 72 * (descriptorAt m a.type).root < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    have h1 : (descriptorAt m a.type).root % 2 ^ 64 * 72 % 2 ^ 64 = 72 * (descriptorAt m a.type).root := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, Nat.mod_eq_of_lt (show (descriptorAt m a.type).nodesOffset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.type < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have sfit := h.scratch_fits
  have sz : s1.mem.readSize .q (s1.regs.get .rdx + 0) = nv (scratchSize m a.scratch) := by
    rw [rdx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero]
    apply h.u64_off k1
    intro j hj
    exact h.readable_not_stack (h.scratch_r j hj)
  have scr : s1.mem.readSize .q (rootR s1 + 0x40) = nv (rootNode m a.type).scratch := by
    rw [hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, h.rootNode_eq]
    show _ = nv (u64At m (rootAddr m a + 64))
    have e1 : rootAddr m a + 64 = a.type + (rootAddr m a + 64 - a.type) := by omega
    rw [e1]
    exact h.desc_u64 k1 _ (by omega)
  obtain ⟨tr2, p2⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr C.member 0x0e preD C.l_pre s1 pc1
    (pre_straight s1 l1 e.link t1) pre_plain (by
      have addj (X j : Nat) (hj : j < 8) : nv X + BitVec.ofNat 64 j = nv (X + j) := by
        rw [nv_add, toNat_ofNat_lt (by omega)]
      rw [pre_access s1 l1]
      intro acc hacc j hj
      right; right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only [Allowed, Bool.false_eq_true, if_false] at hj ⊢ <;> left
      · rw [rdi1, nv_add, show (0x28 : Val).toNat = 40 from rfl, addj _ _ hj, Nat.add_assoc]
        exact h.desc_readable _ (by omega)
      · rw [rdi1, nv_add, show (8 : Val).toNat = 8 from rfl, addj _ _ hj, Nat.add_assoc]
        exact h.desc_readable _ (by omega)
      · rw [rdx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero, addj _ _ hj]
        exact h.scratch_r j hj
      · rw [hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, addj _ _ hj,
          show rootAddr m a + 64 + j = a.type + (rootAddr m a + 64 + j - a.type) by omega]
        exact h.desc_readable _ (by omega))
    (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact dsp)
  generalize hs2 : runBlock preD s1 = s2 at p2 l2 rip2 mem2 r132 r142 rbp r12 rax rsp2 rdi2 rbx2 r152 cf2 df2
  have pc2 : s2.rip = pcOf dsr e.link 0x2f := by rw [rip2, pc1, pcOf_next]
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact t1
  have sp2 : s2.regs.get .rsp = SP e := by rw [rsp2, sp1]
  have p3 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr C.member 0x2f (jbI C.dj) C.l_jb s2 pc2 l2 t2
    rfl rfl (by simp [jbI, accessOf_jcc, safeAcc_nil]) (by rw [sp2]; exact dsp)
  have sl : scratchSize m a.scratch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have nl : (rootNode m a.type).scratch < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.b.eval s2.flags = decide (scratchSize m a.scratch < (rootNode m a.type).scratch) := by
    show s2.flags.cf = _
    rw [cf2, sz, scr, toNat_ofNat_lt sl, toNat_ofNat_lt nl]
  have jE_lt : C.jE < dsr.bytes.size := C.jE_lt
  have cn : canonical (s2.rip + BitVec.ofNat 64 6 + C.dj) = true := by
    rw [pc2, jb_target]; exact pcOf_canonical dsr C.member e.link h.adm.valid C.jE jE_lt
  have g2 (j : Nat) (pc : (X86.step (jbI C.dj) s2).rip = pcOf dsr e.link j) : Mid dsr e m a j (X86.step (jbI C.dj) s2) := by
    have st : X86.step (jbI C.dj) s2 = {s2 with rip := (X86.step (jbI C.dj) s2).rip} := by
      unfold jbI
      cases hc : Cc.b.eval s2.flags
      · rw [jcc_not s2 l2 .b C.dj 6 hc]
      · rw [jcc_taken s2 l2 .b C.dj 6 hc cn]
    rw [st]
    refine ⟨l2, by rw [df2, df1], pc, sp2, by rw [rdi2, rdi1], by rw [r12, hroot], by rw [r132, g1 .rsi (by decide), h.rsi],
      by rw [r142, g1 .rcx (by decide), h.rcx], by rw [rbp, rdx1], ?_, ?_, by rw [mem2, mem1]; rfl⟩
    · rw [r152, g1 .r15 (by decide)]
    · rw [rbx2, g1 .rbx (by decide)]
  by_cases hb : scratchSize m a.scratch < (rootNode m a.type).scratch
  · have pc : (X86.step (jbI C.dj) s2).rip = pcOf dsr e.link C.jE := by
      rw [jbI, jcc_taken s2 l2 .b C.dj 6 (by rw [ev]; simp [hb]) cn]
      show s2.rip + _ + _ = _; rw [pc2, jb_target]
    refine ⟨_, _, (p1.append p2).append p3, ?_⟩
    rw [if_pos hb]; exact g2 _ pc
  · have pc : (X86.step (jbI C.dj) s2).rip = pcOf dsr e.link 0x35 := by
      rw [jbI, jcc_not s2 l2 .b C.dj 6 (by rw [ev]; simp [hb])]; show s2.rip + _ = _; rw [pc2, pcOf_next]
    refine ⟨_, _, (p1.append p2).append p3, ?_⟩
    rw [if_neg hb]; exact g2 _ pc

end Setup

end Ssz.X86_64.ssz_deserialize
