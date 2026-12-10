import SszProofs.X86_64.ssz_hash_tree_root.Entry
import SszProofs.X86_64.ssz_child_level.Head

/-! ENTER, the pre block (ROOT_NODE, the size word, the compare) and `jb` of
`ssz_hash_tree_root`: from the entry to offset 0x35 (the size check passes) or to 0xe1
(`BUFFER_TOO_SMALL`), 17 instructions. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The state after the head, at offset `j`. -/
structure Mid (e : Env) (m : Bytes) (a : Args) (j : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link j
  rsp : u.regs.get .rsp = SP e
  rdi : u.regs.get .rdi = nv a.type
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r14 : u.regs.get .r14 = nv a.value
  r15 : u.regs.get .r15 = nv a.root
  rbp : u.regs.get .rbp = nv a.scratch
  rbx : u.regs.get .rbx = e.cpu.regs.get .rbx
  r13 : u.regs.get .r13 = e.cpu.regs.get .r13
  mem : u.mem = M1 e

/-- The size check passes. -/
abbrev Big (m : Bytes) (a : Args) : Prop := ¬scratchSize m a.scratch < (rootNode m a.type).scratch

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

/-- A word of the descriptor (bytes `[type + k, type + k + 8)`). -/
theorem desc_u64 {M : Mem} (hk : Keep0 e M) (k : Nat) (hk8 : a.type + k + 8 ≤ a.type + (descriptorAt m a.type).size) :
    M.readSize .q (nv (a.type + k)) = nv (u64At m (a.type + k)) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  apply h.u64_off hk
  intro j hj
  exact h.readable_not_stack (Or.inl (by
    show Within a.type (descriptorAt m a.type).size _
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))

theorem desc_readable (k : Nat) (hk : a.type + k < a.type + (descriptorAt m a.type).size) :
    readable m a (nv (a.type + k)) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  left; show Within a.type (descriptorAt m a.type).size _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem rootNode_eq : rootNode m a.type = nodeAt m (rootAddr m a) := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  unfold rootNode Descriptor.node?
  rw [if_pos hr]; rfl

theorem enter_piece : ∃ tr, HPiece e m a e.cpu (runBlock (enterCode 0x28 4) e.cpu) tr 7 := by
  have r := h.room
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x28 4
  have safe : SafeAcc e (Allowed e m a) (accessList (observe e.cpu (enterCode 0x28 4))) := by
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
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x28 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 5792 := by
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
  exact block_piece htr member 0 (enterCode 0x28 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x28 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

/-- The head: ENTER, the pre block and `jb`, 17 instructions, to 0x35 when the size check
passes, else to 0xe1. -/
theorem head : ∃ tr u, HPiece e m a e.cpu u tr 17 ∧
    Mid e m a (if scratchSize m a.scratch < (rootNode m a.type).scratch then 0xe1 else 0x35) u := by
  have r := h.room
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x28 4
  generalize hs1 : runBlock (enterCode 0x28 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, ssz_child_level.enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 88 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next htr e.link 0 14
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  obtain ⟨l2, rip2, mem2, r14, r15, rbp, r12, rax, rsp2, rdi2, rbx2, r132, cf2, df2⟩ := pre_facts s1 l1
  -- the words the pre block reads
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
    obtain ⟨s8, s8', _⟩ := h.entry.2.1
    exact h.readable_not_stack (Or.inr (Or.inr (within_nv (by unfold Fits at *; omega) hj)))
  have scr : s1.mem.readSize .q (rootR s1 + 0x40) = nv (rootNode m a.type).scratch := by
    rw [hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, h.rootNode_eq]
    show _ = nv (u64At m (rootAddr m a + 64))
    have e1 : rootAddr m a + 64 = a.type + (rootAddr m a + 64 - a.type) := by omega
    rw [e1]
    exact h.desc_u64 k1 _ (by omega)
  obtain ⟨tr2, p2⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0x0e preB l_pre s1 pc1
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
        obtain ⟨s8, s8', _⟩ := h.entry.2.1
        right; right
        exact within_nv (by unfold Fits at *; omega) hj
      · rw [hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, addj _ _ hj,
          show rootAddr m a + 64 + j = a.type + (rootAddr m a + 64 + j - a.type) by omega]
        exact h.desc_readable _ (by omega))
    (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact dsp)
  generalize hs2 : runBlock preB s1 = s2 at p2 l2 rip2 mem2 r14 r15 rbp r12 rax rsp2 rdi2 rbx2 r132 cf2 df2
  have pc2 : s2.rip = pcAt e.link 0x2f := by rw [rip2, pc1, pcOf_next]
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact t1
  have sp2 : s2.regs.get .rsp = SP e := by rw [rsp2, sp1]
  have p3 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0x2f jbI l_jb s2 pc2 l2 t2
    rfl rfl (by simp [jbI, accessOf_jcc, safeAcc_nil]) (by rw [sp2]; exact dsp)
  have sl : scratchSize m a.scratch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have nl : (rootNode m a.type).scratch < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.b.eval s2.flags = decide (scratchSize m a.scratch < (rootNode m a.type).scratch) := by
    show s2.flags.cf = _
    rw [cf2, sz, scr, toNat_ofNat_lt sl, toNat_ofNat_lt nl]
  have g2 (q : GPR) (j : Nat) (pc : (X86.step jbI s2).rip = pcAt e.link j) : Mid e m a j (X86.step jbI s2) := by
    have st : X86.step jbI s2 = {s2 with rip := (X86.step jbI s2).rip} := by
      unfold jbI
      cases hc : Cc.b.eval s2.flags
      · rw [jcc_not s2 l2 .b 0xac 6 hc]
      · have cn : canonical (s2.rip + BitVec.ofNat 64 6 + 0xac) = true := by
          rw [pc2, jb_target]; exact pcOf_canonical htr member e.link h.adm.valid 0xe1 (by rw [size_eq]; decide)
        rw [jcc_taken s2 l2 .b 0xac 6 hc cn]
    rw [st]
    refine ⟨l2, by rw [df2, df1], pc, sp2, by rw [rdi2, rdi1], by rw [r12, hroot], by rw [r14, g1 .rsi (by decide), h.rsi],
      by rw [r15, g1 .rcx (by decide), h.rcx], by rw [rbp, rdx1], ?_, ?_, by rw [mem2, mem1]; rfl⟩
    · rw [rbx2, g1 .rbx (by decide)]
    · rw [r132, g1 .r13 (by decide)]
  by_cases hb : scratchSize m a.scratch < (rootNode m a.type).scratch
  · have pc : (X86.step jbI s2).rip = pcAt e.link 0xe1 := by
      have cn : canonical (s2.rip + BitVec.ofNat 64 6 + 0xac) = true := by
        rw [pc2, jb_target]; exact pcOf_canonical htr member e.link h.adm.valid 0xe1 (by rw [size_eq]; decide)
      rw [jbI, jcc_taken s2 l2 .b 0xac 6 (by rw [ev]; simp [hb]) cn]
      show s2.rip + _ + _ = _; rw [pc2, jb_target]
    refine ⟨_, _, (p1.append p2).append p3, ?_⟩
    rw [if_pos hb]; exact g2 .rax _ pc
  · have pc : (X86.step jbI s2).rip = pcAt e.link 0x35 := by
      rw [jbI, jcc_not s2 l2 .b 0xac 6 (by rw [ev]; simp [hb])]; show s2.rip + _ = _; rw [pc2, pcOf_next]
    refine ⟨_, _, (p1.append p2).append p3, ?_⟩
    rw [if_neg hb]; exact g2 .rax _ pc

end Setup

end Ssz.X86_64.ssz_hash_tree_root
