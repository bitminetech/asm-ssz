import SszProofs.X86_64.ssz_verify_merkle_proof.Pre
import SszProofs.X86_64.ssz_hash_pair.Post

/-! The loop head of `ssz_verify_merkle_proof` (offset 132) and its invariant
`Head`: level `k`, the running node `cur` at RSP + 0x58, the next branch node in
RBX, the SHA-256 input header at RSP, and the walk `verifyClimb` from level `k`
over the remaining branch nodes equal to the whole walk. The init block reaches
`Head 0` with the leaf. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem rootAt_congr (M M' : Bytes) (x y : Nat) (h : ∀ i < 32, M (BitVec.ofNat 64 (x + i)) = M' (BitVec.ofNat 64 (y + i))) :
    rootAt M x = rootAt M' y := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  have := h i (List.mem_range.mp hi)
  simp only [byteAt, addr]
  rw [this]

structure Head (e : Env) (m : Bytes) (a : Args) (k : Nat) (cur : ByteArray) (s : Cpu) : Prop where
  live : s.ms = none
  rip : s.rip = pcAt e.link 132
  rsp : s.regs.get .rsp = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)
  r15 : s.regs.get .r15 = BitVec.ofNat 64 k
  rbp : s.regs.get .rbp = BitVec.ofNat 64 (dOf m a)
  r12 : s.regs.get .r12 = BitVec.ofNat 64 (gOf m a)
  r13 : s.regs.get .r13 = BitVec.ofNat 64 a.root
  r14 : s.regs.get .r14 = BitVec.ofNat 64 a.valid
  rbx : s.regs.get .rbx = BitVec.ofNat 64 (bOf m a + 32 * k)
  keep : Setup.Keep e s.mem
  size : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)) = 0x58
  offset : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) + 8) = 0x18
  count : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) + 0x10) = 0x40
  node : rootAt s.mem.read ((e.cpu.regs.get .rsp).toNat - 96) = cur
  le : k ≤ dOf m a
  walk : verifyClimb (gOf m a) k cur ((nodesOf m a).drop k) = verifyClimb (gOf m a) 0 (leafOf m a) (nodesOf m a)
  depth : dOf m a = Nat.log2 (gOf m a)
  g0 : gOf m a ≠ 0

/-- The accesses of the init block. -/
def initAcc (sp : Val) (branch leaf : Nat) : List DataAccess :=
  [⟨false, BitVec.ofNat 64 branch + 8, 8⟩] ++ copyAcc (sp + 0x58) (BitVec.ofNat 64 leaf) ++
    [⟨true, sp, 8⟩, ⟨true, sp + 8, 8⟩, ⟨true, sp + 0x10, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sp_add (k : Nat) (hk : k ≤ 184) : SP (e := e) + BitVec.ofNat 64 k =
    BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + k) := by
  rw [BitVec.ofNat_add]

theorem textApart_sp (k : Nat) (lo : 0 ≤ k) (hi : k ≤ 184) : TextApart e.link (SP (e := e) + BitVec.ofNat 64 k) := by
  rw [h.sp_add k hi]; have := h.room; exact h.textApart_stack _ (by omega) (by omega)

/-- Loads of the header words through the three header stores. -/
theorem header_words (M : Mem) :
    (headerMem M (SP (e := e))).readSize .q (SP (e := e)) = 0x58 ∧
    (headerMem M (SP (e := e))).readSize .q (SP (e := e) + 8) = 0x18 ∧
    (headerMem M (SP (e := e))).readSize .q (SP (e := e) + 0x10) = 0x40 := by
  have room := h.room
  unfold headerMem
  rw [show SP (e := e) + 8 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 8) from ofNat_add_lit _ _,
    show SP (e := e) + 0x10 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 16) from ofNat_add_lit _ _]
  refine ⟨?_, ?_, ?_⟩
  · rw [ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega),
      ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega), load_store]
  · rw [ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega), load_store]
  · rw [load_store]

theorem keep_header {M : Mem} (hk : Keep e M) : Keep e (headerMem M (SP (e := e))) := by
  have room := h.room
  unfold headerMem
  rw [show SP (e := e) + 8 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 8) from ofNat_add_lit _ _,
    show SP (e := e) + 0x10 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 16) from ofNat_add_lit _ _]
  exact h.keep_store (h.keep_store (h.keep_store hk _ (by omega) (by omega) _) _ (by omega) (by omega) _)
    _ (by omega) (by omega) _

theorem header_outside (M : Mem) (p : Val) (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 184 ∨
    (e.cpu.regs.get .rsp).toNat - 160 ≤ p.toNat) : (headerMem M (SP (e := e))).read p = M.read p := by
  have room := h.room
  unfold headerMem
  rw [show SP (e := e) + 8 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 8) from ofNat_add_lit _ _,
    show SP (e := e) + 0x10 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + 16) from ofNat_add_lit _ _,
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega)]

theorem readable_leaf (j : Nat) (hj : j < 32) : readable m a (BitVec.ofNat 64 (a.leaf + j)) :=
  Or.inl (within_of h.leafFits (by omega) (by omega))

theorem readable_root (j : Nat) (hj : j < 32) : readable m a (BitVec.ofNat 64 (a.root + j)) :=
  Or.inr (Or.inr (Or.inl (within_of h.rootFits (by omega) (by omega))))

theorem readable_node (k j : Nat) (hk : k < dOf m a) (hj : j < 32) :
    readable m a (BitVec.ofNat 64 (bOf m a + 32 * k + j)) := by
  have := h.nodesFit
  refine Or.inr (Or.inr (Or.inr (Or.inr (within_of ?_ ?_ ?_))))
  · unfold bOf dOf at *; omega
  · unfold bOf; omega
  · unfold bOf dOf at *
    have : 32 * k + 32 ≤ 32 * branchCount m a.branch := by omega
    omega

/-! ## The init block -/

/-- The checks passed: the state before the init block. -/
theorem t6_facts (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) (dl : dOf m a = Nat.log2 (gOf m a)) :
    (T6 (e := e)).ms = none ∧ (T6 (e := e)).rip = pcAt e.link 55 ∧ (T6 (e := e)).regs.get .rsp = SP (e := e) ∧
    (T6 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) ∧
    (T6 (e := e)).regs.get .rbp = BitVec.ofNat 64 (dOf m a) ∧
    (T6 (e := e)).regs.get .rsi = BitVec.ofNat 64 a.branch ∧ (T6 (e := e)).regs.get .rdi = BitVec.ofNat 64 a.leaf ∧
    (T6 (e := e)).regs.get .rcx = BitVec.ofNat 64 a.root ∧ (T6 (e := e)).regs.get .r8 = BitVec.ofNat 64 a.valid ∧
    (T6 (e := e)).mem = F (e := e) := by
  obtain ⟨l5, -, r5, q5, b5, g5, m5, -⟩ := h.t5_facts g0 d0
  have e6 := h.t6_eq g0 d0
  have ne (g : GPR) (h1 : g ≠ .rsp) (h2 : g ≠ .r12) (h3 : g ≠ .rax) (h4 : g ≠ .rbp) :
      (T6 (e := e)).regs.get g = e.cpu.regs.get g := by rw [e6]; exact g5 g h1 h2 h3 h4
  refine ⟨by rw [e6]; exact l5, ?_, by rw [e6]; exact r5, by rw [e6]; exact q5, by rw [e6]; exact b5,
    (ne .rsi (by decide) (by decide) (by decide) (by decide)).trans h.rsi,
    (ne .rdi (by decide) (by decide) (by decide) (by decide)).trans h.rdi,
    (ne .rcx (by decide) (by decide) (by decide) (by decide)).trans h.rcx,
    (ne .r8 (by decide) (by decide) (by decide) (by decide)).trans h.r8, by rw [e6]; exact m5⟩
  rw [e6]; simp only [dl, ne_eq, not_true_eq_false, if_false]

omit h in
theorem not_scratch_rax : GPR.rax ∉ scratch := by simp [scratch]
omit h in
theorem not_scratch_rdi : GPR.rdi ∉ scratch := by simp [scratch]

/-- The init block from any state where the checks passed. -/
theorem init_gen (g0 : gOf m a ≠ 0) (dl : dOf m a = Nat.log2 (gOf m a)) (s : Cpu)
    (l6 : s.ms = none) (p6 : s.rip = pcAt e.link 55) (r6 : s.regs.get .rsp = SP (e := e))
    (q6 : s.regs.get .r12 = BitVec.ofNat 64 (gOf m a)) (b6 : s.regs.get .rbp = BitVec.ofNat 64 (dOf m a))
    (si6 : s.regs.get .rsi = BitVec.ofNat 64 a.branch) (di6 : s.regs.get .rdi = BitVec.ofNat 64 a.leaf)
    (c6 : s.regs.get .rcx = BitVec.ofNat 64 a.root) (r86 : s.regs.get .r8 = BitVec.ofNat 64 a.valid)
    (m6 : s.mem = F (e := e)) :
    (∃ tr, Piece e s (runBlock init s) tr (initAcc (SP (e := e)) a.branch a.leaf) 17 0) ∧
    Head e m a 0 (leafOf m a) (runBlock init s) := by
  have room := h.room
  obtain ⟨l1, p1, bx1, r131, r141, ax1, g1, m1⟩ := initA_facts _ l6
  generalize hU1 : runBlock initA s = U1 at l1 p1 bx1 r131 r141 ax1 g1 m1
  have ax1' : U1.regs.get .rax = SP (e := e) + 0x58 := by rw [ax1, r6]
  have di1 : U1.regs.get .rdi = BitVec.ofNat 64 a.leaf := by rw [g1 .rdi (by simp), di6]
  have rs1 : U1.regs.get .rsp = SP (e := e) := by rw [g1 .rsp (by simp), r6]
  obtain ⟨l2, p2, g2, m2⟩ := copy_facts U1 l1 .rax .rdi not_scratch_rax not_scratch_rdi
  have pl2 := copy_access U1 l1 .rax .rdi not_scratch_rax not_scratch_rdi
  have rsp2 := copy_rsp U1 l1 .rax .rdi not_scratch_rax not_scratch_rdi
  generalize hU2 : runBlock (copy .rax .rdi) U1 = U2 at l2 p2 g2 m2
  have rs2 : U2.regs.get .rsp = SP (e := e) := by rw [g2 .rsp (by simp [scratch]), rs1]
  obtain ⟨l3, p3, f3, g3, m3⟩ := initB_facts U2 l2
  have e7 : runBlock init s = runBlock initB U2 := by
    rw [init_split, runBlock_append, runBlock_append, hU1, hU2]
  have obs : observe s init = observe s initA ++ observe U1 (copy .rax .rdi) ++ observe U2 initB := by
    rw [init_split, observe_append, observe_append, runBlock_append, hU1, hU2]
  have A58 : SP (e := e) + 0x58 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    show ((e.cpu.regs.get .rsp).toNat - 184 + 88) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have mU2 : U2.mem = copy4 (F (e := e)) (F (e := e)) ((e.cpu.regs.get .rsp).toNat - 96) a.leaf := by
    rw [m2, ax1', di1, m1, m6, A58, copyMem_nat]
  have k2 : Keep e U2.mem := by rw [mU2]; exact h.keep_copy4 _ keep_F _ _ (by omega) (by omega)
  have m7 : (runBlock init s).mem = headerMem U2.mem (SP (e := e)) := by rw [e7, m3, rs2]
  constructor
  · have t6 : TextLoaded e.link s.mem := by rw [m6]; exact h.keep_text keep_F
    have st : Straight e.link init s := by
      rw [init_split]
      apply straight_append
      · apply straight_append _ _ _ _ (initA_straight _ l6 _ t6)
        rw [hU1]
        apply copy_straight U1 l1 .rax .rdi not_scratch_rax not_scratch_rdi _ (by rw [m1]; exact t6)
        intro k hk; rw [ax1', A58, ← BitVec.ofNat_add]; exact h.textApart_stack _ (by omega) (by omega)
      · rw [runBlock_append, hU1, hU2]
        apply initB_straight U2 l2 _ (h.keep_text k2)
        intro k hk; rw [rs2]; exact h.textApart_sp k (by omega) (by omega)
    refine block_piece e 55 init init_listed _ p6 st ?_ _ ?_ ?_
    · rw [init_split]; intro i hi
      simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · simp only [initA, ld, leaR, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact copy_plain _ _ i hi
      · simp only [initB, sti, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rw [obs, accessList_append, accessList_append, initA_access _ l6, pl2, ax1', di1, si6,
        initB_access U2 l2, rs2]
      rfl
    · have dsp := h.depth_sp
      intro x hx
      rw [obs] at hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · rw [initA_rsp _ l6 x hx, r6]; exact dsp
      · rw [rsp2 x hx, rs1]; exact dsp
      · rw [initB_rsp U2 l2 x hx, rs2]; exact dsp
  · obtain ⟨w1, w2, w3⟩ := h.header_words U2.mem
    refine ⟨by rw [e7]; exact l3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _,
      by simp, dl, g0⟩
    · rw [e7, p3, p2, p1, p6, rip_add, rip_add, pc_next]
    · rw [e7, g3 .rsp (by decide), rs2]
    · rw [e7, f3]; rfl
    · rw [e7, g3 .rbp (by decide), g2 .rbp (by simp [scratch]), g1 .rbp (by simp), b6]
    · rw [e7, g3 .r12 (by decide), g2 .r12 (by simp [scratch]), g1 .r12 (by simp), q6]
    · rw [e7, g3 .r13 (by decide), g2 .r13 (by simp [scratch]), r131, c6]
    · rw [e7, g3 .r14 (by decide), g2 .r14 (by simp [scratch]), r141, r86]
    · rw [e7, g3 .rbx (by decide), g2 .rbx (by simp [scratch]), bx1, si6, m6, ofNat_add_lit,
        h.header_load keep_F 8 (by omega), ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by unfold bOf branchOffset; omega)
    · rw [m7]; exact h.keep_header k2
    · rw [m7]; exact w1
    · rw [m7]; exact w2
    · rw [m7]; exact w3
    · rw [m7]
      apply rootAt_congr
      intro i hi
      have hv : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96 + i)).toNat = (e.cpu.regs.get .rsp).toNat - 96 + i :=
        toNat_ofNat_lt (by omega)
      show (headerMem U2.mem (SP (e := e))).read _ = m _
      rw [h.header_outside _ _ (by rw [hv]; omega), mU2, copy4_inside _ _ _ _ (by omega) _ hi]
      exact h.keep_data keep_F _ (h.readable_not_stack (h.readable_leaf i hi))

abbrev T7 : Cpu := runBlock init (T6 (e := e))

theorem init_piece (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) (dl : dOf m a = Nat.log2 (gOf m a)) :
    (∃ tr, Piece e (T6 (e := e)) (T7 (e := e)) tr (initAcc (SP (e := e)) a.branch a.leaf) 17 0) ∧
    Head e m a 0 (leafOf m a) (T7 (e := e)) := by
  obtain ⟨l6, p6, r6, q6, b6, si6, di6, c6, r86, m6⟩ := h.t6_facts g0 d0 dl
  exact h.init_gen g0 dl _ l6 p6 r6 q6 b6 si6 di6 c6 r86 m6

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
