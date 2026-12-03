import SszProofs.X86_64.ssz_subtree_root.Final
import SszProofs.X86_64.ssz_level_leaf.Packed2
import SszProofs.Reference.FrameContractLevel

/-! The zero-tree exit of `ssz_subtree_root` (`lo ≥ count`): the zero root of `depth` from the
zero table into `out`, then `jmp` to label 90. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

theorem rootAt_copy4 (M : Mem) (A B : Nat) (hA : A + 32 ≤ 2 ^ 64) :
    rootAt (fun p => (copy4 M M A B).read p) A = bytesAt (fun p => M.read p) B 32 := by
  unfold rootAt bytesAt
  rw [List.map_congr_left (fun t ht => by
    show (⟨(copy4 M M A B).read (addr (A + t))⟩ : UInt8) = ⟨M.read (addr (B + t))⟩
    rw [copy4_inside M M A B hA t (List.mem_range.mp ht)])]
  rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem zeroFits : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := h.entry.1.2.2.2.2.2.2.1.1

theorem zeroTable : ∀ d, d ≤ 64 → bytesAt m (ctxZero m a.ctx + 32 * d) 32 = EthLib.Serialization.Ssz.zeroSubtree d :=
  h.entry.1.2.2.2.2.2.2.1.2

theorem within_zero (k : Nat) (hk : k < 65 * 32) : readable m a (nv (ctxZero m a.ctx + k)) := by
  have zf := h.zeroFits
  left; right; right; right
  show ctxZero m a.ctx ≤ (nv (ctxZero m a.ctx + k)).toNat ∧ (nv (ctxZero m a.ctx + k)).toNat < ctxZero m a.ctx + 65 * 32
  rw [toNat_ofNat_lt (by omega)]; omega

theorem ctx_zero_read {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) :
    M.readSize .q (nv a.ctx + 0x28) = nv (ctxZero m a.ctx) := by
  have cf := h.ctxFits
  rw [show (0x28 : Val) = nv 40 from rfl, nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.ctx + 40 + j = a.ctx + (40 + j) by omega]
    exact off _ (h.readable_not_stack (h.within_ctx (40 + j) (by omega))))

/-- The zero path: 13 instructions from 0x3a to label 90. -/
theorem zero_path {u : Cpu} (hu : AtB e m a u) (rip : u.rip = pcAt e.link 0x3a) (hc : cnt m a ≤ lo0 m a) :
    ∃ tr g, SPiece e m a N u g tr 13 ∧ Exit e g ∧ (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧
      result m a Status.OK g.mem.read := by
  have r := h.room; have := h.big
  have zf := h.zeroFits
  have of := h.outFits
  have d64 := h.depth_le64
  have text := h.text_off hu.off
  have sp8 : u.regs.get .rsp + 8 = fs e 8 := by rw [hu.rsp, h.sp_add]; rfl
  have sp16 : u.regs.get .rsp + 0x10 = fs e 16 := by rw [hu.rsp, h.sp_add]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u zeroH)) := by
    rw [zeroH_access u hu.live, sp8, sp16, hu.rbx]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl
    · left; exact h.fs_stack 8 j (by simp at hj; omega)
    · right; right; show readable m a _ ∨ writable m a _; left
      have hj' : j < 8 := hj
      have cf := h.ctxFits
      rw [show (0x28 : Val) = nv 40 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (40 : Nat) < 2 ^ 64 by omega),
        toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
      exact h.within_ctx _ (by omega)
    · left; exact h.fs_stack 16 j (by simp at hj; omega)
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x3a zeroH l_zeroH u rip
    (zeroH_straight u hu.live e.link text) zeroH_plain safe
    (fun x hx => by rw [zeroH_rsp u hu.live x hx, hu.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rcx1, rdx1, oth1⟩ := zeroH_facts u hu.live
  generalize hs1 : runBlock zeroH u = s1 at p1 l1 rip1 mem1 df1 rcx1 rdx1 oth1
  set Z := ctxZero m a.ctx + 32 * dp m a with hZ
  have cx : s1.regs.get .rcx = nv Z := by
    rw [rcx1, sp8, hu.sDp, hu.rbx, h.ctx_zero_read hu.off, ssz_level_leaf.shl5 _ (by omega), ← BitVec.ofNat_add, hZ,
      Nat.add_comm]
  have dx : s1.regs.get .rdx = nv a.out := by rw [rdx1, sp16, hu.sOut]
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := by rw [mem1]; exact hu.off
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have ns : (GPR.rcx ≠ GPR.r8 ∧ GPR.rcx ≠ GPR.r9 ∧ GPR.rcx ≠ GPR.r10 ∧ GPR.rcx ≠ GPR.r11) := by decide
  have nd : (GPR.rdx ≠ GPR.r8 ∧ GPR.rdx ≠ GPR.r9 ∧ GPR.rdx ≠ GPR.r10 ∧ GPR.rdx ≠ GPR.r11) := by decide
  have zt := h.zeroTable (dp m a) d64
  have pc1 : s1.rip = pcAt e.link 0x4c := by rw [rip1, rip, pcOf_next]
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), hu.rsp]
  have safe2 : SafeAcc e (Allowed m a) (accessList (observe s1 (copy32 .rcx .rdx 3))) := by
    rw [copy_access s1 l1 .rcx .rdx 3 a.out Z cx dx ns nd]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    have rdz (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : Allowed m a false (nv Z + nv d + BitVec.ofNat 64 j) := by
      show readable m a _ ∨ writable m a _; left
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega), hZ,
        show ctxZero m a.ctx + 32 * dp m a + d + j = ctxZero m a.ctx + (32 * dp m a + d + j) by omega]
      exact h.within_zero _ (by omega)
    have wro (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : Allowed m a true (nv a.out + nv d + BitVec.ofNat 64 j) := by
      show writable m a _
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
        Nat.add_assoc]
      exact h.within_out _ (by omega)
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> right
    · exact rdz 0 (by omega) hj
    · exact rdz 8 (by omega) hj
    · exact rdz 16 (by omega) hj
    · exact rdz 24 (by omega) hj
    · exact wro 0 (by omega) hj
    · exact wro 8 (by omega) hj
    · exact wro 16 (by omega) hj
    · exact wro 24 (by omega) hj
  have ta : ∀ k, k < 4 → TextApart e.link (nv (a.out + 8 * k)) := fun k hk =>
    h.textApart_writable _ (by omega) (fun p lo hi => Or.inl ⟨by omega, by omega⟩)
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x4c (copy32 .rcx .rdx 3)
    l_zeroC s1 pc1 (copy_straight s1 l1 .rcx .rdx 3 a.out dx ns nd e.link t1 ta) (copy_plain _ _ _) safe2
    (fun x hx => by rw [copy_rsp s1 l1 _ _ _ x hx, sp1]; exact h.dsp)
  obtain ⟨l2, rip2, mem2, fl2, oth2⟩ := copy_facts s1 l1 .rcx .rdx 3 a.out Z cx dx ns nd
  generalize hs2 : runBlock (copy32 .rcx .rdx 3) s1 = s2 at p2 l2 rip2 mem2 fl2 oth2
  have off2 : ∀ p, ¬Within a.out 32 p → ¬stack e p → s2.mem.read p = m p := by
    intro p hp ns'
    rw [mem2, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega)]
    exact off1 p ns'
  have t2 : TextLoaded e.link s2.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [off2 p (fun w => h.adm.dataApart p (Or.inl w) c) (fun st' => (h.adm.stackApart p st').1 c), h.adm.memory])
  have sp2 : s2.regs.get .rsp = SP e := by rw [oth2 .rsp (by decide) (by decide) (by decide) (by decide), sp1]
  have p3 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x6a 5 0x233 0x1c4 l_jmpZ (t_jmpZ e.link) (by decide)
    h.adm.valid s2 (by rw [rip2, pc1, pcOf_next]) l2 t2 (by rw [sp2]; exact h.dsp)
  refine ⟨_, _, (p1.append p2).append p3, ⟨l2, t2, by show s2.flags.df = false; rw [fl2, df1, hu.df], rfl, sp2, ?_⟩,
    fun p ns nw => off2 p (fun w => nw (Or.inl w)) ns, rfl, ?_, ?_⟩
  · intro p lo hi
    show s2.mem.read p = _
    rw [mem2, copy4_outside _ _ _ _ of p ?_, mem1]
    · exact hu.saved p lo hi
    · by_contra c
      exact h.writable_not_stack (p := p) (Or.inl ⟨by omega, by omega⟩) (h.stack_frame p (by omega) hi)
  · show rootAt (fun p => s2.mem.read p) a.out = _
    have e1 : rootAt (fun p => s2.mem.read p) a.out = bytesAt (fun p => s1.mem.read p) Z 32 := by
      rw [mem2]; exact rootAt_copy4 _ _ _ of
    have e2 : bytesAt (fun p => s1.mem.read p) Z 32 = bytesAt m Z 32 := by
      unfold bytesAt
      rw [List.map_congr_left (fun t ht => by
        show (⟨s1.mem.read (addr (Z + t))⟩ : UInt8) = ⟨m (addr (Z + t))⟩
        rw [off1 _ (h.readable_not_stack (by
          rw [hZ, show ctxZero m a.ctx + 32 * dp m a + t = ctxZero m a.ctx + (32 * dp m a + t) by omega]
          exact h.within_zero _ (by have := List.mem_range.mp ht; omega)))])]
      rfl
    rw [e1, e2, zt]
    unfold subtreeRoot
    rw [Ssz.Proofs.Reference.SubtreeWalk.t_zero _ _ _ _ hc]
  · refine ⟨?_, ?_⟩
    swap
    · obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
      have wf := h.workFits
      have wo : Apart a.work (workSize m a.work) a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.1
      unfold Apart at wo
      apply Ssz.Proofs.Reference.Frame.u64At_same
      intro i hi
      exact off2 _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
        (h.writable_not_stack (h.within_work i (by omega)))
    have hl : levelAt (fun p => s2.mem.read p) a.level = L m a := by
      apply Ssz.Proofs.Reference.Frame.levelAt_same
      intro i hi
      have lf := h.levelFits
      have ol : a.out + 32 ≤ a.level ∨ a.level + 96 ≤ a.out := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact off2 _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
        (h.readable_not_stack (h.within_level i (by omega)))
    show WalkOf m _ (levelAt (fun p => s2.mem.read p) a.level)
    rw [hl]; exact h.entry.2.1.2

end Setup

end Ssz.X86_64.ssz_subtree_root
