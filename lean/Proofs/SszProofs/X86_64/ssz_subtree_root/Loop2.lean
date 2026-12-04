import SszProofs.X86_64.ssz_subtree_root.LoopArith

/-! Label 20 of `ssz_subtree_root`: the test `rbp < m` (0xc7, 0xcc), the leaf block (0xd2),
the `ssz_level_leaf` call (0xf1) and `j := 0` (0xf6), up to label 21 (0xff). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- `LSt` moves to a state with the same memory, RBP and loop registers. -/
theorem lst_transfer {u v : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (live : v.ms = none) (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      v.regs.get g = u.regs.get g)
    (mem : v.mem = u.mem) : LSt e m a v k F hv :=
  ⟨h.core_transfer s.core live df (fun g hg => regs g (by rcases hg with q | q | q | q | q | q <;> simp [q])) mem,
    by rw [regs _ (by simp)]; exact s.rbp, by rw [mem]; exact s.fr, by rw [mem]; exact s.hv, by rw [mem]; exact s.wz⟩

/-- A store into frame slot `0x20`, `0x28` or `0x38` keeps `LSt`. -/
theorem lst_fs {u w : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv) (q : Nat)
    (hq : q = 0x20 ∨ q = 0x28 ∨ q = 0x38) (v : Val) (live : w.ms = none) (df : w.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      w.regs.get g = u.regs.get g)
    (mem : w.mem = u.mem.writeSize .q (fs e q) v) : LSt e m a w k F hv := by
  have off : ∀ p, ¬stack e p → w.mem.read p = u.mem.read p := fun p ns => by
    rw [mem]; exact h.store_fs_off _ q (by omega) v p ns
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  refine ⟨h.core_fs s.core q hq v _ live df (fun g hg => regs g (by rcases hg with q | q | q | q | q | q <;> simp [q])) mem,
    by rw [regs _ (by simp)]; exact s.rbp, h.fr_keep s.fr (fun p _ ns _ => off p ns), ?_,
    h.wz_keep s.wz (fun p _ ns _ => off p ns)⟩
  rw [← s.hv]
  exact h.rootAt_keep _ (by omega) (fun t ht => off _ (h.node_bytes _ (by
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)).1)

/-- Label 20: `cmp 0x18(%rsp), %rbp; jae` (2 instructions). -/
theorem test20 {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (pc : u.rip = pcAt e.link 0xc7) (hk : k ≤ mm m a) :
    ∃ tr v, SPiece e m a N u v tr 2 ∧ LSt e m a v k F hv ∧
      v.rip = (if k < mm m a then pcAt e.link 0xd2 else pcAt e.link 0x15e) := by
  have c := s.core
  have mlt : mm m a < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    have : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
    omega
  have p1 := h.one_frame 0xc7 _ l_cmp20 u c pc rfl rfl (by
    rw [binM, accessOf_cmpRM]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x18, by omega, rfl⟩)
  rw [binM, cmpRM_step' u c.live] at p1
  generalize hs1 : ({u with rip := u.rip + BitVec.ofNat 64 5, flags := Flags.sub .q (u.regs.get .rbp) (u.mem.readSize .q (u.regs.get .rsp + 0x18)) u.flags} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact c.live
  have s1s : LSt e m a s1 k F hv := h.lst_transfer s (by rw [← hs1]; exact c.live)
    (by rw [← hs1]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c.df) (fun g _ => by rw [← hs1])
    (by rw [← hs1])
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0xcc 6 0x15e .ae 0x8c l_jae20 (t_jae20 e.link)
    (by decide) h.adm.valid s1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) l1 (h.text_core s1s.core)
    (by rw [s1s.core.rsp]; exact h.dsp)
  have ev : Cc.ae.eval s1.flags = decide (mm m a ≤ k) := by
    rw [← hs1]; show Cc.ae.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.ae_sub, s.rbp, c.rsp, h.sp_add, show (0x18 : Val).toNat = 0x18 from rfl, c.sM,
      toNat_ofNat_lt mlt, toNat_ofNat_lt (by omega)]
  rw [ev] at p2
  generalize hd : decide (mm m a ≤ k) = d at p2
  refine ⟨_, _, p1.append p2, h.lst_transfer s1s l1 s1s.core.df (fun _ _ => rfl) rfl, ?_⟩
  cases d
  · have q : k < mm m a := by have := of_decide_eq_false hd; omega
    rw [if_pos q]
    show (if (false = true) then pcAt e.link 0x15e else pcAt e.link (0xcc + 6)) = pcAt e.link 0xd2
    rw [if_neg Bool.false_ne_true]
  · have q : ¬k < mm m a := by have := of_decide_eq_true hd; omega
    rw [if_neg q]
    show (if (true = true) then pcAt e.link 0x15e else pcAt e.link (0xcc + 6)) = pcAt e.link 0x15e
    rw [if_pos rfl]

/-- The bytes `SP + k … + 8` (k ≤ 0x38) as an 8-byte frame access. -/
theorem fs_acc (u : Cpu) (c : Core e m a u) (w : Bool) (d : Val) (hd : d.toNat ≤ 0x38) :
    ∀ j < 8, stack e (u.regs.get .rsp + d + BitVec.ofNat 64 j) := by
  intro j hj
  rw [c.rsp, h.sp_add]; exact h.fs_stack _ j (by omega)

/-- From 0xd2 to label 21: the leaf block, the leaf call, `j := 0` (at most `10 + T` steps). -/
theorem leaf_part (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL)
    {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (pc : u.rip = pcAt e.link 0xd2) (hk : k < mm m a) :
    ∃ tr v n, SPiece e m a N u v tr n ∧ n ≤ 10 + T ∧ LSt e m a v k F (leafF m a (lo0 m a + k)) ∧
      v.rip = pcAt e.link 0xff ∧ v.mem.readSize .q (fs e 0x38) = nv 0 := by
  have c := s.core
  have r := h.room; have := h.big
  have text := h.text_core c
  have s0 : u.regs.get .rsp + 0 = fs e 0 := by rw [c.rsp, h.sp_add]; rfl
  have s20 : u.regs.get .rsp + 0x20 = fs e 0x20 := by rw [c.rsp, h.sp_add]; rfl
  have s30 : u.regs.get .rsp + 0x30 = fs e 0x30 := by rw [c.rsp, h.sp_add]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u leafB)) := by
    rw [leaf_access u c.live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl
    · left; exact h.fs_acc u c false 0 (by decide) j (by simpa using hj)
    · left; exact h.fs_acc u c true 0x20 (by decide) j (by simpa using hj)
    · left; exact h.fs_acc u c false 0x30 (by decide) j (by simpa using hj)
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0xd2 leafB l_leaf u pc
    (leaf_straight u c.live e.link text (by rw [s20]; exact h.textApart_stack _ (by omega) (by omega))) leaf_plain safe
    (fun x hx => by rw [leaf_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rdi1, rsi1, rdx1, rcx1, r81, oth1⟩ := leaf_facts u c.live
  generalize hs1 : runBlock leafB u = s1 at p1 l1 rip1 mem1 df1 rdi1 rsi1 rdx1 rcx1 r81 oth1
  have val : u.mem.readSize .q (u.regs.get .rsp + 0) + u.regs.get .rbp = nv (lo0 m a + k) := by
    rw [s0, c.sLo, s.rbp, ← BitVec.ofNat_add]
  rw [val, s20] at mem1
  rw [val, s20, s30] at rcx1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have s1s : LSt e m a s1 k F hv := h.lst_fs s 0x20 (by simp) _ l1 (by rw [df1]; exact c.df) regs1 mem1
  have hb : lo0 m a + k < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    have : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
    omega
  obtain ⟨tr2, f, k2, hk2, p2, cf, ripf, gf, hf, frf, slotf, wkf⟩ := h.leaf_call T bL sbL hL s1 s1s.core
    (by rw [rip1, pc, pcOf_next]) k hk (by rw [rdi1, c.rbx]) (by rw [rsi1, c.r12]) (by rw [rdx1, s20])
    (by rw [rcx1, h.slot_other _ 0x30 0x20 (by omega) (by omega) (by omega)]; exact c.sLw)
    (by rw [r81, c.r15]) (by rw [mem1, load_store])
  have fs' : LSt e m a f k F (leafF m a (lo0 m a + k)) :=
    ⟨cf, by rw [gf .rbp (by simp [calleeSaved]), regs1 .rbp (by simp)]; exact s.rbp, frf F s1s.fr, hf,
      fun i hi => by rw [wkf i hi]; exact s1s.wz i hi⟩
  have p3 := h.one_frame 0xf6 _ l_j0 f cf ripf rfl rfl (by
    rw [stI, accessOf_stImm]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x38, by omega, rfl⟩)
  rw [stI, stImm_step f cf.live] at p3
  have s38 : f.regs.get .rsp + 0x38 = fs e 0x38 := by rw [cf.rsp, h.sp_add]; rfl
  refine ⟨_, _, _, (p1.append p2).append p3, by simp only [leafB, List.length_cons, List.length_nil]; omega,
    h.lst_fs fs' 0x38 (by simp) _ cf.live cf.df (fun _ _ => rfl) (by rw [s38]), ?_, ?_⟩
  · show f.rip + _ = _; rw [ripf, pcOf_next]
  · show (f.mem.writeSize .q (f.regs.get .rsp + 0x38) 0).readSize .q (fs e 0x38) = _
    rw [s38, load_store]; rfl

end Setup

end Ssz.X86_64.ssz_subtree_root
