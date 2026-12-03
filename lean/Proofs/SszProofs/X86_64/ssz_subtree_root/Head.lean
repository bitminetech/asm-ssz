import SszProofs.X86_64.ssz_subtree_root.Frame

/-! ENTER, the pre block and `jb` of `ssz_subtree_root`: from the entry to offset 0x6f
(`lo < count`) or 0x3a (the zero tree). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The state after the pre block: the frame slots lo, depth, `out`; memory off the stack is the
entry memory. -/
structure AtB (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  rax : u.regs.get .rax = nv (cnt m a)
  rcx : u.regs.get .rcx = nv (lo0 m a)
  off : ∀ p, ¬stack e p → u.mem.read p = m p
  saved : Saved e u.mem
  sLo : u.mem.readSize .q (fs e 0) = nv (lo0 m a)
  sDp : u.mem.readSize .q (fs e 8) = nv (dp m a)
  sOut : u.mem.readSize .q (fs e 16) = nv a.out

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem text_off {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [off p (fun st => (h.adm.stackApart p st).1 c), h.adm.memory])

theorem enter_piece : ∃ tr, SPiece e m a N e.cpu (runBlock (enterCode 0x48 4) e.cpu) tr 7 := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x48 4
  have safe : SafeAcc e (Allowed m a) (accessList (observe e.cpu (enterCode 0x48 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x48 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N := by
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
  exact block_piece st member 0 (enterCode 0x48 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x48 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

theorem range_u64 {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) (d : Nat) (hd : d + 8 ≤ 16) :
    M.readSize .q (nv a.range + nv d) = nv (u64At m (a.range + d)) := by
  have rf := h.rangeFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.range + d + j = a.range + (d + j) by omega]
    exact off _ (h.readable_not_stack (h.within_range (d + j) (by omega))))

theorem level_u64 {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) (d : Nat) (hd : d + 8 ≤ 96) :
    M.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega]
    exact off _ (h.readable_not_stack (h.within_level (d + j) (by omega))))

theorem off_fs {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) (k : Nat) (hk : k ≤ 112) (v : Val) :
    ∀ p, ¬stack e p → (M.writeSize .q (fs e k) v).read p = m p :=
  fun p ns => (h.store_fs_off M k hk v p ns).trans (off p ns)

/-- ENTER, the pre block and `jb`. -/
theorem head : ∃ tr u, SPiece e m a N e.cpu u tr 19 ∧ AtB e m a u ∧
    ((lo0 m a < cnt m a ∧ u.rip = pcAt e.link 0x6f) ∨ (cnt m a ≤ lo0 m a ∧ u.rip = pcAt e.link 0x3a)) := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x48 4
  generalize hs1 : runBlock (enterCode 0x48 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, ssz_child_level.enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 120 (by omega)]; bv_omega
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := fun p ns => by
    rw [mem1]; exact (h.keep0_M1 p ns).trans (h.adm.memory p)
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next st e.link 0 14
  have g (q : GPR) (hq : q ≠ .rsp) : s1.regs.get q = e.cpu.regs.get q := by
    rw [g1 q hq]
  have spk0 : s1.regs.get .rsp + 0 = fs e 0 := by rw [sp1, h.sp_add]; rfl
  have spk8 : s1.regs.get .rsp + 8 = fs e 8 := by rw [sp1, h.sp_add]; rfl
  have spk16 : s1.regs.get .rsp + 0x10 = fs e 16 := by rw [sp1, h.sp_add]; rfl
  have rdx1 : s1.regs.get .rdx = nv a.range := by rw [g .rdx (by decide), h.rdx]
  have rsi1 : s1.regs.get .rsi = nv a.level := by rw [g .rsi (by decide), h.rsi]
  -- the pre block
  have safe : SafeAcc e (Allowed m a) (accessList (observe s1 preB)) := by
    rw [pre_access s1 l1, rdx1, rsi1, spk0, spk8, spk16]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    have rr (d : Nat) (hd : d + 8 ≤ 16) (hj : j < 8) : Allowed m a false (nv a.range + nv d + BitVec.ofNat 64 j) := by
      show readable m a _ ∨ writable m a _; left
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
        Nat.add_assoc]
      exact h.within_range _ (by omega)
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; exact rr 0 (by omega) hj
    · left; exact h.fs_stack 0 j (by simp at hj; omega)
    · right; right; exact rr 8 (by omega) hj
    · left; exact h.fs_stack 8 j (by simp at hj; omega)
    · left; exact h.fs_stack 16 j (by simp at hj; omega)
    · right; right; show readable m a _ ∨ writable m a _; left
      have hj' : j < 8 := hj
      rw [show (8 : Val) = nv 8 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (8 : Nat) < 2 ^ 64 by omega),
        toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
      exact h.within_level _ (by omega)
    · left; exact h.fs_stack 0 j (by simp at hj; omega)
  have ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart e.link (s1.regs.get .rsp + d) := by
    intro d hd
    have hd' : d.toNat ≤ 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide
    rw [sp1, h.sp_add, fs]
    exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x0e preB l_pre s1 pc1
    (pre_straight s1 l1 e.link t1 ta) pre_plain safe
    (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact h.dsp)
  obtain ⟨l2, rip2, mem2, fl2, bx2, r122, r132, ax2, cx2, oth2⟩ := pre_facts s1 l1
  generalize hs2 : runBlock preB s1 = s2 at p2 l2 rip2 mem2 fl2 bx2 r122 r132 ax2 cx2 oth2
  -- the values
  have rl : s1.mem.readSize .q (nv a.range + 0) = nv (lo0 m a) := by
    rw [show (0 : Val) = nv 0 from rfl, h.range_u64 off1 0 (by omega)]; rfl
  have M1d : ∀ p, ¬stack e p →
      (s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).read p = m p := by
    intro p ns; exact h.off_fs off1 0 (by omega) _ p ns
  have rd : (s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).readSize .q
      (nv a.range + 8) = nv (dp m a) := by
    rw [show (8 : Val) = nv 8 from rfl, h.range_u64 M1d 8 (by omega)]; rfl
  have pm : preM s1 = ((s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).writeSize .q (fs e 8)
      ((s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).readSize .q (nv a.range + 8))).writeSize .q
      (fs e 16) (nv a.out) := by
    unfold preM; rw [spk0, spk8, spk16, rdx1, g .r8 (by decide), h.r8]
  have offP : ∀ p, ¬stack e p → (preM s1).read p = m p := by
    intro p ns
    rw [pm, h.store_fs_off _ 16 (by omega) _ p ns, h.store_fs_off _ 8 (by omega) _ p ns]
    exact M1d p ns
  have sl0 : (preM s1).readSize .q (fs e 0) = nv (lo0 m a) := by
    rw [pm, h.slot_other _ 0 16 (by omega) (by omega) (by omega),
      h.slot_other _ 0 8 (by omega) (by omega) (by omega), load_store]
    exact rl
  have sl8 : (preM s1).readSize .q (fs e 8) = nv (dp m a) := by
    rw [pm, h.slot_other _ 8 16 (by omega) (by omega) (by omega), load_store]; exact rd
  have sl16 : (preM s1).readSize .q (fs e 16) = nv a.out := by
    rw [pm, load_store]
  have rcnt : (preM s1).readSize .q (s1.regs.get .rsi + 8) = nv (cnt m a) := by
    rw [rsi1, show (8 : Val) = nv 8 from rfl, h.level_u64 offP 8 (by omega)]; rfl
  have rlo : (preM s1).readSize .q (s1.regs.get .rsp + 0) = nv (lo0 m a) := by rw [spk0]; exact sl0
  -- the jb
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact h.text_off offP
  have sp2 : s2.regs.get .rsp = SP e := by rw [oth2 .rsp (by decide) (by decide) (by decide) (by decide) (by decide), sp1]
  have p3 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x38 2 0x6f .b 0x35 l_jb (t_jb e.link) (by decide)
    h.adm.valid s2 (by rw [rip2, pc1, pcOf_next]) l2 t2 (by rw [sp2]; exact h.dsp)
  have lc : lo0 m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.b.eval s2.flags = decide (lo0 m a < cnt m a) := by
    rw [fl2, rlo, rcnt]
    show (Flags.sub .q _ _ _).cf = _
    rw [ssz_value_level.sub_cf, toNat_ofNat_lt lc, toNat_ofNat_lt cc]
  rw [ev] at p3
  generalize hb : decide (lo0 m a < cnt m a) = b at p3
  refine ⟨_, _, (p1.append p2).append p3, ⟨l2, by show s2.flags.df = false; rw [fl2, df_sub, df1], sp2,
    by rw [bx2, g .rdi (by decide), h.rdi], by rw [r122, g .rsi (by decide), h.rsi],
    by rw [r132, g .rcx (by decide), h.rcx], by rw [ax2, rcnt], by rw [cx2, rlo],
    by rw [mem2]; exact offP, ?_, by rw [mem2]; exact sl0, by rw [mem2]; exact sl8, by rw [mem2]; exact sl16⟩, ?_⟩
  · rw [mem2, pm]
    exact h.saved_fs (h.saved_fs (h.saved_fs (by rw [mem1]; exact fun _ _ _ => rfl) 0 (by omega) _) 8 (by omega) _)
      16 (by omega) _
  · cases b
    · right
      exact ⟨by have := of_decide_eq_false hb; omega, rfl⟩
    · left
      exact ⟨of_decide_eq_true hb, rfl⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
