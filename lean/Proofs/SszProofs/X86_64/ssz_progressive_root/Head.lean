import SszProofs.X86_64.ssz_progressive_root.Acc

/-! ENTER, the argument moves, the zero node in `out`, the leaf count and the `jae` of
`ssz_progressive_root`: from the entry to offset 0x4f (`lo < count`) or 0xc6 (no data). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem ae_sub' (a b : Val) (f : Flags) : Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, ssz_value_level.sub_cf]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem be_sub' (a b : Val) (f : Flags) : Cc.be.eval (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) :=
  ssz_value_level.be_sub a b f

/-- A store of zero writes zero bytes. -/
theorem w0_in (M : Mem) (A k : Nat) (hk : k < 8) (hA : A + 8 ≤ 2 ^ 64) :
    (M.writeSize .q (nv A) 0).read (nv (A + k)) = 0 := by
  rw [show nv (A + k) = nv A + BitVec.ofNat 64 k from by unfold nv; rw [BitVec.ofNat_add]]
  simp only [Mem.writeSize, Size.bytes]
  rw [writeN_read_inside _ _ _ 8 k hk (Nat.le_refl _)]
  simp

/-- Four zero stores zero the 32 bytes. -/
theorem zero4 (M : Mem) (O : Nat) (hO : O + 32 ≤ 2 ^ 64) (i : Nat) (hi : i < 32) :
    ((((M.writeSize .q (nv O) 0).writeSize .q (nv (O + 8)) 0).writeSize .q (nv (O + 16)) 0).writeSize .q
      (nv (O + 24)) 0).read (nv (O + i)) = 0 := by
  have hv : (nv (O + i)).toNat = O + i := toNat_ofNat_lt (by omega)
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with c | c | c | c
  · rw [store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega), store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega),
      store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega)]
    exact w0_in _ O i c (by omega)
  · rw [store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega), store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega),
      show O + i = (O + 8) + (i - 8) by omega]
    exact w0_in _ (O + 8) (i - 8) (by omega) (by omega)
  · rw [store_nat_outside _ _ (by omega) _ _ (by rw [hv]; omega), show O + i = (O + 16) + (i - 16) by omega]
    exact w0_in _ (O + 16) (i - 16) (by omega) (by omega)
  · rw [show O + i = (O + 24) + (i - 24) by omega]
    exact w0_in _ (O + 24) (i - 24) (by omega) (by omega)

/-- The state after the `jae` at 0x4d: registers, the zero node in `out`, the first depth at
RSP + 0x10; memory off the stack and off `out` is the entry memory. -/
structure AtC (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  r14 : u.regs.get .r14 = nv a.out
  rax : u.regs.get .rax = nv (lo0 m a)
  rcx : u.regs.get .rcx = nv (d0 m a)
  rsi : u.regs.get .rsi = nv (cnt m a)
  off : ∀ p, ¬stack e p → ¬Within a.out 32 p → u.mem.read p = m p
  zero : ∀ i < 32, u.mem.read (nv (a.out + i)) = 0
  saved : Saved e u.mem
  sD : u.mem.readSize .q (fs e 0x10) = nv (d0 m a)

/-- The accesses of the head: ENTER, the range words and the first depth, the zero node, the leaf count. -/
def headAcc (e : Env) (a : Args) : List DataAccess :=
  accessList (observe e.cpu (enterCode 0x48 4)) ++
    [⟨false, nv a.range + 0, 8⟩, ⟨false, nv a.range + 8, 8⟩, ⟨true, fs e 16, 8⟩] ++
    [⟨true, nv a.out + 0, 8⟩, ⟨true, nv a.out + 8, 8⟩, ⟨true, nv a.out + 0x10, 8⟩, ⟨true, nv a.out + 0x18, 8⟩] ++
    [⟨false, nv a.level + 8, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem text_off {M : Mem} (off : ∀ p, ¬stack e p → M.read p = m p) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [off p (fun st => (h.adm.stackApart p st).1 c), h.adm.memory])

theorem text_off2 {M : Mem} (off : ∀ p, ¬stack e p → ¬Within a.out 32 p → M.read p = m p) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [off p (fun st => (h.adm.stackApart p st).1 c) (fun w => h.adm.dataApart p (Or.inl w) c), h.adm.memory])

theorem enter_piece : ∃ tr, AP e m a N e.cpu (runBlock (enterCode 0x48 4) e.cpu) tr 7
    (accessList (observe e.cpu (enterCode 0x48 4))) := by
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
  exact block_ap (e := e) (m := m) (a := a) (N := N) 0 (enterCode 0x48 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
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

theorem level_u64 {M : Mem} (off : ∀ p, ¬stack e p → ¬Within a.out 32 p → M.read p = m p) (d : Nat) (hd : d + 8 ≤ 96) :
    M.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega]
    refine off _ (h.readable_not_stack (h.within_level (d + j) (by omega))) ?_
    intro w
    unfold Apart levelSize at ol
    unfold Within at w
    rw [toNat_ofNat_lt (by omega)] at w
    omega)

/-- ENTER, the argument block, the zero node, the leaf count and `jae`. -/
theorem head : ∃ tr u, AP e m a N e.cpu u tr 21 (headAcc e a) ∧ AtC e m a u ∧
    ((lo0 m a < cnt m a ∧ u.rip = pcAt e.link 0x4f) ∨ (cnt m a ≤ lo0 m a ∧ u.rip = pcAt e.link 0xc6)) := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have of := h.outFits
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
    rw [rip1, h.adm.pc]; exact pcOf_next pr e.link 0 14
  have g (q : GPR) (hq : q ≠ .rsp) : s1.regs.get q = e.cpu.regs.get q := by
    rw [g1 q hq]
  have spk16 : s1.regs.get .rsp + 0x10 = fs e 16 := by rw [sp1, sp_add (e := e)]; rfl
  have rdx1 : s1.regs.get .rdx = nv a.range := by rw [g .rdx (by decide), h.rdx]
  have rcx1 : s1.regs.get .rcx = nv a.work := by rw [g .rcx (by decide), h.rcx]
  -- the argument block
  have safe2 : SafeAcc e (Allowed m a) (accessList (observe s1 argB)) := by
    rw [arg_access s1 l1, rdx1, spk16]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    have rr (d : Nat) (hd : d + 8 ≤ 16) (hj : j < 8) : Allowed m a false (nv a.range + nv d + BitVec.ofNat 64 j) := by
      show readable m a _ ∨ writable m a _; left
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
        Nat.add_assoc]
      exact h.within_range _ (by omega)
    rcases hacc with rfl | rfl | rfl
    · right; right; exact rr 0 (by omega) hj
    · right; right
      have := rr 8 (by omega) hj
      rwa [show (8 : Val) = nv 8 from rfl]
    · left; exact h.fs_stack 16 j (by simp at hj; omega)
  have ta2 : TextApart e.link (s1.regs.get .rsp + 0x10) := by
    rw [spk16]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨tr2, p2⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x0e argB l_arg s1 pc1
    (arg_straight s1 l1 e.link t1 ta2) arg_plain safe2
    (fun x hx => by rw [arg_rsp s1 l1 x hx, sp1]; exact h.dsp)
  obtain ⟨l2, rip2, mem2, fl2, bx2, r122, r132, r142, ax2, cx2, oth2⟩ := arg_facts s1 l1
  generalize hs2 : runBlock argB s1 = s2 at p2 l2 rip2 mem2 fl2 bx2 r122 r132 r142 ax2 cx2 oth2
  have rl : s1.mem.readSize .q (s1.regs.get .rdx + 0) = nv (lo0 m a) := by
    rw [rdx1, show (0 : Val) = nv 0 from rfl, h.range_u64 off1 0 (by omega)]; rfl
  have rd : s1.mem.readSize .q (s1.regs.get .rdx + 8) = nv (d0 m a) := by
    rw [rdx1, show (8 : Val) = nv 8 from rfl, h.range_u64 off1 8 (by omega)]; rfl
  have sp2 : s2.regs.get .rsp = SP e := by
    rw [oth2 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), sp1]
  have mem2' : s2.mem = s1.mem.writeSize .q (fs e 16) (nv (d0 m a)) := by
    rw [mem2]; unfold argM; rw [spk16, rd]
  have off2 : ∀ p, ¬stack e p → s2.mem.read p = m p := fun p ns => by
    rw [mem2']; exact (h.store_fs_off _ 16 (by omega) _ p ns).trans (off1 p ns)
  have t2 : TextLoaded e.link s2.mem := h.text_off off2
  have r14v : s2.regs.get .r14 = nv a.out := by rw [r142, g .r8 (by decide), h.r8]
  -- the zero block
  have ww (d : Val) (n : Nat) (hd : d = nv n) (hn : n + 8 ≤ 32) (j : Nat) (hj : j < 8) :
      Allowed m a true (nv a.out + d + BitVec.ofNat 64 j) := by
    show writable m a _
    rw [hd, nv_add, nv_add, toNat_ofNat_lt (show n < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
      Nat.add_assoc]
    exact h.within_out _ (by omega)
  have safe3 : SafeAcc e (Allowed m a) (accessList (observe s2 zeroB)) := by
    rw [zero_access s2 l2, r14v]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact Or.inr (Or.inr (ww _ 0 rfl (by omega) j hj))
    · exact Or.inr (Or.inr (ww _ 8 rfl (by omega) j hj))
    · exact Or.inr (Or.inr (ww _ 16 rfl (by omega) j hj))
    · exact Or.inr (Or.inr (ww _ 24 rfl (by omega) j hj))
  have ta3 : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart e.link (s2.regs.get .r14 + d) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rw [r14v]
    have tw (n : Nat) (hn : n + 8 ≤ 32) (hd : d = nv n) : TextApart e.link (nv a.out + d) := by
      rw [hd, nv_add, toNat_ofNat_lt (show n < 2 ^ 64 by omega)]
      exact h.textApart_writable (a.out + n) (by omega) (fun p lo hi => by
        have := h.within_out (p.toNat - a.out) (by omega)
        rwa [show a.out + (p.toNat - a.out) = p.toNat by omega, show nv p.toNat = p by simp] at this)
    rcases hd with rfl | rfl | rfl | rfl
    · exact tw 0 (by omega) rfl
    · exact tw 8 (by omega) rfl
    · exact tw 16 (by omega) rfl
    · exact tw 24 (by omega) rfl
  obtain ⟨tr3, p3⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x26 zeroB l_zero s2
    (by rw [rip2, pc1, pcOf_next pr e.link 0x0e 24]) (zero_straight s2 l2 e.link t2 ta3) zero_plain safe3
    (fun x hx => by rw [zero_rsp s2 l2 x hx, sp2]; exact h.dsp)
  obtain ⟨l3, rip3, mem3, fl3, reg3⟩ := zero_facts s2 l2
  generalize hs3 : runBlock zeroB s2 = s3 at p3 l3 rip3 mem3 fl3 reg3
  have mem3' : s3.mem = zeroM s2 := mem3
  have mem3c : s3.mem = (((s2.mem.writeSize .q (nv a.out) 0).writeSize .q (nv (a.out + 8)) 0).writeSize .q
      (nv (a.out + 16)) 0).writeSize .q (nv (a.out + 24)) 0 := by
    rw [mem3']; unfold zeroM; rw [r14v]
    try simp only [BitVec.add_zero]
    rw [show (8 : Val) = nv 8 from rfl, show (0x10 : Val) = nv 16 from rfl, show (0x18 : Val) = nv 24 from rfl]
    simp only [nv_add, show (0 : Val).toNat = 0 from rfl, Nat.add_zero, show (nv 8).toNat = 8 from rfl, show (nv 16).toNat = 16 from rfl, show (nv 24).toNat = 24 from rfl]
  have off3 : ∀ p, ¬stack e p → ¬Within a.out 32 p → s3.mem.read p = m p := by
    intro p ns no
    rw [mem3c]
    have hp : ¬ (a.out ≤ p.toNat ∧ p.toNat < a.out + 32) := no
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact off2 p ns
  have zero3 : ∀ i < 32, s3.mem.read (nv (a.out + i)) = 0 := fun i hi => by
    rw [mem3c]; exact zero4 _ a.out (by omega) i hi
  have nst (A : Nat) (hA : a.out ≤ A) (hA2 : A + 8 ≤ a.out + 32) : ∀ j < 8, ¬stack e (nv (A + j)) := by
    intro j hj
    apply h.writable_not_stack
    have := h.within_out (A + j - a.out) (by omega)
    rwa [show a.out + (A + j - a.out) = A + j by omega] at this
  have sv3 : Saved e s3.mem := by
    rw [mem3c]
    refine h.saved_far (h.saved_far (h.saved_far (h.saved_far ?_ _ (by omega) (nst a.out (by omega) (by omega)) _) _
      (by omega) (nst (a.out + 8) (by omega) (by omega)) _) _ (by omega) (nst (a.out + 16) (by omega) (by omega)) _) _
      (by omega) (nst (a.out + 24) (by omega) (by omega)) _
    rw [mem2']
    exact h.saved_fs (by rw [mem1]; exact fun _ _ _ => rfl) 16 (by omega) _
  have sD3 : s3.mem.readSize .q (fs e 0x10) = nv (d0 m a) := by
    rw [mem3c, h.slot_far _ (a.out + 24) (by omega) (nst (a.out + 24) (by omega) (by omega)) 0x10 (by omega),
      h.slot_far _ (a.out + 16) (by omega) (nst (a.out + 16) (by omega) (by omega)) 0x10 (by omega),
      h.slot_far _ (a.out + 8) (by omega) (nst (a.out + 8) (by omega) (by omega)) 0x10 (by omega),
      h.slot_far _ a.out (by omega) (nst a.out (by omega) (by omega)) 0x10 (by omega), mem2']
    exact (load_store _ _ _).trans rfl
  have t3 : TextLoaded e.link s3.mem := h.text_off2 off3
  have rsp3 : s3.regs.get .rsp = SP e := by rw [reg3, sp2]
  have rcnt : s3.mem.readSize .q (s3.regs.get .r12 + 8) = nv (cnt m a) := by
    rw [reg3 .r12, r122, g .rsi (by decide), h.rsi, show (8 : Val) = nv 8 from rfl, h.level_u64 off3 8 (by omega)]; rfl
  have safe4 : SafeAcc e (Allowed m a) (accessList (observe s3 cntB)) := by
    rw [cnt_access s3 l3, reg3 .r12, r122, g .rsi (by decide), h.rsi]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    subst hacc
    right; right
    show readable m a _ ∨ writable m a _; left
    simp only at hj ⊢
    rw [show (8 : Val) = nv 8 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (8 : Nat) < 2 ^ 64 by omega),
      toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
    have lf := h.levelFits
    exact h.within_level _ (by omega)
  obtain ⟨tr4, p4⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x45 cntB l_cnt s3
    (by rw [rip3, rip2, pc1, pcOf_next pr e.link 0x0e 24, pcOf_next pr e.link 0x26 31]) (cnt_straight s3 l3 e.link t3)
    cnt_plain safe4 (fun x hx => by rw [cnt_rsp s3 l3 x hx, rsp3]; exact h.dsp)
  obtain ⟨l4, rip4, mem4, fl4, rsi4, oth4⟩ := cnt_facts s3 l3
  generalize hs4 : runBlock cntB s3 = s4 at p4 l4 rip4 mem4 fl4 rsi4 oth4
  have pc4 : s4.rip = pcAt e.link 0x4d := by
    rw [rip4, rip3, rip2, pc1, pcOf_next pr e.link 0x0e 24, pcOf_next pr e.link 0x26 31, pcOf_next pr e.link 0x45 8]
  have rsp4 : s4.regs.get .rsp = SP e := by rw [oth4 .rsp (by decide), rsp3]
  have t4 : TextLoaded e.link s4.mem := by rw [mem4]; exact t3
  have p5 := jcc_ap (e := e) (m := m) (a := a) (N := N) 0x4d 0xc6 .ae 0x77 l_jae0 (t_jae0 e.link) (by decide)
    h.adm.valid s4 pc4 l4 t4 (by rw [rsp4]; exact h.dsp)
  have lc : lo0 m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ax3 : s3.regs.get .rax = nv (lo0 m a) := by
    rw [reg3 .rax, ax2, rl]
  have ev : Cc.ae.eval s4.flags = decide (cnt m a ≤ lo0 m a) := by
    rw [fl4, ax3, rcnt, ae_sub', toNat_ofNat_lt lc, toNat_ofNat_lt cc]
  rw [ev] at p5
  generalize hb : decide (cnt m a ≤ lo0 m a) = b at p5
  have gg (q : GPR) (hq : q ≠ .rsi) : s4.regs.get q = s2.regs.get q := by rw [oth4 q hq, reg3 q]
  have q2 := p2.congr (A' := [⟨false, nv a.range + 0, 8⟩, ⟨false, nv a.range + 8, 8⟩, ⟨true, fs e 16, 8⟩])
    (by rw [arg_access s1 l1, rdx1, spk16])
  have q3 := p3.congr (A' := [⟨true, nv a.out + 0, 8⟩, ⟨true, nv a.out + 8, 8⟩, ⟨true, nv a.out + 0x10, 8⟩,
      ⟨true, nv a.out + 0x18, 8⟩]) (by rw [zero_access s2 l2, r14v])
  have q4 := p4.congr (A' := [⟨false, nv a.level + 8, 8⟩])
    (by rw [cnt_access s3 l3, reg3 .r12, r122, g .rsi (by decide), h.rsi])
  refine ⟨_, _, ((((p1.append q2).append q3).append q4).append p5).congr (by simp only [headAcc, List.append_nil]), ⟨l4, ?_, rsp4,
    by rw [gg .rbx (by decide), bx2, g .rdi (by decide), h.rdi], by rw [gg .r12 (by decide), r122, g .rsi (by decide), h.rsi],
    by rw [gg .r13 (by decide), r132, rcx1], by rw [gg .r14 (by decide), r14v],
    by rw [gg .rax (by decide), ax2, rl], by rw [gg .rcx (by decide), cx2, rd], by rw [rsi4, rcnt],
    by rw [mem4]; exact off3, by rw [mem4]; exact zero3, by rw [mem4]; exact sv3, by rw [mem4]; exact sD3⟩, ?_⟩
  · show s4.flags.df = false
    rw [fl4, df_sub, fl3, fl2, df1]
  · cases b
    · left
      exact ⟨by have := of_decide_eq_false hb; omega, by simp⟩
    · right
      exact ⟨of_decide_eq_true hb, by simp⟩
end Setup

end Ssz.X86_64.ssz_progressive_root
