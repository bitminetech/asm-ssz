import SszProofs.X86_64.ssz_level_root.MixBytes
import SszProofs.X86_64.ssz_level_root.Mid
import SszProofs.Reference.CallSiteLevelRoot2

/-! The mix-in hash. `AtH` is the state at the `call` of `ssz_hash_pair` (offset 0xaf) with the
word `x = R - 88` on the stack holding the mixed word (`mixWordOf`): the length route (mixin 1: the
length block at 0x68, `jmp` at 0x8d, the argument block at 0xa1) or the active fields route (mixin 2,
`CallA`) both end here. Off the call slot and `x` the memory is the memory at the join `f`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

abbrev xH (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 88

/-- The state at the `call` of `ssz_hash_pair`; `f` is the state at the join (`AfterD` at offset `j`). -/
structure AtH (e : Env) (m : Bytes) (a : Args) (f : Cpu) (j : Nat) (v : Cpu) : Prop where
  after : AfterD e m a f j
  live : v.ms = none
  df : v.flags.df = false
  rip : v.rip = pcAt e.link 0xaf
  rsp : v.regs.get .rsp = SP e
  rbx : v.regs.get .rbx = nv a.ctx
  r12 : v.regs.get .r12 = nv a.level
  r13 : v.regs.get .r13 = nv a.work
  r14 : v.regs.get .r14 = nv a.out
  rdi : v.regs.get .rdi = nv a.ctx
  rsi : v.regs.get .rsi = nv a.out
  rdx : v.regs.get .rdx = nv (xH e)
  rcx : v.regs.get .rcx = nv a.out
  fr : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → v.mem.read p = f.mem.read p
  xroot : rootAt v.mem.read (xH e) = mixWordOf (D m a) (L m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The hash argument block at 0xa1, from any live state with the word `x` stored. -/
theorem hash_piece {f g : Cpu} {j : Nat} (hf : AfterD e m a f j) (gl : g.ms = none) (gp : g.rip = pcAt e.link 0xa1)
    (gt : TextLoaded e.link g.mem) (gd : g.flags.df = false) (gs : g.regs.get .rsp = SP e)
    (g3 : g.regs.get .rbx = nv a.ctx) (g12 : g.regs.get .r12 = nv a.level) (g13 : g.regs.get .r13 = nv a.work)
    (g14 : g.regs.get .r14 = nv a.out)
    (gfr : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → g.mem.read p = f.mem.read p)
    (gx : rootAt g.mem.read (xH e) = mixWordOf (D m a) (L m a)) :
    ∃ tr v, RPiece e m a N g v tr 4 ∧ AtH e m a f j v := by
  have r := h.room; have := h.big
  have hxH : xH e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  obtain ⟨tr, p⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0xa1 hashB l_hash g gp
    (hash_straight g gl e.link gt) hash_plain (by rw [hash_access g gl]; exact safeAcc_nil _ _)
    (fun x hx => by rw [hash_rsp g gl x hx, gs]; exact dsp)
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := hash_facts g gl
  have G (q : GPR) (n1 : q ≠ .rdi) (n2 : q ≠ .rsi) (n3 : q ≠ .rdx) (n4 : q ≠ .rcx) :
      (runBlock hashB g).regs.get q = g.regs.get q := by
    rw [regs2]; unfold hashR
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]
  refine ⟨tr, runBlock hashB g, p, ⟨hf, l2, by rw [fl2]; exact gd, by rw [rip2, gp, pcOf_next], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [G _ (by decide) (by decide) (by decide) (by decide), gs]
  · rw [G _ (by decide) (by decide) (by decide) (by decide), g3]
  · rw [G _ (by decide) (by decide) (by decide) (by decide), g12]
  · rw [G _ (by decide) (by decide) (by decide) (by decide), g13]
  · rw [G _ (by decide) (by decide) (by decide) (by decide), g14]
  · rw [regs2]; unfold hashR; simp (config := {decide := true}) [Regs.get_set_ne, g3]
  · rw [regs2]; unfold hashR; simp (config := {decide := true}) [g14]
  · rw [regs2]; unfold hashR; simp (config := {decide := true}) [Regs.get_set_ne, gs]
    rw [h.sp_add _ (by decide)]; exact congrArg nv (by show _ + 16 = _; omega)
  · rw [regs2]; unfold hashR; simp (config := {decide := true}) [g14]
  · rw [mem2]; exact gfr
  · rw [mem2]; exact gx

/-- The length route from offset 0x68 (mixin 1): the length block, the `jmp`, the argument block. -/
theorem len_piece {f : Cpu} (hf : AfterD e m a f 0x68) (hm1 : (L m a).mixin = 1) :
    ∃ tr v, RPiece e m a N f v tr 10 ∧ AtH e m a f 0x68 v := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have hxH : xH e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have safe : SafeAcc e (Allowed m a) (accessList (observe f lenB)) := by
    rw [len_access f hf.live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl
    · simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [hf.r12, show (0x38 : Val) = nv 56 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (56 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w
    all_goals (left; rw [hf.rsp]; exact h.stack_sp _ (by decide) j hj)
  obtain ⟨tr, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x68 lenB l_len f hf.rip
    (len_straight f hf.live e.link hf.text (fun d hd => by
      rw [hf.rsp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    len_plain safe (fun x hx => by rw [len_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := len_facts f hf.live
  generalize hs1 : runBlock lenB f = s1 at p1 l2 rip2 regs2 mem2 fl2
  have rg1 : ∀ q, q ≠ .rax → s1.regs.get q = f.regs.get q := by
    intro q hq; rw [regs2]; unfold lenR; exact Regs.get_set_ne _ _ _ _ (Ne.symm hq)
  have xs : ∀ d (k : Nat), d.toNat = 16 + k → k ≤ 24 → f.regs.get .rsp + d = nv ((e.cpu.regs.get .rsp).toNat - 88 + k) := by
    intro d k hd hk; rw [hf.rsp, h.sp_add _ (by omega)]; exact congrArg nv (by omega)
  have len : mixL f = nv (L m a).length := by
    unfold mixL; rw [hf.r12, show (0x38 : Val) = nv 56 from rfl, h.level_low_u64 hf 56 (by decide)]; rfl
  have m1 : s1.mem = mixMem f.mem (xH e) (L m a).length := by
    rw [mem2]; unfold mixM mixMem xH; rw [len, xs 0x10 0 rfl (by omega), xs 0x18 8 rfl (by omega),
      xs 0x20 16 rfl (by omega), xs 0x28 24 rfl (by omega), Nat.add_zero]
  have l1 : s1.ms = none := l2
  have sp1 : s1.regs.get .rsp = SP e := by rw [rg1 _ (by decide), hf.rsp]
  have pc1 : s1.rip = pcAt e.link 0x8d := by rw [rip2, hf.rip, pcOf_next]
  have outside : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → s1.mem.read p = f.mem.read p := by
    intro p hp
    rw [m1]; unfold mixMem
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have t1 : TextLoaded e.link s1.mem := hf.text.frame (fun p hp => by
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 (Or.inl hp)
    have := (h.stack_iff p).not.mp ns
    exact outside p (by omega))
  have p2 := jmpP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x8d 2 0xa1 0x12 l_jmp2 (jmp2_target e.link)
    (by rw [size_eq]; decide) h.adm.valid s1 pc1 l1 t1 (by rw [sp1]; exact dsp)
  obtain ⟨tr3, v, p3, A⟩ := h.hash_piece hf (g := {s1 with rip := pcAt e.link 0xa1}) l1 rfl t1 (by
      show s1.flags.df = false; rw [fl2]; exact hf.df) (by show s1.regs.get .rsp = _; exact sp1)
    (by show s1.regs.get .rbx = _; rw [rg1 _ (by decide), hf.rbx]) (by show s1.regs.get .r12 = _; rw [rg1 _ (by decide), hf.r12])
    (by show s1.regs.get .r13 = _; rw [rg1 _ (by decide), hf.r13]) (by show s1.regs.get .r14 = _; rw [rg1 _ (by decide), hf.r14])
    outside (by
      show rootAt s1.mem.read (xH e) = _
      rw [m1]
      refine (mixMem_root f.mem (xH e) (L m a).length (by omega) (ssz_child_level.u64_lt _ _)).trans ?_
      unfold mixWordOf; rw [if_pos hm1])
  exact ⟨_, v, ((p1.append p2).append p3).congr rfl rfl, A⟩

end Setup

end Ssz.X86_64.ssz_level_root
