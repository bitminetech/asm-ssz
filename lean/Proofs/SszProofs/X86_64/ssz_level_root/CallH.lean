import SszProofs.X86_64.ssz_level_root.MixBytes

/-! The mix block (offsets 0x48 to 0x78): the length and three zero words at `SP + 16`,
and the arguments of `ssz_hash_pair(ctx, out, SP + 16, out)`; the state at the `call`
at offset 0x7b (`AtH`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state at the `call` of `ssz_hash_pair`, after the callee `ssz_subtree_root` left `f`. -/
structure AtH (e : Env) (m : Bytes) (a : Args) (f v : Cpu) : Prop where
  after : AfterS e m a f
  live : v.ms = none
  df : v.flags.df = false
  rip : v.rip = pcAt e.link 0x7b
  rsp : v.regs.get .rsp = SP e
  rbx : v.regs.get .rbx = nv a.ctx
  r12 : v.regs.get .r12 = nv a.level
  r13 : v.regs.get .r13 = nv a.work
  r14 : v.regs.get .r14 = nv a.out
  rdi : v.regs.get .rdi = nv a.ctx
  rsi : v.regs.get .rsi = nv a.out
  rdx : v.regs.get .rdx = nv ((e.cpu.regs.get .rsp).toNat - 88)
  rcx : v.regs.get .rcx = nv a.out
  mem : v.mem = mixMem f.mem ((e.cpu.regs.get .rsp).toNat - 88) (L m a).length

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem mix_piece {f : Cpu} (hf : AfterS e m a f) (F : Flags) (hF : F.df = false) :
    ∃ tr v, RPiece e m a N {f with rip := pcAt e.link 0x48, flags := F} v tr 9 ∧ AtH e m a f v := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  generalize hg : ({f with rip := pcAt e.link 0x48, flags := F} : Cpu) = g
  have gl : g.ms = none := by rw [← hg]; exact hf.live
  have gp : g.rip = pcAt e.link 0x48 := by rw [← hg]
  have gt : TextLoaded e.link g.mem := by rw [← hg]; exact hf.text
  have gs : g.regs.get .rsp = SP e := by rw [← hg]; exact hf.rsp
  have gr12 : g.regs.get .r12 = nv a.level := by rw [← hg]; exact hf.r12
  have gm : g.mem = f.mem := by rw [← hg]
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have safe : SafeAcc e (Allowed m a) (accessList (observe g mixB)) := by
    rw [mix_access g gl]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl
    · simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [gr12, show (0x38 : Val) = nv 56 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (56 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w
    all_goals (left; rw [gs]; exact h.stack_sp _ (by decide) j hj)
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := mix_facts g gl
  obtain ⟨tr, p⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x48 mixB l_mix g gp
    (mix_straight g gl e.link gt (fun d hd => by
      rw [gs]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    mix_plain safe (fun x hx => by rw [mix_rsp g gl x hx, gs]; exact dsp)
  have len : mixL g = nv (L m a).length := by
    unfold mixL; rw [gr12, gm, show (0x38 : Val) = nv 56 from rfl, h.level_low_u64 hf 56 (by decide)]; rfl
  have G (q : GPR) (n1 : q ≠ .rax) (n2 : q ≠ .rdi) (n3 : q ≠ .rsi) (n4 : q ≠ .rdx) (n5 : q ≠ .rcx) :
      (runBlock mixB g).regs.get q = g.regs.get q := by
    rw [regs2]; unfold mixR
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5)]
  have gq (q : GPR) : g.regs.get q = f.regs.get q := by rw [← hg]
  refine ⟨tr, runBlock mixB g, p, ⟨hf, l2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [fl2, ← hg]; exact hF
  · rw [rip2, gp, pcOf_next]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), gs]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), gq, hf.rbx]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), gq, hf.r12]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), gq, hf.r13]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide), gq, hf.r14]
  · rw [regs2]; unfold mixR; simp (config := {decide := true}) [Regs.get_set_ne, gq, hf.rbx]
  · rw [regs2]; unfold mixR; simp (config := {decide := true}) [gq, hf.r14]
  · rw [regs2]; unfold mixR; simp (config := {decide := true}) [Regs.get_set_ne, gs]
    rw [h.sp_add _ (by decide)]; exact congrArg nv (by show _ + 16 = _; omega)
  · rw [regs2]; unfold mixR; simp (config := {decide := true}) [gq, hf.r14]
  · have ad (d : Val) (k : Nat) (hd : d.toNat = 16 + k) (hk : k ≤ 24) :
        SP e + d = nv ((e.cpu.regs.get .rsp).toNat - 88 + k) := by
      rw [h.sp_add _ (by omega)]; exact congrArg nv (by omega)
    rw [mem2]; unfold mixM mixMem; rw [len, gs, gm, ad 0x10 0 rfl (by omega), ad 0x18 8 rfl (by omega),
      ad 0x20 16 rfl (by omega), ad 0x28 24 rfl (by omega), Nat.add_zero]

end Setup

end Ssz.X86_64.ssz_level_root
