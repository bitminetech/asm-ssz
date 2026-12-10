import SszProofs.X86_64.ssz_level_root.Head
import SszProofs.X86_64.ssz_child_level.CallRun

/-! The depth dispatch of `ssz_level_root`: `cmpq $64, depth(%r12)` at 0x3b and `je` at 0x41. A level of depth
below or above 64 goes to the `ssz_subtree_root` call (0x43); depth 64 (a spine) to 0x4a, where the range depth word is
set to 0 (0x4a, one step) and the `ssz_progressive_root` call is at 0x53. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

theorem AtS.move {e : Env} {m : Bytes} {a : Args} {u : Cpu} {j d : Nat} (c : AtS e m a u j d) (j' : Nat) (F : Flags)
    (hF : F.df = false) : AtS e m a {u with rip := pcAt e.link j', flags := F} j' d :=
  ⟨c.live, hF, rfl, c.rsp, c.rbx, c.r12, c.r13, c.r14, c.rdi, c.rsi, c.rdx, c.rcx, c.r8, c.keep, c.saved, c.lo, c.depth⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem dispatch {u : Cpu} (c : AtS e m a u 0x3b (L m a).depth) :
    ∃ tr v, RPiece e m a N u v tr 2 ∧ ((L m a).depth ≠ 64 → AtS e m a v 0x43 (L m a).depth) ∧
      ((L m a).depth = 64 → AtS e m a v 0x4a (L m a).depth) := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have dep : (e.cpu.regs.get .rsp + 8 - u.regs.get .rsp).toNat ≤ N := by rw [c.rsp, h.depth_sp]; omega
  have rd : u.mem.readSize .q (u.regs.get .r12 + 0x28) = nv (L m a).depth := by
    rw [c.r12, show (0x28 : Val) = nv 40 from rfl, h.level_u64 c.keep 40 (by decide)]; rfl
  have text0 : TextLoaded e.link u.mem := h.keep0_text c.keep
  have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x3b (cmpMI .r12 0x28 0x40 6) l_cmp u
    c.rip c.live text0 rfl rfl (by
      rw [accessOf_cmpMId]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [c.r12, show (0x28 : Val) = nv 40 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (40 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w) dep
  rw [cmpMId_step u c.live, rd] at p1
  generalize hg : ({u with rip := u.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (nv (L m a).depth) 0x40 u.flags} : Cpu) = g at p1
  have gl : g.ms = none := by rw [← hg]; exact c.live
  have gp : g.rip = pcAt e.link 0x41 := by rw [← hg]; show u.rip + _ = _; rw [c.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [← hg]; exact text0
  have gd : (e.cpu.regs.get .rsp + 8 - g.regs.get .rsp).toNat ≤ N := by rw [← hg]; exact dep
  have gdf : g.flags.df = false := by rw [← hg]; show (Flags.sub _ _ _ _).df = _; rw [df_sub]; exact c.df
  have ge : Cc.e.eval g.flags = decide ((L m a).depth = 64) := by
    rw [← hg]
    show Cc.e.eval (Flags.sub .q (nv (L m a).depth) 0x40 u.flags) = _
    rw [ssz_value_level.e_sub]
    have := ssz_child_level.u64_lt m (a.level + 40)
    apply decide_eq_decide.mpr
    constructor
    · intro q; exact ssz_child_level.nv_inj this (by decide) q
    · intro q; rw [show (L m a).depth = u64At m (a.level + 40) from rfl] at q ⊢; rw [q]; rfl
  have p2 := jccP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x41 2 0x4a .e 7 l_je1 (je1_target e.link)
    (by rw [size_eq]; decide) h.adm.valid g gp gl gt gd
  have mv : ∀ F j', F.df = false → AtS e m a {g with rip := pcAt e.link j', flags := F} j' (L m a).depth := by
    intro F j' hF
    rw [← hg]; exact c.move j' F hF
  by_cases hm : (L m a).depth = 64
  · refine ⟨_, _, p1.append p2, fun hn => absurd hm hn, fun _ => ?_⟩
    have ht : Cc.e.eval g.flags = true := by rw [ge]; exact decide_eq_true hm
    simp only [ht, ↓reduceIte]
    exact mv g.flags 0x4a gdf
  · refine ⟨_, _, p1.append p2, fun _ => ?_, fun hh => absurd hh hm⟩
    have hf : Cc.e.eval g.flags = false := by rw [ge]; exact decide_eq_false hm
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact mv g.flags (0x41 + 2) gdf
end Setup

end Ssz.X86_64.ssz_level_root
