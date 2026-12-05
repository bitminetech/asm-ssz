import SszProofs.X86_64.ssz_serialize.Hdr

/-! The two ways of `ssz_serialize` into label 90 (267) past the measuring call: label 80
(`mov $1, %eax` at 262) from any frame state, and `xor %eax, %eax; jmp` after the
writing call (0x102). -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference SerTop
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD)
open Ssz.X86_64.ssz_hash_tree_root (movE jmpI)

namespace Setup'
variable {e : Env} {m : Bytes} {a : SerTop.Args} {R : Address → Prop} (h : SerTop.Setup serialize e m a R)
include h

/-- Label 80 from a frame state at 262. -/
theorem err_at {u : Cpu} (live : u.ms = none) (text : TextLoaded e.link u.mem) (df : u.flags.df = false)
    (rip : u.rip = pcOf serialize e.link 262) (rsp : u.regs.get .rsp = SP e) (sv : Saved e u.mem) :
    ∃ tr g, SPiece e m a R u g tr 1 ∧ Exit serialize e (262 + 5) g ∧ g.regs.get .rax = 1 ∧ g.mem = u.mem := by
  have dsp := h.dsp
  have p := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member 262 movE serCode.l_err
    u rip live text rfl rfl (by simp [movE, accessOf_movImmD, safeAcc_nil]) (by rw [rsp]; exact dsp)
  have st : X86.step movE u = {u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} :=
    movImmD_step u live 1 5
  rw [st] at p
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = 1 := by decide
  generalize hg : ({u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = g at p
  have gl : g.ms = none := by rw [← hg]; exact live
  have gm : g.mem = u.mem := by rw [← hg]
  have gd : g.flags.df = false := by rw [← hg]; exact df
  have gp : g.rip = pcOf serialize e.link (262 + 5) := by rw [← hg]; show u.rip + _ = _; rw [rip, pcOf_next]
  have gs : g.regs.get .rsp = SP e := by
    rw [← hg]; show (u.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact rsp
  have ga : g.regs.get .rax = 1 := by rw [← hg]; show (u.regs.set .rax _).get .rax = _; rw [Regs.get_set_same, one]
  exact ⟨_, g, p, ⟨gl, by rw [gm]; exact text, gd, gp, gs, by rw [gm]; exact sv⟩, ga, gm⟩

/-- `xor %eax, %eax; jmp 90f` after the writing call. -/
theorem fin2 {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem) (df : f.flags.df = false)
    (rip : f.rip = pcOf serialize e.link 0x102) (rsp : f.regs.get .rsp = SP e) (sv : Saved e f.mem) :
    ∃ tr g, SPiece e m a R f g tr 2 ∧ Exit serialize e (262 + 5) g ∧ g.regs.get .rax = 0 ∧ g.mem = f.mem := by
  have dsp := h.dsp
  have p1 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member 0x102 zeroD l_zero f
    rip live text rfl rfl (by simp [zeroD, accessOf_binRegReg, safeAcc_nil]) (by rw [rsp]; exact dsp)
  have st := zeroEax_step f live 2
  rw [show X86.step zeroD f = _ from st] at p1
  generalize hz : ({f with regs := f.regs.set .rax 0, rip := f.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = z at p1
  have zl : z.ms = none := by rw [← hz]; exact live
  have zp : z.rip = pcOf serialize e.link 0x104 := by rw [← hz]; show f.rip + _ = _; rw [rip, pcOf_next]
  have zm : z.mem = f.mem := by rw [← hz]
  have zs : z.regs.get .rsp = SP e := by
    rw [← hz]; show (f.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact rsp
  have za : z.regs.get .rax = 0 := by rw [← hz]; show (f.regs.set .rax 0).get .rax = _; rw [Regs.get_set_same]
  have zd : z.flags.df = false := by
    rw [← hz]; show (Flags.logic .d 0 _ f.flags).df = false; rw [Ssz.X86_64.df_logic]; exact df
  have p2 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member 0x104 jmpI l_jmp z zp zl
    (by rw [zm]; exact text) rfl rfl (by simp [jmpI, accessOf_jmp, safeAcc_nil]) (by rw [zs]; exact dsp)
  have cn : canonical (z.rip + BitVec.ofNat 64 2 + 5) = true := by
    rw [zp, jmp_target]; exact pcOf_canonical serialize serCode.member e.link h.adm.valid 267 (by decide +kernel)
  rw [show X86.step jmpI z = {z with rip := z.rip + BitVec.ofNat 64 2 + 5} from jmp_step z zl 5 2 cn] at p2
  exact ⟨_, _, p1.append p2, ⟨zl, by rw [zm]; exact text, zd, by show z.rip + _ + _ = _; rw [zp, jmp_target], zs,
    by rw [zm]; exact sv⟩, za, zm⟩

end Setup'

end Ssz.X86_64.ssz_serialize
