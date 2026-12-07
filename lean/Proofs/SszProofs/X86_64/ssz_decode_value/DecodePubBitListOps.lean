import SszProofs.X86_64.ssz_decode_value.DecodePubSpan
import SszProofs.X86_64.ssz_decode_value.PathB9

/-! Measurement reads and zero tests of bytes inside a bit-list encoding. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

theorem enc_byte_load {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (C : Core e m a u) (cur : CurAt e m a u s)
    {j len : Nat} {dst base : GPR} {disp : Val} {q : Nat}
    (entry : listed dv j [⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx)
    (address : u.regs.get base + disp = nv q) (inside : Within (pos m a) (endAddr m a - pos m a) (nv q)) :
    ∃ t v, DPiece e m a u v t 1 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.rip = pcOf dv e.link (j + len) ∧
      v.regs = u.regs.set dst (nv (byteAt m q).toNat) ∧
      t.map Prod.snd = [⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv q, 1⟩] := by
  obtain ⟨regs, ip, mem, live⟩ := movzxB_facts u C.fr.live dst base disp len
  have byte := h.enc_byte cur (nv q) inside
  rw [address, byte] at regs
  have access := acc_movzxB u len dst base disp
  rw [address] at access
  obtain ⟨t, P, core⟩ := h.pa_gstep C entry pc rfl rfl (by
    rw [access]
    intro acc mem i hi
    simp only [List.mem_singleton] at mem
    subst acc
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    right
    right
    apply allowed_rd
    left
    right
    right
    right
    simpa using inside) mem live (by intro g hg; rw [regs]; exact pa_hg hd g hg)
  have code := mapped_one P C pc entry
  refine ⟨_, _, P, core, mem, ?_, regs, code, ?_⟩
  · rw [ip, pc, pcOf_next]
  · rw [code]
    simp [observe, accessList, access]

private theorem testD_step (u : Cpu) (live : u.ms = none) (r : GPR) (len : Nat) :
    X86.step ⟨.bin .test .d (.reg r) (.reg r), len⟩ u = {
      u with
      rip := u.rip + nv len
      flags := Flags.logic .d (u.regs.get r &&& Size.d.mask &&& Size.d.mask)
        (u.oracle.bits u.oracle.cursor) u.flags
      oracle := u.oracle.draw.2 } := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem test_eq32_jump {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} (C : Core e m a u) {j len jl T x : Nat} {r : GPR} {d : Val} (invert : Bool)
    (pc : u.rip = pcOf dv e.link j)
    (test : listed dv j [⟨.bin .test .d (.reg r) (.reg r), len⟩] = true)
    (jump : listed dv (j + len) [⟨.jcc (if invert then .ne else .e) d, jl⟩] = true)
    (fit : T < 2164) (target : nv (dv.offset + (j + len)) + nv jl + d = nv (dv.offset + T))
    (word : u.regs.get r = nv x) (x32 : x < 2 ^ 32) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      v.rip = pcOf dv e.link (if (if invert then !decide (x = 0) else decide (x = 0)) then T else j + len + jl) ∧
      t.map Prod.snd = [⟨.bin .test .d (.reg r) (.reg r), len⟩, ⟨.jcc (if invert then .ne else .e) d, jl⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [] := by
  obtain ⟨t, v, P, Cv, M, R, pcv, code⟩ := compare_dispatch h C test pc rfl rfl
    (accessOf_binRegReg u len .test .d r r) (testD_step u C.fr.live r len) jump fit target
  have flag : (if invert then Cc.ne else Cc.e).eval
      (Flags.logic .d (u.regs.get r &&& Size.d.mask &&& Size.d.mask) (u.oracle.bits u.oracle.cursor) u.flags) =
      (if invert then !decide (x = 0) else decide (x = 0)) := by
    have eq : decide (nv x = 0) = decide (x = 0) := decide_eq_decide.mpr (nv_eq_lit (by omega) (by decide))
    rw [word, nv_andD x32, nv_andD x32]
    cases invert
    · simp only [Bool.false_eq_true, ite_false, pa_e_logic_d, nv_andD x32, eq]
    · simp only [ite_true, pa_ne_logic_d, nv_andD x32, eq]
  rw [flag] at pcv
  exact ⟨_, _, P, Cv, M, R, pcv, code, by simp [code, observe, accessList, accessOf_binRegReg, accessOf_jcc]⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
