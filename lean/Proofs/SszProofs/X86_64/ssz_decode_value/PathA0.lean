import SszProofs.X86_64.ssz_decode_value.PathC1
import SszProofs.X86_64.MerkleSteps

/-! Group (a) on x86-64, part 0: step lemmas for the leaf's instruction forms that no shared
file has, the flag conditions its jumps read, and the generic step with the facts of a label.

- `pa_cmpMIb_step`, `pa_movzxb_step`, `pa_testD_step`, `pa_shrClD_step`: `cmp` of a memory byte
  with an immediate, `movzx` of a memory byte, `test %eax, %eax`, `shr %cl, %eax`.
- `pa_a_sub_b`: `ja` after a byte compare; `pa_b_sub`: `jb` after a word compare.
- `Setup.pa_gstep`: one instruction that keeps memory and RSP, R12, R13, RBX: a piece and `Core`.
- `Setup.pa_core_cur`: `Core` after a store to a cursor word. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-! ## Steps -/

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pa_cmpMIb_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .b (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .b (s.mem.readSize .b (s.regs.get b + d)) (imm &&& Size.b.mask) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal]

theorem pa_movzxb_step (b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.movx .zero .d .b .rax (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set .rax (s.mem.readSize .b (s.regs.get b + d) &&& Size.b.mask &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, Value.zext, Ea.addr, Ea.offset]

theorem pa_testD_step (len : Nat) :
    X86.step ⟨.bin .test .d (.reg .rax) (.reg .rax), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .d (s.regs.get .rax &&& Size.d.mask &&& Size.d.mask) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, Cpu.undefBit]

theorem pa_shrClD_step (len k : Nat) (hk : 0 < k) (hk8 : k < 8) (hcl : s.regs.get .rcx = BitVec.ofNat 64 k) :
    (X86.step ⟨.shift .shr .d (.reg .rax) .cl, len⟩ s).regs =
      s.regs.set .rax (((s.regs.get .rax &&& Size.d.mask &&& Size.d.mask) >>> k) &&& Size.d.mask) ∧
    (X86.step ⟨.shift .shr .d (.reg .rax) .cl, len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.shift .shr .d (.reg .rax) .cl, len⟩ s).mem = s.mem ∧
    (X86.step ⟨.shift .shr .d (.reg .rax) .cl, len⟩ s).ms = none := by
  have hc : ((s.regs.get GPR.rcx).toNat % 256 &&& BitVec.toNat Size.b.mask % 256) % 32 = k := by
    rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    have hm : BitVec.toNat Size.b.mask % 256 = 255 := rfl
    have h := Nat.and_two_pow_sub_one_eq_mod (k % 256) 8
    rw [show 2 ^ 8 - 1 = 255 from rfl] at h
    rw [hm, h]; omega
  have hk0 : ¬ (k = 0) := by omega
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Value.writeView, Cpu.setRip, Cpu.setFlags, Op.lockIllegal, Value.trunc, Cpu.undefBit,
    Flags.shiftCount, hc, hk0]

end

/-! ## Flags -/

theorem pa_b_sub (a b : Val) (f : Flags) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, Ssz.X86_64.ssz_get_generalized_index.sub_cf]

theorem pa_ff (v : Val) : (v &&& Size.b.mask).toNat = v.toNat % 256 := by
  have : Size.b.mask.toNat = 255 := rfl
  simp only [BitVec.toNat_and, this]
  have h := Nat.and_two_pow_sub_one_eq_mod v.toNat 8
  rw [show 2 ^ 8 - 1 = 255 from rfl] at h
  rw [h]

theorem pa_a_sub_b (x y : Val) (f : Flags) (hx : x.toNat < 256) (hy : y.toNat < 256) :
    Cc.a.eval (Flags.sub .b x y f) = decide (y.toNat < x.toNat) := by
  have hf : ∀ v : Val, Value.trunc .b v = v &&& Size.b.mask := fun v => rfl
  have cf : (Flags.sub .b x y f).cf = decide (x.toNat < y.toNat) := by
    simp only [Flags.sub, Flags.subCF, Value.uval, hf, pa_ff, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have zf : (Flags.sub .b x y f).zf = decide (x = y) := by
    simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, hf]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h2 := congrArg BitVec.toNat h
      rw [pa_ff, pa_ff, BitVec.toNat_sub] at h2
      have z : (0 : Val).toNat = 0 := rfl
      rw [z] at h2
      apply BitVec.eq_of_toNat_eq
      omega
    · intro h; subst h; simp
  simp only [Cc.eval, cf, zf]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : x.toNat < y.toNat <;> simp [h, h2] <;> omega


theorem pa_e_logic_d (w : Val) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .d w af f) = decide (w &&& Size.d.mask = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]
  rw [Bool.eq_iff_iff]; simp

theorem pa_ne_logic_d (w : Val) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .d w af f) = !decide (w &&& Size.d.mask = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]
  rw [Bool.eq_iff_iff]; simp

theorem pa_m32 (y : Nat) : y &&& 4294967295 = y % 4294967296 := by
  have := Nat.and_two_pow_sub_one_eq_mod y 32
  simpa using this

theorem pa_m3 (y : Nat) : y &&& 7 = y % 8 := by
  have := Nat.and_two_pow_sub_one_eq_mod y 3
  simpa using this

theorem pa_mask_nv {x : Nat} (hx : x < 2 ^ 32) : nv x &&& Size.d.mask = nv x := by
  apply BitVec.eq_of_toNat_eq
  have h1 : Size.d.mask.toNat = 4294967295 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, pa_m32]
  omega

theorem pa_and7 (L : Nat) :
    nv L &&& Size.d.mask &&& (0x7#64 &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask = nv (L % 8) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : Size.d.mask.toNat = 4294967295 := rfl
  have h2 : (0x7#64 &&& Size.d.mask).toNat = 7 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, h2, pa_m32, pa_m3]
  omega

theorem pa_readb (M : Mem) (A : Val) : M.readSize .b A = (M.read A).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

theorem pa_u64_of_read {M : Mem} {x n : Nat} (hn : n < 2 ^ 64) (hr : M.readSize .q (nv x) = nv n) :
    u64At M.read x = n := by
  have := u64_read M.read M (fun _ => rfl) x
  rw [hr] at this
  exact ((nv_eq_lit hn (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)).mp this).symm

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- One instruction that keeps the memory, RSP, R12, R13 and RBX: a piece, and `Core` kept. -/
theorem pa_gstep {u : Cpu} (hc : Core e m a u) {j : Nat} {i : Instr} (ok : listed dv j [i] = true)
    (pc : u.rip = pcOf dv e.link j) (hr : Crypto.X86_64.isReturn i = false) (hcl : isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i u))
    (hm : (X86.step i u).mem = u.mem) (live : (X86.step i u).ms = none)
    (hg : ∀ g, (g = GPR.rsp ∨ g = GPR.r12 ∨ g = GPR.r13 ∨ g = GPR.rbx) →
      (X86.step i u).regs.get g = u.regs.get g) :
    ∃ tr, DPiece e m a u (X86.step i u) tr 1 ∧ Core e m a (X86.step i u) := by
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok u pc hc.fr.live
    hc.fr.text hr hcl safe (by rw [hc.fr.rsp]; exact h.dsp)
  exact ⟨_, p, Core.same hc hm live (by rw [p.run.df]; exact hc.fr.df) (hg _ (Or.inl rfl))
    (hg _ (Or.inr (Or.inr (Or.inl rfl)))) (hg _ (Or.inr (Or.inr (Or.inr rfl)))) (hg _ (Or.inr (Or.inl rfl)))⟩

/-- `Core` after a store to a cursor word. -/
theorem pa_core_cur {u v : Cpu} (hc : Core e m a u) (d : Nat) (hd : d = 0 ∨ d = 8) (w : Val)
    (hm : v.mem = u.mem.writeSize .q (nv (a.cursor + d)) w) (live : v.ms = none) (df : v.flags.df = false)
    (rsp : v.regs.get .rsp = u.regs.get .rsp) (r13 : v.regs.get .r13 = u.regs.get .r13)
    (rbx : v.regs.get .rbx = u.regs.get .rbx) (r12 : v.regs.get .r12 = u.regs.get .r12) : Core e m a v := by
  have cf := h.cursor_fits
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  refine h.core_keep hc live df rsp r13 rbx r12 ?_ ?_ ?_
  · rw [hm]; exact (textLoaded_store (h.cur_textApart d (by omega))).mpr hc.fr.text
  · intro c hc'
    rw [hm, ← h.sp_add c]
    exact h.local_after_store u.mem d (by omega) w c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
  · intro q lo hi'
    rw [hm]
    apply store_nat_outside _ _ (by omega)
    have := h.off_cursor q (h.stack_frame q (by omega) (by omega))
    omega

/-- `CurAt` after `cursor.next := n` (no stores yet). -/
theorem pa_cur_next {u v : Cpu} (cur : CurAt e m a u (st0 m a)) {n : Nat}
    (hm : v.mem = u.mem.writeSize .q (nv (a.cursor + 8)) (nv n)) : CurAt e m a v { st0 m a with next := n } := by
  have cf := h.cursor_fits
  have out : ∀ q : Address, (q.toNat < a.cursor + 8 ∨ a.cursor + 16 ≤ q.toNat) → v.mem.read q = u.mem.read q := by
    intro q hq; rw [hm]; exact store_nat_outside _ _ (by omega) _ _ (by omega)
  refine ⟨?_, ?_, fun hw p x hp => ?_, fun q ns nc hs => ?_,
    Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil m a _ _⟩
  · show u64At v.mem.read a.cursor = pos m a
    rw [u64At_congr' (M' := u.mem.read) a.cursor (fun j hj => out _ (by
      unfold addr; rw [toNat_ofNat_lt (by omega)]; omega))]
    exact cur.pos
  · show u64At v.mem.read (a.cursor + 8) = n % 2 ^ 64
    apply pa_u64_of_read (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))
    rw [hm, load_store]
    exact (Ssz.Proofs.Reference.DecodeMeasureWrap.ofNat_mod64 n).symm
  · simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at hp
  · have nc' : q.toNat < a.cursor ∨ a.cursor + 16 ≤ q.toNat := by unfold Within at nc; omega
    rw [out q (by omega)]
    exact cur.keep q ns nc hs

end Setup

end Ssz.X86_64.ssz_decode_value
