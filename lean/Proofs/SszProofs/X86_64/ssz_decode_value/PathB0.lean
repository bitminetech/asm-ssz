import SszProofs.X86_64.ssz_decode_value.PathD6
import SszProofs.X86_64.ssz_decode_value.PathC1

/-! Group (b) on x86-64 (ByteList label 31, BitList labels 33 to 36): shared tools.

- `Bd e m a u n st`: a body state after `n` steps: `Reach`, `Core`, `CurAt st`.
- `Setup.bd_adv`: one instruction that stores nothing and keeps RSP, R13, RBX, R12.
- Packaged instruction forms (`Setup.bd_ld`, `bd_movR`, `bd_cmpRI`, ...): a new `Bd` (n + 1 steps),
  the new RIP, the same memory, the register written and the registers kept.
- `Setup.bd_jt`, `Setup.bd_jn`: a conditional jump taken or not; `Setup.bd_jmp`.
- `b_sub`, `ae_sub`: the flags the jumps read.
- Entry facts: `pe_of_entry`, `e56_of_entry`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Crypto.ARM64.Imported (DataAccess)

/-- A register a body step may write. -/
def Wr (g : GPR) : Prop := g ≠ .rsp ∧ g ≠ .r13 ∧ g ≠ .rbx ∧ g ≠ .r12

instance (g : GPR) : Decidable (Wr g) := by unfold Wr; infer_instance

/-- A state of the body after `n` steps with the cursor state `st`. -/
structure Bd (e : Env) (m : Bytes) (a : Args) (u : Cpu) (n : Nat) (st : DState) : Prop where
  reach : Reach e m a u n
  core : Core e m a u
  cur : CurAt e m a u st

/-! ## Flags -/

theorem b_sub (a b : Val) (f : Flags) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, Ssz.X86_64.ssz_value_level.sub_cf]

theorem ae_sub (a b : Val) (f : Flags) : Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Ssz.X86_64.ssz_value_level.sub_cf]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem a_sub' (a b : Val) (f : Flags) : Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) :=
  Ssz.X86_64.ssz_value_level.a_sub a b f

theorem e_sub' (a b : Val) (f : Flags) : Cc.e.eval (Flags.sub .q a b f) = decide (a = b) :=
  Ssz.X86_64.ssz_value_level.e_sub a b f

theorem ne_sub' (a b : Val) (f : Flags) : Cc.ne.eval (Flags.sub .q a b f) = !decide (a = b) :=
  Ssz.X86_64.ssz_value_level.ne_sub a b f

/-! ## Entry facts -/

theorem pe_of_entry {m : Bytes} {a : Args} (he : entry m a) : pos m a ≤ endAddr m a := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := he; exact h

theorem e56_of_entry {m : Bytes} {a : Args} (he : entry m a) : endAddr m a ≤ 2 ^ 56 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h

theorem nv_inj' {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : nv x = nv y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this

theorem u64_st_same (M : Mem) (A : Nat) (v : Val) : u64At (M.writeSize .q (nv A) v).read A = v.toNat := by
  have h := u64_read (fun p => (M.writeSize .q (nv A) v).read p) (M.writeSize .q (nv A) v) (fun _ => rfl) A
  rw [load_store] at h
  conv_rhs => rw [h]
  rw [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)]

theorem u64_st_other (M : Mem) (A B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (ap : B + 8 ≤ A ∨ A + 8 ≤ B) (v : Val) : u64At (M.writeSize .q (nv A) v).read B = u64At M.read B := by
  apply u64At_congr'
  intro i hi
  show (M.writeSize .q (nv A) v).read (nv (B + i)) = M.read (nv (B + i))
  rw [store_nat_outside _ _ hA _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cmpRM_step' (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- One instruction that stores nothing and keeps RSP, R13, RBX, R12. -/
theorem bd_adv {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j : Nat} {i : Instr}
    (ok : listed dv j [i] = true) (pc : u.rip = pcOf dv e.link j)
    (hr : Crypto.X86_64.isReturn i = false) (hc : isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i u))
    (hl : (X86.step i u).ms = none) (hm : (X86.step i u).mem = u.mem)
    (hg : ∀ g, ¬Wr g → (X86.step i u).regs.get g = u.regs.get g) :
    Bd e m a (X86.step i u) (n + 1) st := by
  obtain ⟨R, c, cur⟩ := b
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok u pc c.fr.live c.fr.text hr hc
    safe (by rw [c.fr.rsp]; exact h.dsp)
  have R' := R.append p
  have df := h.reach_df R'
  have n1 : ∀ g, g = .rsp ∨ g = .r13 ∨ g = .rbx ∨ g = .r12 → ¬Wr g := by
    intro g hg hw; rcases hg with rfl | rfl | rfl | rfl <;> simp [Wr] at hw
  exact ⟨R', Core.same c hm hl df (hg _ (n1 _ (by simp))) (hg _ (n1 _ (by simp))) (hg _ (n1 _ (by simp)))
    (hg _ (n1 _ (by simp))), CurAt.same cur hm⟩


/-! ## Instruction forms -/

/-- `mov m64 → r64`. -/
theorem bd_ld {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst base : GPR} {disp : Val}
    (hd : Wr dst)
    (ok : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some base, disp := disp}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (safe : ∀ k < 8, stack e (u.regs.get base + disp + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get base + disp + BitVec.ofNat 64 k)) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = u.mem.readSize .q (u.regs.get base + disp) ∧
      (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) ∧ v.flags = u.flags := by
  have st1 := movLoad_step u b.core.fr.live dst base disp len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.mov .q (.reg dst) (.mem {base := some base, disp := disp}), len⟩ u = _ from
        accessOf_load u len dst base disp]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      rcases safe k hk with s | w
      · exact Or.inl s
      · exact Or.inr (Or.inr w))
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by rw [st1]⟩

/-- `mov r64 → r64`. -/
theorem bd_movR {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst src : GPR}
    (hd : Wr dst)
    (ok : listed dv j [⟨.mov .q (.reg dst) (.reg src), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = u.regs.get src ∧ (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) ∧ v.flags = u.flags := by
  have st1 := movReg_step u b.core.fr.live dst src len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.mov .q (.reg dst) (.reg src), len⟩ u = _ from accessOf_movReg u len dst src]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by rw [st1]⟩

/-- `cmp r64, imm`. -/
theorem bd_cmpRI {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r : GPR} {imm : Val}
    (ok : listed dv j [⟨.bin .cmp .q (.reg r) (.imm imm), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ v.flags = Flags.sub .q (u.regs.get r) imm u.flags := by
  have st1 := cmpRegImm_step u b.core.fr.live r imm len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .cmp .q (.reg r) (.imm imm), len⟩ u = _ from accessOf_binRegImm u len .cmp .q r imm]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1]) (fun g _ => by rw [st1]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1], fun g => by rw [st1], by rw [st1]⟩

/-- `cmp r64, r64`. -/
theorem bd_cmpRR {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r s : GPR}
    (ok : listed dv j [⟨.bin .cmp .q (.reg r) (.reg s), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ v.flags = Flags.sub .q (u.regs.get r) (u.regs.get s) u.flags := by
  have st1 := cmpRegReg_step u b.core.fr.live r s len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .cmp .q (.reg r) (.reg s), len⟩ u = _ from accessOf_binRegReg u len .cmp .q r s]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1]) (fun g _ => by rw [st1]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1], fun g => by rw [st1], by rw [st1]⟩

/-- `sub r64, r64`. -/
theorem bd_subRR {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d r : GPR} (hd : Wr d)
    (ok : listed dv j [⟨.bin .sub .q (.reg d) (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get d = u.regs.get d - u.regs.get r ∧ (∀ g, g ≠ d → v.regs.get g = u.regs.get g) := by
  have st1 := subRR_step u b.core.fr.live d r len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .sub .q (.reg d) (.reg r), len⟩ u = _ from accessOf_binRegReg u len .sub .q d r]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ d := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `cmp r64, m64`. -/
theorem bd_cmpRM {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r base : GPR} {disp : Val}
    (ok : listed dv j [⟨.bin .cmp .q (.reg r) (.mem {base := some base, disp := disp}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (safe : ∀ k < 8, stack e (u.regs.get base + disp + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get base + disp + BitVec.ofNat 64 k)) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧
      v.flags = Flags.sub .q (u.regs.get r) (u.mem.readSize .q (u.regs.get base + disp)) u.flags := by
  have st1 := cmpRM_step' u b.core.fr.live r base disp len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .cmp .q (.reg r) (.mem {base := some base, disp := disp}), len⟩ u =
        [⟨false, u.regs.get base + disp, 8⟩] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      rcases safe k hk with s | w
      · exact Or.inl s
      · exact Or.inr (Or.inr w))
    (by rw [st1]; exact b.core.fr.live) (by rw [st1]) (fun g _ => by rw [st1]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1], fun g => by rw [st1], by rw [st1]⟩

/-- `cmp m64, imm`. -/
theorem bd_cmpMI {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {base : GPR} {disp imm : Val}
    (ok : listed dv j [⟨.bin .cmp .q (.mem {base := some base, disp := disp}) (.imm imm), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (safe : ∀ k < 8, stack e (u.regs.get base + disp + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get base + disp + BitVec.ofNat 64 k)) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧
      v.flags = Flags.sub .q (u.mem.readSize .q (u.regs.get base + disp)) imm u.flags := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step u b.core.fr.live base disp imm len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .cmp .q (.mem {base := some base, disp := disp}) (.imm imm), len⟩ u = _ from
        accessOf_cmpMI base disp imm len u]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      rcases safe k hk with s | w
      · exact Or.inl s
      · exact Or.inr (Or.inr w))
    (by rw [st1]; exact b.core.fr.live) (by rw [st1]) (fun g _ => by rw [st1]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1], fun g => by rw [st1], by rw [st1]⟩

/-- `lea r64, [base + disp]`. -/
theorem bd_lea {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst base : GPR} {disp : Val}
    (hd : Wr dst)
    (ok : listed dv j [⟨.lea .q dst {base := some base, disp := disp}, len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = u.regs.get base + disp ∧ (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) ∧
      v.flags = u.flags := by
  have st1 := lea_step u b.core.fr.live dst base disp len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.lea .q dst {base := some base, disp := disp}, len⟩ u = _ from accessOf_lea u len dst _]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by rw [st1]⟩

/-- `lea r64, [base + idx]`. -/
theorem bd_leaIdx {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst base idx : GPR}
    {disp : Val} (hd : Wr dst)
    (ok : listed dv j [⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s1, disp := disp}, len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = u.regs.get base + u.regs.get idx * 1 + disp ∧
      (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) ∧ v.flags = u.flags := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.leaIdx_step u b.core.fr.live dst base idx disp len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s1, disp := disp}, len⟩ u =
        _ from accessOf_lea u len dst _]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], by rw [st1]⟩

/-- A conditional jump taken. -/
theorem bd_jt {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {c : Cc} {d : Val}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (pc : u.rip = pcOf dv e.link j) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (holds : c.eval u.flags = true) :
    Bd e m a {u with rip := pcOf dv e.link T} (n + 1) st := by
  obtain ⟨R, co, cur⟩ := b
  have p := jcc_taken_piece (m := m) (a := a) j c d len ok T hT target u pc co.fr.live co.fr.text holds
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  have R' := R.append p
  exact ⟨R', Core.same co rfl co.fr.live (h.reach_df R') rfl rfl rfl rfl, CurAt.same cur rfl⟩

/-- A conditional jump not taken. -/
theorem bd_jn {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {c : Cc} {d : Val}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (pc : u.rip = pcOf dv e.link j)
    (holds : c.eval u.flags = false) :
    Bd e m a {u with rip := pcOf dv e.link (j + len)} (n + 1) st := by
  obtain ⟨R, co, cur⟩ := b
  have p := jcc_fall_piece (m := m) (a := a) j c d len ok u pc co.fr.live co.fr.text holds
    (by rw [co.fr.rsp]; exact h.dsp)
  have R' := R.append p
  exact ⟨R', Core.same co rfl co.fr.live (h.reach_df R') rfl rfl rfl rfl, CurAt.same cur rfl⟩

/-- An unconditional jump. -/
theorem bd_jmp {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d : Val}
    (ok : listed dv j [⟨.jmp (.rel d), len⟩] = true) (pc : u.rip = pcOf dv e.link j) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T)) :
    Bd e m a {u with rip := pcOf dv e.link T} (n + 1) st := by
  obtain ⟨R, co, cur⟩ := b
  have p := jmp_piece (m := m) (a := a) j d len ok T hT target u pc co.fr.live co.fr.text
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  have R' := R.append p
  exact ⟨R', Core.same co rfl co.fr.live (h.reach_df R') rfl rfl rfl rfl, CurAt.same cur rfl⟩

end Setup

end Ssz.X86_64.ssz_decode_value
