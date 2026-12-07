import SszProofs.X86_64.ssz_decode_value.PathB10

/-! Group (b) on x86-64: `BitList` helpers and the tail 817 to 837.

- `hstk_cur`, `loc_keep`: locals after a cursor store or a store off the stack.
- `bd_addRI`, `bsrD_val`, `shr3_nv`: instruction form and values.
- `Setup.bs_tail`: 817 `mov 0x50(%rsp), %rax` to 837: `cursor.next := c + ROUND8 data`, label 288. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem addRI_step' (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a + imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.regs.get a) imm s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.addResult, and_mask_q]

end

theorem shr3_nv {x : Nat} (hx : x < 2 ^ 64) : nv x >>> 3 = nv (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem bsrD_val {x : Nat} (h1 : x ≠ 0) (h2 : x < 256) :
    Value.trunc .d (BitVec.ofNat 64 (Value.bitScanReverse .d (Value.trunc .d (nv x)))) = nv (Nat.log2 x) ∧
    Value.isZero .d (Value.trunc .d (nv x)) = false := by
  have tr : Value.trunc .d (nv x) = nv x := nv_andD (by omega)
  have hv : (nv x).toNat = x := toNat_ofNat_lt (by omega)
  have hl : Nat.log2 x < 32 := (Nat.log2_lt h1).mpr (by omega)
  have bi : Value.bitScanReverse .d (nv x) = Nat.log2 x := by
    simp only [Value.bitScanReverse, Value.clz, tr]
    rw [show Size.d.bits = 32 from rfl, clzN_eq (nv x) 32 (by rw [hv]; omega) (by rw [hv]; exact h1), hv]
    omega
  refine ⟨?_, ?_⟩
  · rw [tr, bi]
    exact nv_andD (by omega)
  · simp only [Value.isZero, beq_eq_false_iff_ne]
    intro c0
    rw [Value.trunc_trunc] at c0
    exact h1 (nv_inj' (by omega) (by omega) ((tr.symm.trans c0).trans (by rfl : (0#64) = nv 0)))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem hstk_cur {u v : Cpu} {A : Nat} (hA : A = a.cursor ∨ A = a.cursor + 8) {w : Val}
    (hm : v.mem = u.mem.writeSize .q (nv A) w) : ∀ q, stack e q → v.mem.read q = u.mem.read q := by
  intro q hq
  have cf := h.cursor_fits
  rw [hm]
  apply store_nat_outside _ _ (by omega)
  have := h.off_cursor q hq
  rcases hA with rfl | rfl <;> omega

theorem loc_keep {u v : Cpu} (hstk : ∀ q, stack e q → v.mem.read q = u.mem.read q) (c : Nat) (hc : c + 8 ≤ 168) :
    v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)) := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  apply load_congr
  intro k hk
  apply hstk
  have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
  rw [this]
  exact h.stack_nat _ (by omega) (by omega)

/-- `add r64, imm`. -/
theorem bd_addRI {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d : GPR} {imm : Val}
    (hd : Wr d) (ok : listed dv j [⟨.bin .add .q (.reg d) (.imm imm), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get d = u.regs.get d + imm ∧ (∀ g, g ≠ d → v.regs.get g = u.regs.get g) := by
  have st1 := addRI_step' u b.core.fr.live d imm len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .add .q (.reg d) (.imm imm), len⟩ u = _ from accessOf_binRegImm u len .add .q d imm]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ d := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

set_option maxHeartbeats 4000000 in
/-- 817 to 837: `cursor.next := c + ROUND8 data`, then to label 288. -/
theorem bs_tail {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {u : Cpu} {n : Nat}
    {s4 : DState} (b : Bd e m a u n s4) (pc : u.rip = pcOf dv e.link 817) {c data : Nat}
    (r8 : u.regs.get .r8 = nv c) (l50 : u.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data)
    (hdata : data < 2 ^ 57) (hnx : c + roundUp8 data < 2 ^ 64) (hnb : n ≤ 2 ^ 60)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok {s4 with next := c + roundUp8 data})) : Fin SB e m a := by
  have hle := le_rnd8 data
  -- 817: rax := 0x50(%rsp)
  obtain ⟨v1, b1, r1, m1, x1, g1, _⟩ := h.bd_ld b (j := 817) (len := 5) (dst := .rax) (base := .rsp)
    (disp := 0x50#64) (by decide) i817_l pc (h.local_safe b.core 0x50 (by omega))
  have x1' : v1.regs.get .rax = nv data := by rw [x1, h.ld_local b.core 0x50, l50]
  -- 822: rax += 7; 826: and $-8; 830: rax += r8
  obtain ⟨v2, b2, r2, m2, x2, g2⟩ := h.bd_addRI b1 (j := 822) (len := 4) (d := .rax) (imm := 7#64) (by decide) i822_l r1
  have x2' : v2.regs.get .rax = nv (data + 7) := by rw [x2, x1', nv_add]; rfl
  obtain ⟨v3, b3, r3, m3, x3, g3⟩ := h.bd_andRI b2 (j := 826) (len := 4) (d := .rax) (imm := 0xfffffffffffffff8#64)
    (by decide) i826_l r2
  have x3' : v3.regs.get .rax = nv (roundUp8 data) := by rw [x3, x2']; exact rnd8 (by omega)
  obtain ⟨v4, b4, r4, m4, x4, g4⟩ := h.bd_addRR b3 (j := 830) (len := 3) (d := .rax) (r := .r8) (by decide) i830_l r3
  have x4' : v4.regs.get .rax = nv (c + roundUp8 data) := by
    rw [x4, x3', g3 _ (by decide), g2 _ (by decide), g1 _ (by decide), r8, Nat.add_comm, nv_addm (by omega)]
  -- 833: cursor.next := rax; 837: jmp 1994
  obtain ⟨v5, b5, r5, m5, g5⟩ := h.bd_stNext b4 (j := 833) (len := 4) (src := .rax) i833_l r4 hnx x4'
  have b6 := h.bd_jmp b5 (j := 837) (len := 5) (d := 0x480#64) i837_l r5 1994 (by decide)
    (by rw [offset_eq]; rfl)
  exact j1967 _ _ _ b6.reach (by omega) b6.core rfl hstep b6.cur

end Setup

end Ssz.X86_64.ssz_decode_value
