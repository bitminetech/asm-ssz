import SszProofs.RISCV64.ssz_decode_value.PathC5
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! Group C for two calls (public trace), part 1: the blocks of label 20 as single-call runs with
explicit access lists (`extract_lists`).

- `c20Scope_u`: the scope check, refusal 201 (3 instructions).
- `c20Pre_u`: the scope check passes, `NODE s8`, `s9 := length`, `s10 := p` (8).
- `c20Exit_u`: every entry done, `beqz s9` to 288 (1).
- `c20Pre1_u`: the start of one entry, 0x163c to the `jal` at 0x1656: `ld`, the four slot stores,
  the argument registers (11).
- `c20Bnez_u`: `bnez a0` after the call, taken (1).
- `c20Next_u`: `bnez a0` not taken, `s10 += mem_size`, `s9 -= 1`, `j 0x163c` (5).

`vCall C k` and `mCall C st k` are the view and the memory at the `jal`. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `RunC` written out (the tool `extract_lists` does not unfold a definition). -/
macro "RunCG " C:term:max N:term:max R:term:max M:term:max N':term:max R':term:max M':term:max k:term:max :
    term =>
  `(∃ A n cs, n ≤ $k ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q $C x) ∧
    Run ($C).e.base ($C).e.cpu.mem $N $R $M $N' $R' $M' A n cs)

/-- The view at the `jal` of entry `k` (0x1656): the loop view with the child's arguments set. -/
def vCall (C : Call) (k : Nat) : Regs :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (VLc C k) 0 (some 0)) 22 (some (ofN (nodeRec (D C.m C.a) (nd C).element).sszSize))) 17 (some 0))
    11 (some (ofN (eAddr C)))) 10 (some (ofN C.a.ctx))) 12 (some (sp1 C))) 13 (some (cur C))

/-- The memory at the `jal` of entry `k`: the child slot is in the frame locals. -/
def mCall (C : Call) (st : DState) (k : Nat) : Memory → Prop := fun mem =>
  Frm C mem ∧ CurF C st mem ∧
    LocW C [(24, ofN (en C).sszSize), (16, 0), (8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem

section
variable {C : Call} (g : Good C)
include g

/-! The loads of the single-call pieces (`PathE.ldRO` and its users) end in `subst`, a cast that
`extract_lists` cannot see through. These copies keep the same statements with the casts inside
proofs only. -/

theorem ldROx {N k : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm vb q val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : R b = some vb) (hq : vb + imm = q) (ro : RO8 C q)
    (al : q.toNat % 8 = 0) (rv : C.e.cpu.mem.read64 q = val) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + k) (Function.update R dst (some val)) M 1 :=
  RunC.f2 (ssz_encode_value.E.ld listed hN even hd0 hb (by rw [hq]; exact al) (g.roR (by rw [hq]; exact ro))
    (fun mem h => by rw [hq]; exact (g.roKeep64 (hM mem h) ro).trans rv)) (g.roQ (by rw [hq]; exact ro))

theorem ldNodeX {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {j k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hj : j < (D C.m C.a).nodesCount)
    (hb : R b = some (ofN ((D C.m C.a).nodeAddr j))) (himm : imm = ofN k) (hk : k + 8 ≤ 72) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst (some (ofN (u64At C.m ((D C.m C.a).nodeAddr j + k))))) M 1 :=
  ldROx g listed hN even hd0 hb (by rw [himm]) (g.nodeRO hj hk) (g.nodeAl hj hk h8) (PathE.nodeWord g hj hk) hM

theorem ldArgX {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (ofN C.a.node)) (himm : imm = ofN k) (hk : k + 8 ≤ 72) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst
      (some (ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + k))))) M 1 :=
  ldNodeX g listed hN even hd0 g.node_eq.2 (by rw [← g.node_eq.1]; exact hb) himm hk h8 hM

theorem ldCtxX {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (ofN C.a.ctx)) (himm : imm = ofN k) (hk : k + 8 ≤ 64) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst (some (ofN (u64At C.m (C.a.ctx + k))))) M 1 :=
  ldROx g listed hN even hd0 hb (by rw [himm]) (g.ctxRO hk) (g.ctxAl hk h8) (by rw [← BitVec.ofNat_add, g.word]) hM

theorem c20Scope_u (cf : CF C) (h : scope C.m C.a ≠ (nd C).sszSize) :
    RunCG C 0x1620 (V20 C) (MLc C (st0 C)) 0x1cbe (viewErr C 2) (Frm C) 3 := g.c20Scope cf h

theorem c20Pre_u (cf : CF C) (h : scope C.m C.a = (nd C).sszSize) :
    RunCG C 0x1620 (V20 C) (MLc C (st0 C)) 0x163c (VLc C 0) (MLc C (st0 C)) 8 := by
  have hs := span_ge
  have hM : ∀ mem, MLc C (st0 C) mem → Frm C mem := fun _ h => h.1
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := V20 C) (M := MLc C (st0 C)) at_e0 (by omega) (by decide)
    rfl rfl (by rw [tkF_ne cf.sc64 cf.ssz64]; simp [h]))
  have R2 := RunC.snoc R1 (ldArgX g (k := 16) at_e4 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  replace R2 : RunC C _ _ _ _ (Function.update (V20 C) _ (some (ofN (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element))) _ _ := R2
  have R3 := RunC.snoc R2 (ldCtxX g (k := 0) at_e8 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.li at_ec (by omega) (by decide) (by decide)))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.mul (vx := ofN (nd C).element) (vy := 0x48)
    (val := ofN ((nd C).element * 72)) at_f0 (by omega) (by decide) (by decide) rfl rfl
    (by rw [toNat_ofN_small (by have := cf.el64; omega)]; rfl)))
  have hcn := g.ctxNodesC
  have hea : (nd C).element * 72 + u64At C.m (C.a.ctx + 0) = eAddr C := by
    rw [hcn]
    show _ = (D C.m C.a).nodeAddr (nd C).element
    rw [nodeAddr_eq]
    ring
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.add (vx := ofN ((nd C).element * 72))
    (vy := ofN (u64At C.m (C.a.ctx + 0))) (val := ofN (eAddr C)) at_f4 (by omega) (by decide) (by decide) rfl rfl
    (by rw [← BitVec.ofNat_add, hea])))
  have R7 := RunC.snoc R6 (ldArgX g (k := 8) at_f6 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  replace R7 : RunC C _ _ _ _ (Function.update _ _ (some (ofN (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length))) _ _ := R7
  have R8 := RunC.snoc R7 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sl C).p) at_fa (by omega) (by decide)
    (by decide) rfl))
  refine R8.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold VLc
  rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  unfold keep V20
  wkrF

theorem c20Exit_u (st : DState) :
    RunCG C 0x163c (VLc C (nd C).length) (MLc C st) 0x1c62 (viewOk C) (MLc C st) 1 := g.exitRun st

theorem c20Bnez_u {R : Regs} {M : Memory → Prop} {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64)
    (h10 : R 10 = some (ofN x)) : RunCG C 0x165a R M 0x1cbe (Function.update R 0 (some 0)) M 1 :=
  g.bnezT hx0 hx64 h10

theorem c20Next_u {R : Regs} {M : Memory → Prop} (cf : CF C) {k : Nat} (hk : k < (nd C).length)
    (h10 : R 10 = some (ofN 0)) (h24 : R 24 = some (ofN (eAddr C)))
    (h25 : R 25 = some (ofN ((nd C).length - k))) (h26 : R 26 = some (ofN ((sl C).p + k * (en C).memSize)))
    (hM : ∀ mem, M mem → Frm C mem) :
    RunCG C 0x165a R M 0x163c (Function.update (Function.update (Function.update (Function.update R 0 (some 0)) 6
      (some (ofN (en C).memSize))) 26 (some (ofN ((sl C).p + (k + 1) * (en C).memSize)))) 25
      (some (ofN ((nd C).length - (k + 1))))) M 5 := by
  have hs := span_ge
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update R 0 (some 0)) (M := M)
    (vx := ofN 0) (vy := 0) at_11a (by omega) (by decide) (by rw [Function.update_of_ne (by decide)]; exact h10)
    (by rw [Function.update_self]) (by decide)))
  have B2 := RunC.snoc B1 (ldNodeX g (j := (nd C).element) (k := 32) at_11e (by omega) (by decide) (by decide)
    cf.eLt h24 rfl (by decide) (by decide) hM)
  replace B2 : RunC C _ _ _ _ (Function.update _ 6 (some (ofN (en C).memSize))) _ _ := B2
  have e1 : (sl C).p + k * (en C).memSize + (en C).memSize = (sl C).p + (k + 1) * (en C).memSize := by ring
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.add (vx := ofN ((sl C).p + k * (en C).memSize))
    (vy := ofN (en C).memSize) (val := ofN ((sl C).p + (k + 1) * (en C).memSize)) at_122 (by omega) (by decide)
    (by decide) h26 rfl
    (by rw [← BitVec.ofNat_add, e1])))
  have e2 : (nd C).length - k = (nd C).length - (k + 1) + 1 := by omega
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (v := ofN ((nd C).length - k))
    (val := ofN ((nd C).length - (k + 1))) at_124 (by omega) (by decide) (by decide)
    h25
    (by rw [e2, decOne])))
  have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x163c) at_126 (by omega) (by decide) (by decide)))
  exact B5

theorem c20Pre1_u (cf : CF C) {k : Nat} (hk : k < (nd C).length) (st : DState) :
    RunCG C 0x163c (VLc C k) (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [] mem) 0x1656 (vCall C k)
      (mCall C st k) 11 := by
  have hs := span_ge
  have hl64 : (nd C).length - k < 2 ^ 64 := by have := cf.len64; omega
  have R1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (VLc C k) 0 (some 0))
    (M := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [] mem) at_fc (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hl64 (by decide)]; simp only [decide_eq_false_iff_not]; omega)))
  have R2 := RunC.snoc R1 (ldNodeX g (j := (nd C).element) (k := 24) at_100 (by omega) (by decide) (by decide)
    cf.eLt rfl rfl (by decide) (by decide) (fun _ h => h.1))
  replace R2 : RunC C _ _ _ _ (Function.update (Function.update (VLc C k) 0 (some 0)) 22 (some (ofN (nodeRec (D C.m C.a) (nd C).element).sszSize))) _ _ := R2
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [(0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_104 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 0) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 0) (by decide) (by simp) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_106 (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 8) (by decide) (by simp) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.li at_108 (by omega) (by decide) (by decide)))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(16, 0x0), (8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_10a (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 16) (by decide) (by simp) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have R7 := RunC.snoc R6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(24, ofN (en C).sszSize), (16, 0x0), (8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_10c (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 24) (by decide) (by simp) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have R8 := RunC.snoc R7 (RunC.f1 (ssz_encode_value.E.mv at_10e (by omega) (by decide) (by decide) rfl))
  have R9 := RunC.snoc R8 (RunC.f1 (ssz_encode_value.E.mv at_110 (by omega) (by decide) (by decide) rfl))
  have R10 := RunC.snoc R9 (RunC.f1 (ssz_encode_value.E.mv at_112 (by omega) (by decide) (by decide) rfl))
  have R11 := RunC.snoc R10 (RunC.f1 (ssz_encode_value.E.mv at_114 (by omega) (by decide) (by decide) rfl))
  exact R11

end

extract_lists c20Scope_u as c20Scope_acc
extract_lists c20Pre_u as c20Pre_acc
extract_lists c20Exit_u as c20Exit_acc
extract_lists c20Bnez_u as c20Bnez_acc
extract_lists c20Next_u as c20Next_acc
extract_lists c20Pre1_u as c20Pre1_acc

end Ssz.RISCV64.ssz_decode_value
