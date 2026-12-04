import SszProofs.RISCV64.ssz_decode_value.Paths
import SszProofs.Reference.CallSiteDecodeFacts
import SszProofs.Reference.DecodeEntry2Top

/-! Group E, tools: the facts of a call at label 50 (its node is a `Vector` or a `List`,
its element node is a node of the descriptor), the node and cursor words as loads, the
`divu` and `remu` instructions, and the refusal blocks (`li a0, c; j 0x18fe`). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Two instructions -/

section
variable {base : Addr} {m0 : Memory} {N : Nat} {R : Regs} {M : Memory → Prop}

theorem divu {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.divu dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : Ssz.RISCV64.divuValue vx vy = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  ssz_encode_value.E.pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (Ssz.RISCV64.divuValue (s.reg x) (s.reg y)) = _
    rw [hs x vx hx, hs y vy hy, he]

theorem remu {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.remu dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : Ssz.RISCV64.remuValue vx vy = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  ssz_encode_value.E.pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (Ssz.RISCV64.remuValue (s.reg x) (s.reg y)) = _
    rw [hs x vx hx, hs y vy hy, he]

end

theorem divu_ofN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hy0 : y ≠ 0) :
    Ssz.RISCV64.divuValue (ofN x) (ofN y) = ofN (x / y) := by
  unfold Ssz.RISCV64.divuValue
  split
  · rename_i h; exact absurd h (ofN_ne_of hy (by decide) hy0)
  · rw [toNat_ofN_small hx, toNat_ofN_small hy]

theorem remu_ofN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hy0 : y ≠ 0) :
    Ssz.RISCV64.remuValue (ofN x) (ofN y) = ofN (x % y) := by
  unfold Ssz.RISCV64.remuValue
  split
  · rename_i h; exact absurd h (ofN_ne_of hy (by decide) hy0)
  · rw [toNat_ofN_small hx, toNat_ofN_small hy]

/-! ## The call at label 50 -/

/-- The element node of the call's node. -/
abbrev en (C : Call) : TypeNode := nodeRec (D C.m C.a) (nd C).element

/-- The element node's record address (`s8` after `NODE`). -/
def eAddr (C : Call) : Nat := (D C.m C.a).nodeAddr (nd C).element

/-- The view at label 50 after `NODE` (from 0x164e): s2 node, s4 the `PartRef` address,
s5 the offset base, s6 kind, s7 scope, s8 the element node. -/
def VE (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C))])

/-- The memory of the group before its first store. -/
def ME (C : Call) (mem : Memory) : Prop := Frm C mem ∧ Cur C (stA C) mem

section
variable {C : Call} (g : Good C)
include g

theorem Good.partAtE (h : Is30 C) :
    Ssz.Proofs.Reference.CallSite.DecodeRel.PartAt (D C.m C.a) (nodeIndex C.m C.a) (slotRef C.m C.a) (st0 C)
      (rA C) (bA C) (stA C) := by
  unfold rA bA stA
  rcases h with ⟨hp, hs⟩ | ⟨hp, hk⟩
  · right
    have hp' : ¬(sl C).form ≠ formPlace := fun h => h hp
    rw [if_neg hp', if_neg hp', if_neg hp']
    exact ⟨hp, hs, rfl, rfl, rfl⟩
  · left
    rw [if_pos hp, if_pos hp, if_pos hp]
    exact ⟨hp, hk, rfl, rfl, rfl⟩

theorem Good.allValidE : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) :=
  (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []).2.1

/-- The node at label 50 is a `Vector` or a `List`. -/
theorem Good.seqKindE (h : Is30 C) (k1 : (nd C).kind ≠ kindContainer) (k2 : (nd C).kind ≠ kindByteList)
    (k3 : (nd C).kind ≠ kindBitList) : (nd C).kind = kindVector ∨ (nd C).kind = kindList := by
  obtain ⟨hco, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []
  have hco' : Ssz.Proofs.Reference.DecodeEntry2.CallOk (D C.m C.a) (endAddr C.m C.a) (pos C.m C.a)
      (childFuel (D C.m C.a) + 1) (nodeIndex C.m C.a) (slotRef C.m C.a) (scope C.m C.a) (st0 C) := hco
  exact Ssz.Proofs.Reference.CallSite.DecodeRel.part_seq hN hco' ((Good.partAtE g) h) k1 k2 k3

theorem Good.elemLtE (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    (nd C).element < (D C.m C.a).nodesCount :=
  (Ssz.Proofs.Reference.DecodeEntry2.elem_order (Good.allValidE g)
    (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2) hs).2

/-- The walk at label 30 for a list or vector is `decElems`. -/
theorem decPart_elems (k1 : (nd C).kind ≠ kindContainer) (k2 : (nd C).kind ≠ kindByteList)
    (k3 : (nd C).kind ≠ kindBitList) :
    decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (stA C) =
    decElems (D C.m C.a) C.m (childOf C) (nd C) (rA C) (bA C) (scope C.m C.a) (endAddr C.m C.a) (stA C) :=
  Ssz.Proofs.Reference.CallSite.DecodeRel.part_elems _ k1 k2 k3

/-! ## Loads of read-only words -/

/-- A load of a word the call only reads. -/
theorem ldRO {N k : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm vb q val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : R b = some vb) (hq : vb + imm = q) (ro : RO8 C q)
    (al : q.toNat % 8 = 0) (rv : C.e.cpu.mem.read64 q = val) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + k) (Function.update R dst (some val)) M 1 := by
  subst hq
  exact RunC.f2 (ssz_encode_value.E.ld listed hN even hd0 hb al (g.roR ro)
    (fun mem h => (g.roKeep64 (hM mem h) ro).trans rv)) (g.roQ ro)

/-- Node record `j`, word `k`. -/
theorem nodeWord {j : Nat} (hj : j < (D C.m C.a).nodesCount) {k : Nat} (hk : k + 8 ≤ 72) :
    C.e.cpu.mem.read64 (ofN ((D C.m C.a).nodeAddr j) + ofN k) = ofN (u64At C.m ((D C.m C.a).nodeAddr j + k)) := by
  rw [← BitVec.ofNat_add, g.word]

/-- A load of node record `j`, word `k` (`k` a literal multiple of 8). -/
theorem ldNode {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {j k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hj : j < (D C.m C.a).nodesCount)
    (hb : R b = some (ofN ((D C.m C.a).nodeAddr j))) (himm : imm = ofN k) (hk : k + 8 ≤ 72) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst (some (ofN (u64At C.m ((D C.m C.a).nodeAddr j + k))))) M 1 :=
  ldRO g listed hN even hd0 hb (by rw [himm]) (g.nodeRO hj hk) (g.nodeAl hj hk h8) (nodeWord g hj hk) hM

/-- A load of the call's own node record, word `k`. -/
theorem ldArg {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (ofN C.a.node)) (himm : imm = ofN k) (hk : k + 8 ≤ 72) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst
      (some (ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + k))))) M 1 := by
  have e := g.node_eq.1
  have hb' : R b = some (ofN ((D C.m C.a).nodeAddr (nodeIndex C.m C.a))) := by rw [← e]; exact hb
  exact ldNode g listed hN even hd0 g.node_eq.2 hb' himm hk h8 hM

/-- A load of `Ctx` word `k`. -/
theorem ldCtx {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (ofN C.a.ctx)) (himm : imm = ofN k) (hk : k + 8 ≤ 64) (h8 : k % 8 = 0)
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + kw) (Function.update R dst (some (ofN (u64At C.m (C.a.ctx + k))))) M 1 :=
  ldRO g listed hN even hd0 hb (by rw [himm]) (g.ctxRO hk) (g.ctxAl hk h8) (by rw [← BitVec.ofNat_add, g.word]) hM

/-- A load of cursor word `k` (0 `pos`, 8 `next`), from `Cur`. -/
theorem ldCur {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat} {val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (cur C)) (himm : imm = ofN k) (hk : k + 8 ≤ 16) (h8 : k % 8 = 0)
    (rv : ∀ mem, M mem → mem.read64 (cur C + ofN k) = val) :
    RunC C N R M (N + kw) (Function.update R dst (some val)) M 1 := by
  subst himm
  have q := g.qCur hk false
  simp only [Bool.false_eq_true, if_false] at q
  exact RunC.f2 (ssz_encode_value.E.ld listed hN even hd0 hb (g.curAl hk h8) (g.curR hk) rv) q

/-! ## Words of the reference -/

omit g in
theorem ctxNodes_eq (g : Good C) : ctxNodes C.m C.a.ctx = C.a.desc + (D C.m C.a).nodesOffset := by
  obtain ⟨⟨-, -, -, hn, -⟩, -⟩ := g.ent
  exact hn

omit g in
theorem ctxEnd_eq (C : Call) : u64At C.m (C.a.ctx + 24) = endAddr C.m C.a := rfl

omit g in
theorem ctxWrite_eq (C : Call) : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := rfl

omit g in
theorem nodeWords (C : Call) (j : Nat) :
    u64At C.m ((D C.m C.a).nodeAddr j + 8) = (nodeRec (D C.m C.a) j).length ∧
    u64At C.m ((D C.m C.a).nodeAddr j + 16) = (nodeRec (D C.m C.a) j).element ∧
    u64At C.m ((D C.m C.a).nodeAddr j + 24) = (nodeRec (D C.m C.a) j).sszSize ∧
    u64At C.m ((D C.m C.a).nodeAddr j + 32) = (nodeRec (D C.m C.a) j).memSize :=
  ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## Refusals -/

/-- A refusal block `li a0, c; j 0x18fe` at `L` (or `li a0, c` falling through at 0x18fc). -/
theorem refuse {C : Call} {L : Nat} {R : Regs} {M : Memory → Prop} {c : Nat} {imm : Addr}
    (l1 : localAt L = some (.base (.scalar ⟨.addi 10 0 (ofN c), 2⟩)))
    (l2 : localAt (L + 2) = some (.base (.scalar ⟨.jump imm, 2⟩))) (hL : L + 4 ≤ imageSpan) (ev : L % 2 = 0)
    (ht : ofN (L + 2) + imm = ofN 0x18fe)
    (hR : ∀ x v, MerkleRec.regsOf (keep C) x = some v → R x = some v) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C L R M 0x18fe (viewErr C c) (Frm C) 2 := by
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := R) (M := M) l1 (by omega) ev (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.jump l2 (by omega) (by omega) ht))
  refine S2.mono (fun _ _ h => h) (fun _ h => h) ?_ hM
  intro x v hx
  unfold viewErr at hx
  by_cases e : x = 10
  · subst e
    have e10 : MerkleRec.regsOf (keep C ++ [(10, ofN c)]) 10 = some (ofN c) := rfl
    rw [e10] at hx; cases hx; simp
  · rw [Function.update_of_ne e]
    apply hR x v
    unfold MerkleRec.regsOf at hx ⊢
    rw [List.lookup_append] at hx
    cases h : (keep C).lookup x.toNat with
    | some w => rw [h] at hx; simpa using hx
    | none =>
      rw [h] at hx
      simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at hx
      exfalso
      have : (x.toNat == 10) = false := by
        cases hh : (x.toNat == 10)
        · rfl
        · exfalso; apply e; apply BitVec.eq_of_toNat_eq; simpa using hh
      rw [this] at hx; simp at hx

end Ssz.RISCV64.ssz_decode_value.PathE
