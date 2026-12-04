import SszProofs.RISCV64.ssz_decode_value.PathE1
import SszProofs.RISCV64.ssz_decode_value.SelfCallDefs

/-! Group E: outcome tools, the refusal blocks of the group, the numbers of the call, and
the run 0x624 → 0x9c6 (labels 30, 31, 33 not taken; label 50: `NODE s8` and the element's
`ssz_size` in t1). -/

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

/-! ## Outcomes -/

section
variable {C : Call}

theorem out_err {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k c : Nat}
    (hv : v = .error c) (hc : c < 2 ^ 64) (h : RunC C N R M 0xc6e (viewErr C c) (Frm C) k) :
    Outcome C N R M v k := by
  subst hv
  refine ⟨fun st h' => (by cases h'), fun c' h' => ?_⟩
  cases h'; exact ⟨hc, h⟩

theorem out_ok {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k : Nat} {st : DState}
    (hv : v = .ok st) (h : RunC C N R M 0xc12 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) :
    Outcome C N R M v k := by
  subst hv
  refine ⟨fun st' h' => ?_, fun c h' => (by cases h')⟩
  cases h'; exact h

theorem _root_.Ssz.RISCV64.ssz_decode_value.Outcome.preE {N N1 : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k1 k2 : Nat}
    (h1 : RunC C N R M N1 R1 M1 k1) (h2 : Outcome C N1 R1 M1 v k2) : Outcome C N R M v (k1 + k2) :=
  ⟨fun st h => h1.trans (h2.1 st h), fun c h => ⟨(h2.2 c h).1, h1.trans (h2.2 c h).2⟩⟩

theorem _root_.Ssz.RISCV64.ssz_decode_value.Outcome.leE {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k k' : Nat}
    (h : Outcome C N R M v k) (hk : k ≤ k') : Outcome C N R M v k' :=
  ⟨fun st e => (h.1 st e).le hk, fun c e => ⟨(h.2 c e).1, (h.2 c e).2.le hk⟩⟩

theorem _root_.Ssz.RISCV64.ssz_decode_value.Outcome.monoE {N : Nat} {R R1 : Regs} {M M1 : Memory → Prop} {v : Except Nat DState} {k : Nat}
    (h : Outcome C N R1 M1 v k) (hR : ∀ x v, R1 x = some v → R x = some v) (hM : ∀ mem, M mem → M1 mem) :
    Outcome C N R M v k :=
  ⟨fun st e => (h.1 st e).mono hR hM (fun _ _ h => h) (fun _ h => h),
    fun c e => ⟨(h.2 c e).1, (h.2 c e).2.mono hR hM (fun _ _ h => h) (fun _ h => h)⟩⟩

theorem _root_.Ssz.RISCV64.ssz_decode_value.OutcomeP.preE {N N1 : Nat} {R R1 : Regs} {M M1 : Memory → Prop}
    {v : Except Nat DState} {k1 k2 : Nat}
    (h1 : RunC C N R M N1 R1 M1 k1) (h2 : OutcomeP C N1 R1 M1 v k2) : OutcomeP C N R M v (k1 + k2) :=
  ⟨fun st h => (RunP.ofC h1).trans (h2.1 st h), fun c h => ⟨(h2.2 c h).1, (RunP.ofC h1).trans (h2.2 c h).2⟩⟩

theorem _root_.Ssz.RISCV64.ssz_decode_value.OutcomeP.leE {N : Nat} {R : Regs} {M : Memory → Prop}
    {v : Except Nat DState} {k k' : Nat}
    (h : OutcomeP C N R M v k) (hk : k ≤ k') : OutcomeP C N R M v k' :=
  ⟨fun st e => (h.1 st e).le hk, fun c e => ⟨(h.2 c e).1, (h.2 c e).2.le hk⟩⟩

theorem _root_.Ssz.RISCV64.ssz_decode_value.OutcomeP.monoE {N : Nat} {R R1 : Regs} {M M1 : Memory → Prop}
    {v : Except Nat DState} {k : Nat}
    (h : OutcomeP C N R1 M1 v k) (hR : ∀ x v, R1 x = some v → R x = some v) (hM : ∀ mem, M mem → M1 mem) :
    OutcomeP C N R M v k :=
  ⟨fun st e => (h.1 st e).mono hR hM (fun _ _ h => h) (fun _ h => h),
    fun c e => ⟨(h.2 c e).1, (h.2 c e).2.mono hR hM (fun _ _ h => h) (fun _ h => h)⟩⟩

/-- The registers every view keeps. -/
def KP (C : Call) (R : Regs) : Prop := ∀ x v, MerkleRec.regsOf (keep C) x = some v → R x = some v

theorem KP.upd {R : Regs} (h : KP C R) {d : Reg} (hd : MerkleRec.regsOf (keep C) d = none) (w : Addr) :
    KP C (Function.update R d (some w)) := by
  intro x v hx
  by_cases e : x = d
  · subst e; rw [hd] at hx; cases hx
  · rw [Function.update_of_ne e]; exact h x v hx

end

/-! ## The refusal blocks -/

section
variable {C : Call} {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem)
include hR hM

theorem r202 : RunC C 0xc38 R M 0xc6e (viewErr C Status.TRUNCATED) (Frm C) 2 :=
  refuse (c := Status.TRUNCATED) at_738 at_73a (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r205 : RunC C 0xc44 R M 0xc6e (viewErr C Status.LIMIT) (Frm C) 2 :=
  refuse (c := Status.LIMIT) at_744 at_746 (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r209 : RunC C 0xc54 R M 0xc6e (viewErr C Status.SCOPE_UNDIVIDED) (Frm C) 2 :=
  refuse (c := Status.SCOPE_UNDIVIDED) at_754 at_756 (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r210 : RunC C 0xc58 R M 0xc6e (viewErr C Status.SCOPE_TOO_SMALL) (Frm C) 2 :=
  refuse (c := Status.SCOPE_TOO_SMALL) at_758 at_75a (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r211 : RunC C 0xc5c R M 0xc6e (viewErr C Status.FIRST_OFFSET) (Frm C) 2 :=
  refuse (c := Status.FIRST_OFFSET) at_75c at_75e (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r212 : RunC C 0xc60 R M 0xc6e (viewErr C Status.OFFSET_BELOW_TABLE) (Frm C) 2 :=
  refuse (c := Status.OFFSET_BELOW_TABLE) at_760 at_762 (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r213 : RunC C 0xc64 R M 0xc6e (viewErr C Status.OFFSET_UNALIGNED) (Frm C) 2 :=
  refuse (c := Status.OFFSET_UNALIGNED) at_764 at_766 (by have := span_ge; omega) (by decide) (by decide) hR hM
theorem r214 : RunC C 0xc68 R M 0xc6e (viewErr C Status.OFFSET_PAST_SCOPE) (Frm C) 2 :=
  refuse (c := Status.OFFSET_PAST_SCOPE) at_768 at_76a (by have := span_ge; omega) (by decide) (by decide) hR hM

/-- 215 falls through to 280. -/
theorem r215 : RunC C 0xc6c R M 0xc6e (viewErr C Status.OFFSET_UNORDERED) (Frm C) 1 := by
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := R) (M := M) at_76c (by have := span_ge; omega)
    (by decide) (by decide))
  refine S1.mono (fun _ _ h => h) (fun _ h => h) ?_ hM
  intro x v hx
  unfold viewErr at hx
  by_cases e : x = 10
  · subst e
    have e10 : MerkleRec.regsOf (keep C ++ [(10, ofN Status.OFFSET_UNORDERED)]) 10 =
        some (ofN Status.OFFSET_UNORDERED) := rfl
    rw [e10] at hx; cases hx; simp; rfl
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

end

/-! ## The numbers of the call -/

section
variable {C : Call} (g : Good C)
include g

theorem Good.kLgeE : 1000 ≤ kL C := by
  unfold kL bodyBudget stepBound stepsFor
  have : 2 ^ 72 ≤ 2 ^ (72 * (rank C.m C.a + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem Good.nodeOfEqE : nodeOf C.m C.a = nd C := by
  unfold nodeOf nd
  rw [Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2]; rfl

/-- A value at label 30 has variable size. -/
theorem Good.size0E (h : Is30 C) : (nd C).sszSize = 0 := by
  rcases h with ⟨_, hs⟩ | ⟨hp, _⟩
  · exact hs
  · obtain ⟨-, -, -, -, -, -, -, -, hf, -⟩ := g.ent
    have e : ((D C.m C.a).node? (nodeIndex C.m C.a)).getD default = nd C := (Good.nodeOfEqE g)
    rcases hf with h | ⟨hs, _⟩
    · exact absurd h hp
    · rw [← e]; exact hs

theorem Good.scopeLtE (h : Is30 C) : scope C.m C.a < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := g.ent
  have e : ((D C.m C.a).node? (nodeIndex C.m C.a)).getD default = nd C := (Good.nodeOfEqE g)
  rcases hs with h1 | h1
  · exact h1
  · rw [h1, e, (Good.size0E g) h]; decide

theorem Good.boundsE : (∀ j k, (D C.m C.a).node? j = some k → k.sszSize < 2 ^ 62) ∧
    (∀ j k, (D C.m C.a).node? j = some k → k.kind = kindVector → k.length < 2 ^ 62) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := g.ent
  obtain ⟨h1, h2, -⟩ := (nodeBounds_iff C.m C.a).mp hb
  exact ⟨h1, h2⟩

theorem Good.noEmptyE : (D C.m C.a).NoEmptyVector :=
  (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []).2.2.1

theorem Good.vecLenE (hv : (nd C).kind = kindVector) : 0 < (nd C).length ∧ (nd C).length < 2 ^ 62 := by
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2
  exact ⟨Nat.pos_of_ne_zero ((Good.noEmptyE g) _ g.node_eq.2 _ hn hv), (Good.boundsE g).2 _ _ hn hv⟩

theorem Good.eszLtE (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) : (en C).sszSize < 2 ^ 62 :=
  (Good.boundsE g).1 _ _ (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt ((Good.elemLtE g) hs))

theorem Good.eAddrFitE (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    (nd C).element * 72 < 2 ^ 64 ∧ eAddr C < 2 ^ 64 ∧
      (nd C).element * 72 + (C.a.desc + (D C.m C.a).nodesOffset) = eAddr C := by
  have hl := (Good.elemLtE g) hs
  obtain ⟨_, hf, _, _, hnf, _, hff⟩ := g.desc
  unfold eAddr; rw [nodeAddr_eq]
  omega

omit g in
theorem stA_pos (C : Call) : (stA C).pos = pos C.m C.a := by
  unfold stA; split <;> rfl

theorem Good.posLtE : pos C.m C.a < 2 ^ 63 ∨ pos C.m C.a = 2 ^ 63 := by
  have := (Good.encFitE g); omega

end

/-! ## 0x624 → 0x9c6 -/

/-- The view at 0x9c6: label 50 after `NODE` and `ld t1, ssz_size(s8)`. -/
def V50 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (6, ofN (en C).sszSize)])

section
variable {C : Call} (g : Good C)
include g

theorem pre50 (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    RunC C 0x624 (V30 C) (ME C) 0x9c6 (V50 C) (ME C) 12 := by
  have sp := span_ge
  have k9 : (nd C).kind ≠ 9 := by rcases hs with h | h <;> rw [h] <;> decide
  have k4 : (nd C).kind ≠ 4 := by rcases hs with h | h <;> rw [h] <;> decide
  have k6 : (nd C).kind ≠ 6 := by rcases hs with h | h <;> rw [h] <;> decide
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := V30 C) (M := ME C) (imm := ofN 9) at_124 (by omega)
    (by decide) (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.brT (T := 0x660) at_126 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k9) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 4) at_160 (by omega) (by decide) (by decide)))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.brT (T := 0x6cc) at_162 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k4) (by decide)))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 6) at_1cc (by omega) (by decide) (by decide)))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x9b0) at_1ce (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k6) (by decide)))
  have S7 := RunC.snoc S6 (ldArg g (k := 16) at_4b0 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have S8 := RunC.snoc S7 (ldCtx g (k := 0) at_4b4 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have S9 := RunC.snoc S8 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 0x48) at_4b8 (by omega) (by decide)
    (by decide)))
  obtain ⟨f1, f2, f3⟩ := (Good.eAddrFitE g) hs
  have el : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 16) = (nd C).element := (nodeWords C _).2.1
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((nd C).element * 72)) at_4bc (by omega)
    (by decide) (by decide) rfl rfl (by rw [el]; apply congrArg; rw [toNat_ofN_small (by omega)]; rfl)))
  have cn : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := ctxNodes_eq g
  have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.add (val := ofN (eAddr C)) at_4c0 (by omega)
    (by decide) (by decide) rfl rfl (by rw [cn, ← BitVec.ofNat_add, f3])))
  have S12 := RunC.snoc S11 (ldNode g (j := (nd C).element) (k := 24) at_4c2 (by omega) (by decide) (by decide)
    ((Good.elemLtE g) hs) rfl rfl (by decide) (by decide) hM)
  refine S12.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V50 keep
  wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
