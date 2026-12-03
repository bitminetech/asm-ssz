import SszProofs.RISCV64.ssz_decode_value.PathF5
import SszProofs.RISCV64.ssz_decode_value.SelfCall

/-! Group F, pass 1, a fixed field `k` (0x7c0 → 0x7f0 → 0x80c, `DE_CHILD`, 0x826 → 0x7c0, or
the child's refusal at 0xc6e): the field decodes in place at `v + mem_offset`, offsets from
`v`, scope its `ssz_size`.

- `KidFit` (hypothesis): the numbers of a child call lie below 2^64.
- `fieldsAt40`, `locW_frame`, `callView_keep`.
- `iter41F`: the loop state after `k + 1` fields gives the one after `k`.
-/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.MerkleRec (addZ)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err DecCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **Hypothesis** (reference): the numbers of a child call lie below 2^64. -/
def KidFit : Prop := ∀ C, Good C → ∀ j t sc st, KidF C j t sc st →
  (t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) ∧ (st.pos < 2 ^ 64 ∧ st.next < 2 ^ 64)

/-- The budget of one fixed field of pass 1 (or one body of label 49). -/
def callBudF (C : Call) : Nat := 40 + stepsFor (rank C.m C.a - 1)

theorem fieldsAt40 {C : Call} (h40 : Is40 C) :
    FieldsAt (D C.m C.a) (nodeIndex C.m C.a) (sl C) (st0 C) (sl C).p (stA C) := by
  refine ⟨h40.kind, rfl, ?_⟩
  unfold stA
  rcases h40 with ⟨hp, hs, _⟩ | ⟨hp, _⟩
  · exact Or.inr ⟨hp, hs, by rw [if_neg (fun h => h hp)]⟩
  · exact Or.inl ⟨hp, by rw [if_pos hp]⟩

theorem locW_frame {C : Call} {l : List (Nat × Addr)} (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192) : FrameProp C (LocW C l) := by
  intro m1 m2 h H jv hj
  rw [← H jv hj]
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by have := hl jv hj; omega)

theorem callView_keep {R : Regs} {c : Nat} {x : Reg} (h : KeepR x) (h10 : x ≠ 10) : callView R c x = R x := by
  unfold callView; rw [if_neg h10, if_pos h]

end Ssz.RISCV64.ssz_decode_value
