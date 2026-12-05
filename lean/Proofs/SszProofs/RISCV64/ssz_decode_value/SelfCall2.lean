import SszProofs.RISCV64.ssz_decode_value.PathD0
import SszProofs.RISCV64.ssz_decode_value.PathF1

/-! The self call with the store invariant (`Good.selfCallW`).

A loop with a self call per turn (group C, and loops 52 and 68 of group E) stores the child
slot to the frame before each call; `Good.slotStore` / `CurF.locStore` keep `Cur` only when
the walk's stores lie in writable bytes (`StoresW`, `SIn`). The invariant that survives a
call is the reference's `WalkStoresIn` (every stored byte below 2^64 and in the value
region): `walkStoresIn_call` carries it over an accepted child call. `AfterMW` is `AfterM`
plus `WalkStoresIn` of the walk state after the call. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

/-- `WalkStoresIn` gives `SIn`. -/
theorem sIn_of_walk {C : Call} {st : DState} (h : WalkStoresIn C.m C.a st) : SIn C st :=
  fun hw p x hp => (vr_iff C _).mpr (h hw p x hp).2

/-- `WalkStoresIn` gives `StoresW`. -/
theorem storesW_of_walk {C : Call} {st : DState} (h : WalkStoresIn C.m C.a st) : StoresW C st := by
  intro hw x hx
  cases hl : lastStore st.writes x with
  | none => exact absurd hl hx
  | some y => exact Or.inr ⟨hw, (h hw x y hl).2⟩

/-- An accepted child call keeps `WalkStoresIn` (reference `walkStoresIn_call`). -/
theorem Good.walkCall {C : Call} (g : Good C) {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState}
    (hcall : TopCall C.m C.a j t sc st') (si : WalkStoresIn C.m C.a st') (hok : childOf C j t sc st' = .ok st'') :
    WalkStoresIn C.m C.a st'' :=
  Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_call g.ent hcall (by rw [← childOf_eq]; exact hok) si

/-- The memory after the call, with the store invariant of the new walk state. -/
def AfterMW (C : Call) (v : Except Nat DState) (P : Memory → Prop) (mem : Memory) : Prop :=
  AfterM C v P mem ∧ ∀ st, v = .ok st → WalkStoresIn C.m C.a st

section
variable {C : Call} (g : Good C)
include g

/-- **The self call with the store invariant.** As `Good.selfCall`, and on acceptance the
walk state after the call meets `WalkStoresIn` when the one before it does. -/
theorem Good.selfCallW (hHR : HoldsOfResult)
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (hcall : TopCall C.m C.a j t sc st')
    (hwf : writes C.m C.a = true → WriteCallF C.m C.a j t sc st')
    (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64)
    (hcur : st'.pos < 2 ^ 64 ∧ st'.next < 2 ^ 64) (si : WalkStoresIn C.m C.a st')
    {P : Memory → Prop} (hP : FrameProp C P)
    {R : Regs} (r2 : R 2 = some (sp1 C)) (r10 : R 10 = some (ofN C.a.ctx))
    (r11 : R 11 = some (ofN ((D C.m C.a).nodeAddr j))) (r12 : R 12 = some (sp1 C)) (r13 : R 13 = some (cur C)) :
    RunP C N R (CallM C t sc st' P) (N + 4) (callView R (codeOf (childOf C j t sc st')))
      (AfterMW C (childOf C j t sc st') P) (1 + stepsFor (rank C.m C.a - 1)) :=
  (g.selfCall hHR listed hN even target hcall hwf ht hcur hP r2 r10 r11 r12 r13).mono
    (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => ⟨h, fun _ e => g.walkCall hcall si e⟩)

end

end Ssz.RISCV64.ssz_decode_value
