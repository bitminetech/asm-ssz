import SszProofs.RISCV64.ssz_deserialize.WritePermissions

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.ssz_encode_value.E

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000

/-- The fixed and variable write passes reach their respective native decoder call. -/
def writeJump (P : Pub) : Nat := if P.nSsz = 0 then 0x200e else 0x1ff6

def writeStores (a : Args) (P : Pub) : List (Addr × Addr) :=
  if P.nSsz = 0 then writeVarW a P else writeFixedW a P

def writeDispatchTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  if P.nSsz = 0 then [.fetch (base + ofN 0x1fc4) 4] ++ writeArgsVarTrace base P
  else dispatchWriteFixedTrace base P ++ writeArgsFixedTrace base a P

def writeDispatchSteps (P : Pub) : Nat := if P.nSsz = 0 then 7 else dispatchWriteFixedSteps P + 8

def writeReadyTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  (writeModeTrace base a ++ writePrefixTrace base a P) ++ writeDispatchTrace base a P

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {size J : Nat}
variable {xn : List (Addr × Addr)} {out : CPU} {tr : List Ssz.RISCV64.Event} {ec : Env}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J out tr ec)
include g C hx O

theorem writeReadyExact {u : CPU} {init : Memory}
    (hz : St base out.mem 0x1f9a
      (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
      (ZeroPrefix out.mem (zeroStart a P) (a.value + size)) u)
    (heq : u.mem = init)
    (hsize : writtenExtent m a = size) (hGo : P.nSsz ≠ 0 → FixGo P) :
    ∃ s, (∀ x ∈ writeReadyTrace base a P, Q e m a x) ∧
      Seg base e.cpu.mem u 0 s 0 (writeReadyTrace base a P) (14 + writeDispatchSteps P) [] ∧
      St base out.mem (writeJump P) (writeArgView (keepRegs e) a P size)
        (storeView init (writeStores a P)) s := by
  have hzero : ZeroPrefix out.mem (zeroStart a P) (a.value + size) init := heq ▸ hz.mem
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨q0, mode⟩ := writeModeExact (base := base) (initial := init) (keep := keepRegs e) (size := size)
    hf (writeCtxPerm g C O.auth (Or.inl rfl)).1 (writeCtxPerm g C O.auth (Or.inl rfl)).2.1
    (writeCtxPerm g C O.auth (Or.inl rfl)).2.2
  have r0 : St base out.mem 0x1f9a (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
      (storeView init []) u := ⟨hz.pc, hz.auth, hz.known, heq⟩
  obtain ⟨q1, pfix⟩ := writePrefixExact (base := base) (keep := keepRegs e) (size := size)
    hf (writePrefixData g C hx O hzero hsize)
  have path : (∀ x ∈ writeDispatchTrace base a P, Q e m a x) ∧
      Run base out.mem 0x1fc4 (writeDispatchView (keepRegs e) a P size) (storeView init (callStartW a P))
        (writeJump P) (writeArgView (keepRegs e) a P size) (storeView init (writeStores a P)) (writeDispatchTrace base a P) (writeDispatchSteps P) [] := by
    obtain ⟨al, can, q⟩ := writeFramePerm g C O.auth (k := 16) (by decide) (by decide)
    by_cases h0 : P.nSsz = 0
    · simp only [writeDispatchTrace, writeDispatchSteps, writeJump, writeStores, ite_eq_left h0]
      have first := dispatchWriteVar (base := base) (anchor := out.mem) (initial := init)
        (keep := keepRegs e) (a := a) (size := size) h0
      obtain ⟨qa, second⟩ := writeArgsVarExact (base := base) (initial := init) (keep := keepRegs e) (size := size)
        hf al can q
      refine ⟨?_, first.trans second⟩
      intro x hx
      exact (List.mem_append.mp hx).elim (fun h => by rw [List.mem_singleton.mp h]; exact hf _ _) (qa x)
    · simp only [writeDispatchTrace, writeDispatchSteps, writeJump, writeStores, ite_eq_right h0]
      have B := pub_lt g
      obtain ⟨qa, first⟩ := dispatchWriteFixedExact (base := base) (anchor := out.mem) (initial := init)
        (keep := keepRegs e) (a := a) (size := size) hf B.2.1 B.1 B.2.2.1 h0 (hGo h0)
      obtain ⟨alN, crN, qN⟩ := writeFramePerm g C O.auth (k := 40) (by decide) (by decide)
      have hp : WritePlaces a P (callStartW a P ++ [(spc P + 0x10, 0)]) := by
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact startWritePlaces a P w h
        · obtain rfl := List.mem_singleton.mp h
          exact Or.inr ⟨16, by simp, rfl⟩
      obtain ⟨alM, crM, vM, qM⟩ := readNodeWord g C hx O hzero hsize hp (k := 32) (by decide) (by decide)
      have hv : u64At m (nd m a + 32) = P.nMem := (pubv2 g).2.1
      rw [hv] at vM
      obtain ⟨qb, second⟩ := writeArgsFixedExact (base := base) (initial := init) (keep := keepRegs e) (size := size)
        hf al can q alN crN qN alM crM vM qM
      exact ⟨ fun x h => (List.mem_append.mp h).elim (qa x) (qb x), first.trans second⟩
  obtain ⟨q2, call⟩ := path
  obtain ⟨s, seg, sts⟩ := ((mode.trans pfix).trans call) O.placed u r0
  refine ⟨s, ?_, ssz_deserialize.Seg.reauth seg
    (ssz_deserialize.Auth.trans' O.auth sts.auth), sts⟩
  intro x h
  exact (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (q0 x) (q1 x)) (q2 x)

theorem writeReady {u : CPU} {init : Memory}
    (hz : St base out.mem 0x1f9a
      (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
      (ZeroPrefix out.mem (zeroStart a P) (a.value + size)) u)
    (heq : u.mem = init)
    (hsize : writtenExtent m a = size) (hGo : P.nSsz ≠ 0 → FixGo P) :
    ∃ s A n, n ≤ 30 ∧ (∀ x ∈ A, Q e m a x) ∧ Seg base e.cpu.mem u 0 s 0 A n [] ∧
      St base out.mem (writeJump P) (writeArgView (keepRegs e) a P size)
        (storeView init (writeStores a P)) s := by
  obtain ⟨s, q, seg, state⟩ := writeReadyExact g C hx O hz heq hsize hGo
  have bound : writeDispatchSteps P ≤ 16 := by
    unfold writeDispatchSteps dispatchWriteFixedSteps
    split <;> (try split) <;> (try split) <;> omega
  exact ⟨s, _, _, by omega, q, seg, state⟩

end

end Ssz.RISCV64.ssz_deserialize
