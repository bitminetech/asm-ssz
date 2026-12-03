import SszProofs.RISCV64.ssz_encode_value.CallRun

/-! A recursive call as a `RunG` block. Its trace is the callee's, which the induction
hypothesis (`TraceAt`) fixes: the accesses of every good entry's call are those of one
witness entry, chosen classically (with no good entry the block is vacuous). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event runCall)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall fuelC)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000

/-- The child's encoding length at the reference memory. -/
def cbLen (C : Call) (j : Nat) (t : SlotRef) : Nat :=
  match encodeValue (D C.m C.a) C.m j t with
  | .ok b => b.size
  | .error _ => 0

theorem callG {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
    {N : Nat} {rel : Addr} (l8 : localAt N = some (.base (.jal 1 rel))) (htg : ofN N + rel = 0#64)
    (hev : N % 2 = 0) (hNs : N + 4 ≤ imageSpan)
    {R R' : V} {W : ByteArray} {H : Nat → Prop} {t : SlotRef} {j : Nat}
    (hc : ParentCall C.m C.a j t W) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (r2 : ∀ e m', Good C e m' → R e m' 2 = some C.spc)
    (r10 : ∀ e m', Good C e m' → R e m' 10 = some (ofN C.a.ctx))
    (r11 : ∀ e m', Good C e m' → R e m' 11 = some (ofN ((D C.m C.a).nodeAddr j)))
    (r12 : ∀ e m', Good C e m' → R e m' 12 = some C.spc)
    (r13 : ∀ e m', Good C e m' → R e m' 13 = some (ofN C.a.cursor))
    (hR' : ∀ e m', Good C e m' → ∀ x v, R' e m' x = some v → R e m' x = some v ∧ KeepReg x) :
    RunG C N R (SlotM C W H t.p t.b (ofN t.form)) (N + 4) R'
      (fun e m' => Inv C e m' (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) j t W) H)
      (1 + stepsFor (cbLen C j t) (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j)) := by
  classical
  by_cases hex : ∃ e m' s, Good C e m' ∧ Placed C.base e.cpu.mem ∧
      E.St C.base e.cpu.mem N (R e m') (SlotM C W H t.p t.b (ofN t.form) e m') s
  · obtain ⟨e0, m0, s0, g0, pl0, st0⟩ := hex
    obtain ⟨e0', out0, tr0, cb0, -, b0, sp0, ent0, adm0, run0, lt0, fb0, len0, calls0, -, hcb0, -, -⟩ :=
      g0.oneCall IH hBl hBb l8 htg hev hNs hc ht (r2 e0 m0 g0) (r10 e0 m0 g0) (r11 e0 m0 g0) (r12 e0 m0 g0)
        (r13 e0 m0 g0) (R' := R') (hR' e0 m0 g0) pl0 st0
    rw [g0.caEq j] at ent0 adm0 lt0 fb0
    obtain ⟨A, n, cs, hT⟩ := (IH (C.B - 144) _ _ ent0 lt0 fb0 (by omega)).2 C.base C.spc
    obtain ⟨hA0, hn0, hc0⟩ := hT e0' _ b0 sp0 ent0 adm0 (fun _ _ => rfl) _ _ _ run0
    have hcb : cbLen C j t = cb0.size := by unfold cbLen; rw [hcb0]
    refine ⟨.fetch (C.base + ofN N) 4 :: A, 1 + n, "ssz_encode_value" :: cs, ?_, ?_, fun e m' g => ⟨?_, ?_⟩⟩
    · rw [hcb, ← hn0]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · have hc0' : Machine.calls C.base tr0 = cs := by rw [← b0]; exact hc0
        rw [← hc0'] at hx; exact calls0 x hx
    · intro pl s st
      obtain ⟨e', out, tr, cb, seg, b, sp, ent, adm, run, lt, fb, -, -, -, hcbx, hw, stE⟩ :=
        g.oneCall IH hBl hBb l8 htg hev hNs hc ht (r2 e m' g) (r10 e m' g) (r11 e m' g) (r12 e m' g)
          (r13 e m' g) (R' := R') (hR' e m' g) pl st
      rw [g.caEq j] at ent adm
      obtain ⟨hA, hn, hcs⟩ := hT e' _ b sp ent adm (callAgree g0 g st0.mem st.mem ht hc) _ _ _ run
      have hcs' : Machine.calls C.base tr = cs := by rw [← b]; exact hcs
      rw [hA, hn, hcs'] at seg
      refine ⟨out, seg, ?_⟩
      rw [hw]; exact stE
    · intro s pl st x hx
      obtain ⟨e', out, tr, cb, -, b, sp, ent, adm, run, -, -, -, -, q, -, -, -⟩ :=
        g.oneCall IH hBl hBb l8 htg hev hNs hc ht (r2 e m' g) (r10 e m' g) (r11 e m' g) (r12 e m' g)
          (r13 e m' g) (R' := R') (hR' e m' g) pl st
      rw [g.caEq j] at ent adm
      obtain ⟨hA, -, -⟩ := hT e' _ b sp ent adm (callAgree g0 g st0.mem st.mem ht hc) _ _ _ run
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact qFetch _ _
      · rw [← hA] at hx; exact q x hx
  · refine ⟨[], 0, [], by omega, by simp, fun e m' g => ⟨fun pl s st => absurd ⟨e, m', s, g, pl, st⟩ hex,
      fun s pl st => absurd ⟨e, m', s, g, pl, st⟩ hex⟩⟩

end Ssz.RISCV64.ssz_encode_value
