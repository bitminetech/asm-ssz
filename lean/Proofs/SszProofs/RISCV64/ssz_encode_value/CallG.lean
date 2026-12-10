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
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall ChildOk fuelC child_walk)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000

/-- The child's encoding length at the reference memory: the size of the walk's bytes. -/
def cbLen (C : Call) (j : Nat) (t : SlotRef) : Nat := (encodeWalk (D C.m C.a) C.m j t).size

/-- Whether the child's call accepts, at the reference memory. -/
def okOf (C : Call) (j : Nat) (t : SlotRef) : Bool :=
  match encodeValue (D C.m C.a) C.m j t with
  | .ok _ => true
  | .error _ => false

theorem okOf_eq {C : Call} {j : Nat} {t : SlotRef} {cb : ByteArray} {ok : Bool}
    (h : ChildOk (D C.m C.a) C.m j t cb ok) : okOf C j t = ok := by
  unfold okOf; rw [h.1]; cases ok <;> simp [Ssz.Proofs.Reference.EncodeComposes.verdict]

/-- A child of a fixed-size type is not refused. -/
theorem okOf_fixed {C : Call} (href : entry C.m C.a) {j : Nat} {t : SlotRef} {W : ByteArray}
    (hc : ParentCall C.m C.a j t W) (hs : (nodeRec (D C.m C.a) j).sszSize ≠ 0) : okOf C j t = true := by
  obtain ⟨cb, ok, hok, -, -, -, hfx, -⟩ := child_walk href hc
  rw [okOf_eq hok]; exact hfx hs

/-- In write mode no child is refused. -/
theorem okOf_write {C : Call} (href : entry C.m C.a) {j : Nat} {t : SlotRef} {W : ByteArray}
    (hc : ParentCall C.m C.a j t W) (hw : writes C.m C.a = true) : okOf C j t = true := by
  obtain ⟨cb, ok, hok, -, -, -, -, hwo⟩ := child_walk href hc
  rw [okOf_eq hok]; exact hwo hw

/-- The status the call of a child leaves in `a0`. -/
def statusOf (C : Call) (j : Nat) (t : SlotRef) : Nat := if okOf C j t then Status.OK else Status.RANGE

/-- The view after a call: the registers a call keeps and `a0`. -/
def afterV (C : Call) (R' : V) (j : Nat) (t : SlotRef) : V := upd R' 10 fun _ _ => ofN (statusOf C j t)

/-- The memory after a call: the child's bytes appended when it accepts, as it was when it refuses. -/
def afterM (C : Call) (W : ByteArray) (H : Nat → Prop) (j : Nat) (t : SlotRef) : Mp := fun e m' mem =>
  (okOf C j t = true → Inv C e m' (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) j t W) H mem) ∧
    (okOf C j t = false → Inv C e m' W H mem)

theorem callG {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
    {N : Nat} {rel : Addr} (l8 : localAt N = some (.base (.jal 1 rel))) (htg : ofN N + rel = ofN 0x1010)
    (hev : N % 2 = 0) (hNs : N + 4 ≤ imageSpan)
    {R R' : V} {W : ByteArray} {H : Nat → Prop} {t : SlotRef} {j : Nat}
    (hc : ParentCall C.m C.a j t W) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (r2 : ∀ e m', Good C e m' → R e m' 2 = some C.spc)
    (r10 : ∀ e m', Good C e m' → R e m' 10 = some (ofN C.a.ctx))
    (r11 : ∀ e m', Good C e m' → R e m' 11 = some (ofN ((D C.m C.a).nodeAddr j)))
    (r12 : ∀ e m', Good C e m' → R e m' 12 = some C.spc)
    (r13 : ∀ e m', Good C e m' → R e m' 13 = some (ofN C.a.cursor))
    (hR' : ∀ e m', Good C e m' → ∀ x v, R' e m' x = some v → R e m' x = some v ∧ KeepReg x) :
    RunG C N R (SlotM C W H t.p t.b (ofN t.form)) (N + 4) (afterV C R' j t) (afterM C W H j t)
      (1 + stepsFor (cbLen C j t) (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j)) := by
  classical
  by_cases hex : ∃ e m' s, Good C e m' ∧ Placed C.base e.cpu.mem ∧
      E.St C.base e.cpu.mem N (R e m') (SlotM C W H t.p t.b (ofN t.form) e m') s
  · obtain ⟨e0, m0, s0, g0, pl0, st0⟩ := hex
    obtain ⟨e0', out0, tr0, cb0, ok0, -, b0, sp0, ent0, adm0, run0, lt0, fb0, len0, calls0, -, hok0, -, -, -, -, -⟩ :=
      g0.oneCall IH hBl hBb l8 htg hev hNs hc ht (r2 e0 m0 g0) (r10 e0 m0 g0) (r11 e0 m0 g0) (r12 e0 m0 g0)
        (r13 e0 m0 g0) (R' := R') (hR' e0 m0 g0) pl0 st0
    rw [g0.caEq j] at ent0 adm0 lt0 fb0
    obtain ⟨A, n, cs, hT⟩ := (IH (C.B - 144) _ _ ent0 lt0 fb0 (by omega)).2 C.base C.spc
    obtain ⟨hA0, hn0, hc0⟩ := hT e0' _ b0 sp0 ent0 adm0 (fun _ _ => rfl) _ _ _ run0
    have hcb : cbLen C j t = cb0.size := by unfold cbLen; rw [hok0.2.2.2]
    refine ⟨.fetch (C.base + ofN N) 4 :: A, 1 + n, "ssz_encode_value" :: cs, ?_, ?_, fun e m' g => ⟨?_, ?_⟩⟩
    · rw [hcb, ← hn0]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · have hc0' : Machine.calls C.base tr0 = cs := by rw [← b0]; exact hc0
        rw [← hc0'] at hx; exact calls0 x hx
    · intro pl s st
      obtain ⟨e', out, tr, cb, ok, seg, b, sp, ent, adm, run, lt, fb, -, -, -, hokx, hw, -, -, ha0, stE⟩ :=
        g.oneCall IH hBl hBb l8 htg hev hNs hc ht (r2 e m' g) (r10 e m' g) (r11 e m' g) (r12 e m' g)
          (r13 e m' g) (R' := R') (hR' e m' g) pl st
      rw [g.caEq j] at ent adm
      obtain ⟨hA, hn, hcs⟩ := hT e' _ b sp ent adm (callAgree g0 g st0.mem st.mem ht hc) _ _ _ run
      have hcs' : Machine.calls C.base tr = cs := by rw [← b]; exact hcs
      rw [hA, hn, hcs'] at seg
      have hoo : okOf C j t = ok := okOf_eq hokx
      refine ⟨out, seg, stE.pc, stE.auth, fun x v hx => ?_, ?_⟩
      · by_cases x10 : x = 10
        · subst x10
          simp only [afterV, upd, Function.update_self, Option.some.injEq] at hx
          rw [← hx, ha0, statusOf, hoo]
        · simp only [afterV, upd, Function.update_of_ne x10] at hx
          exact stE.known x v hx
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hoo] at h
          have := (stE.mem.1 h)
          rw [hw] at *
          exact this
        · rw [hoo] at h
          exact stE.mem.2 h
    · intro s pl st x hx
      obtain ⟨e', out, tr, cb, ok, -, b, sp, ent, adm, run, -, -, -, -, q, -, -, -, -, -, -⟩ :=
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
