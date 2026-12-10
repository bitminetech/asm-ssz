import SszProofs.RISCV64.ssz_deserialize.MeasureCall
import SszProofs.RISCV64.ssz_deserialize.OutRead

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (Away toNat_of)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (Verdict)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The first-pass verdict determines a full refusal or a run to the value-size check. -/
def MeasureOutcome (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub)
    (xn : List (Addr × Addr)) (J : Nat) : Prop :=
  match measureWalk m a with
  | .error c => RunOut base e m a (120 + ssz_decode_value.stepsFor 22) c none
  | .ok (_, size) => ∃ ca out tr s A n cs, n ≤ 110 + ssz_decode_value.stepsFor 22 ∧
      (∀ x ∈ A, Q e m a x) ∧ (∀ c ∈ cs, c = "ssz_decode_value") ∧
      Seg base e.cpu.mem e.cpu 0 s 0 A n cs ∧
      Out base e m a P xn J out tr ca ∧
      St Tr2 base out 0x1f62 [] (viewG a P (ofN size)) s ∧
      s.reg 19 = ofN a.serialized ∧ size < 2 ^ 64

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn J}
variable {ca : Env} {out : CPU} {tr : List Event}

theorem measureAccept (g : Good base e m a P) {A n cs} {A' : List Access} {n' size : Nat}
    (S : Seg base e.cpu.mem e.cpu 0 out 0 A n cs) (hn : n ≤ 90 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ cs, c = "ssz_decode_value")
    (O : Out base e m a P xn J out tr ca)
    (stat : out.reg 10 = 0) (hsz : size < 2 ^ 64)
    (post : RF base out (Q e m a) (J + 4) [] (viewA a P 0)
      0x1f62 [] (viewG a P (ofN size)) A' n') (hpost : n' ≤ 20) :
    ∃ ca out tr s A n cs, n ≤ 110 + ssz_decode_value.stepsFor 22 ∧
      (∀ x ∈ A, Q e m a x) ∧ (∀ c ∈ cs, c = "ssz_decode_value") ∧
      Seg base e.cpu.mem e.cpu 0 s 0 A n cs ∧ Out base e m a P xn J out tr ca ∧
      St Tr2 base out 0x1f62 [] (viewG a P (ofN size)) s ∧ s.reg 19 = ofN a.serialized ∧ size < 2 ^ 64 := by
  have st : St Tr2 base out (J + 4) [] (viewA a P 0) out :=
    ⟨O.pc, rfl, Auth.refl _, fun _ _ => rfl, known_after O 0 stat⟩
  obtain ⟨s, seg, sts⟩ := post.1 O.placed out st
  have h19 := sts.frame 19 (by decide)
  refine ⟨ca, out, tr, s, A ++ A', n + n', cs, by omega,
    fun x h => (List.mem_append.mp h).elim (qa x) (post.2 x), qcs, ?_, O, sts, h19.trans O.r19, hsz⟩
  exact S.trans (ssz_deserialize.Seg.reauth seg (ssz_deserialize.Auth.trans' O.auth sts.auth)) |>.cast rfl rfl (List.append_nil _)

theorem measureReject (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hx : XN P xn)
    {A n cs} (S : Seg base e.cpu.mem e.cpu 0 out 0 A n cs) (hn : n ≤ 90 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ cs, c = "ssz_decode_value")
    (O : Out base e m a P xn J out tr ca) {status c : Nat} (hout : out.reg 10 = ofN status) (hc : c < 2 ^ 64)
    (post : ∃ B k, k ≤ 15 ∧ RF base out (Q e m a) (J + 4) [] (viewA a P status) 0x203c [] (viewF P c) B k) :
    RunOut base e m a (120 + ssz_decode_value.stepsFor 22) c none := by
  obtain ⟨t, B, k, hk, D, qb, E, h10, hmem⟩ := finishOut g hp hx O hout (W' := []) (fun x h => by cases h) post
  have dep := S.done D
  refine runOut_mk dep (by omega) ?_ ?_ E (by rw [h10, toNat_of hc]) (fun _ h => by cases h) ?_
  · intro x h
    exact (List.mem_append.mp h).elim (qa x) (qb x)
  · intro c' h
    rw [List.append_nil] at h
    exact qcs c' h
  · intro p hw hs
    rw [show t.mem = out.mem from hmem]
    exact Out.unch g (callFacts g hp) hx O p hw hs

/-- The shared top-level test of the cursor against the end of the serialized input. -/
theorem measureTrailing (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hx : XN P xn)
    {A n cs} (S : Seg base e.cpu.mem e.cpu 0 out 0 A n cs) (hn : n ≤ 90 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ cs, c = "ssz_decode_value")
    (O : Out base e m a P xn J out tr ca) (stat : out.reg 10 = 0)
    {st : DState} (Hpos : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos)
    {size : Nat} (hsz : size < 2 ^ 64)
    (hw : measureWalk m a = if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st, size))
    {B : List Access} {nn : Nat} {R : Regs} (hb : nn ≤ 8)
    (pre : RF base out (Q e m a) (J + 4) [] (viewA a P 0) 0x1f52 [] R B nn)
    (hR : ∀ x w, viewA a P 0 x = some w → R x = some w) (h23 : R 23 = some (ofN size)) :
    MeasureOutcome base e m a P xn J := by
  have C := callFacts g hp
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have hc := hcs_of g
  obtain ⟨alP, crP, rvP, qP⟩ := Out.cur g C hx O (k := 32) (Or.inl rfl) Hpos
  obtain ⟨alE, crE, rvE, qE⟩ := Out.ctxEnd g C hx O hc
  have endEq : stP a P + cntP P = startOf m a + countOf m a := by rw [st_eq g C, cnt_eq g C]
  unfold MeasureOutcome
  rw [hw]
  by_cases hEnd : st.pos = startOf m a + countOf m a
  · rw [if_neg (not_not.mpr hEnd)]
    obtain ⟨D, k, hk, r⟩ := post87ok hf alP crP rvP qP alE crE rvE qE Hpos.1 hc
      hR h23 (by rw [endEq]; exact hEnd)
    exact measureAccept g S hn qa qcs O stat hsz (pre.trans r) (by omega)
  · rw [if_pos hEnd]
    obtain ⟨D, k, hk, p⟩ := post87err hf alP crP rvP qP alE crE rvE qE Hpos.1 hc hR (by rw [endEq]; exact hEnd)
    exact measureReject g hp hx S hn qa qcs O stat (by decide) ⟨_, _, by omega, pre.trans p⟩

end

end Ssz.RISCV64.ssz_deserialize
