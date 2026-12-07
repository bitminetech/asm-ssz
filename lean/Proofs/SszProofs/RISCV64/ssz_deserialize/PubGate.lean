import SszProofs.RISCV64.ssz_deserialize.PubResume
import SszProofs.RISCV64.ssz_deserialize.Clear

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.ssz_child_level (Away u64_lt)
open Ssz.RISCV64.ssz_deserialize.Listed

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {J : Nat} {xn : List (Addr × Addr)} {ca : Env} {out : CPU} {tr : List Event}

theorem gateStart (O : Out base e m a P xn J out tr ca) {A n} {size : Nat} (stat : out.reg 10 = 0)
    (post : RF base out (Q e m a) (J + 4) [] (viewA a P 0)
      0x1ba2 [] (viewG a P (ofN size)) A n) :
    ∃ s, Seg base e.cpu.mem out 0 s 0 A n [] ∧
      St base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem) s := by
  have enter : Ssz.RISCV64.VL.St Tr2 base out (J + 4) [] (viewA a P 0) out :=
    ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known_after O 0 stat⟩
  obtain ⟨s, seg, state⟩ := post.1 O.placed out enter
  have h19 := (state.frame 19 (by decide)).trans O.r19
  exact ⟨s, ssz_deserialize.Seg.reauth seg (Auth.trans' O.auth state.auth),
    ⟨state.pc, state.auth, valueView_known O state h19, state.mem⟩⟩

theorem gateHeadRun (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    {W : List (Addr × Addr)} (eqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (O : Out base e m a P xn J out tr ca) (size : Nat) :
    (∀ x ∈ gateHeadTrace base a P, Q e m a x) ∧
      Run base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem)
        0x1ba8 (GateRegs (keepRegs e) a P size) (GateMem out.mem) (gateHeadTrace base a P) 2 [] := by
  have C := callFacts g hp
  have hA : Away (WN base e a P xn) (ofN (nd m a + 24)) := by
    have h := Wx_eq base e m a P W xn eqW
    unfold Wx Wt at h
    rw [← h]
    exact node_away g hp hW (k := 24) (by decide) (by decide)
  obtain ⟨al, can, value, qnode⟩ := Out.desc g C hx O (rd_node g.ent (k := 24) (by decide) (by decide)) hA
    (ad := ofN (ndP a P) + 0x18) (by rw [← nd_eq g]; addrEqS)
  have field : u64At m (nd m a + 24) = P.nSsz := (pubv g).2.2.2.2.2.2
  rw [field] at value
  exact gateHeadExact (base := base) (keep := keepRegs e) (size := size)
    (fun _ _ => Footprint.ok_fetch _ _) al can value qnode

def gateAcceptTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  if P.nSsz = 0 then (gateHeadTrace base a P ++ gateCapacityTrace base a) ++ gateVariableTrace base
  else gateHeadTrace base a P ++ gateFixedTrace base

def gateAcceptSteps (P : Pub) : Nat := if P.nSsz = 0 then 8 else 5

theorem clearAfterGate (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    {W : List (Addr × Addr)} (eqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (O : Out base e m a P xn J out tr ca) {s : CPU} {st : DState} {size : Nat}
    (state : St base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem) s)
    (h64 : size < 2 ^ 64) (hm : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value) :
    let lo := zeroStart a P
    let gap := a.value + size - lo
    let n := gateAcceptSteps P + (5 * (gap / 8) + 4 * (gap % 8) + 3)
    ∃ t, Seg base e.cpu.mem s 0 t 0 (gateAcceptTrace base a P ++ zeroWordTrace base lo gap) n [] ∧
      St base out.mem 0x1bda (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
        (ZeroPrefix out.mem (zeroStart a P) (a.value + size)) t := by
  dsimp only
  obtain ⟨qb, head⟩ := gateHeadRun g hp eqW hW hx O size
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have gates : (∀ x ∈ gateAcceptTrace base a P, Q e m a x) ∧
      Run base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem)
        0x1bbe (zeroView (valueView (keepRegs e) a P size) (zeroStart a P) (a.value + size))
        (GateMem out.mem) (gateAcceptTrace base a P) (gateAcceptSteps P) [] := by
    by_cases hv : P.nSsz = 0
    · have hroot : (root m a).sszSize = 0 := by rw [rootRec g.ent, nrZ g]; exact hv
      obtain ⟨ac, cr, val, qc⟩ := outCapacity g hp hv hx O
      obtain ⟨qd, test⟩ := gateCapacityExact (base := base) (keep := keepRegs e) (size := size) hf hv ac cr val qc
      obtain ⟨qe, go⟩ := gateVariableExact (base := base) (keep := keepRegs e) (a := a) (P := P)
        hf h64 (u64_lt m a.value) (room hroot)
      simp only [gateAcceptTrace, gateAcceptSteps, zeroStart, ite_eq_left hv]
      refine ⟨?_, (head.trans test).trans go⟩
      intro x h
      exact (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (qb x) (qd x)) (qe x)
    · obtain ⟨qd, go⟩ := gateFixedExact (base := base) (keep := keepRegs e) (size := size) hf (pub_lt g).2.1 hv
      simp only [gateAcceptTrace, gateAcceptSteps, zeroStart, ite_eq_right hv]
      exact ⟨fun x h => (List.mem_append.mp h).elim (qb x) (qd x), head.trans go⟩
  obtain ⟨t, _, seg, cleared⟩ := clearFromGateExact g O state hm room gates.1 gates.2
  exact ⟨t, seg, cleared⟩

def capacityRefusalTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  (((gateHeadTrace base a P ++ gateCapacityTrace base a) ++ [.fetch (base + ofN 0x1bb0) 4]) ++
    [.fetch (base + ofN 0x1c7a) 2]) ++ leaveAcc base 0x1c7c P.sp

theorem gateCapacityReject (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hvar : P.nSsz = 0)
    {W : List (Addr × Addr)} (eqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (O : Out base e m a P xn J out tr ca) {s : CPU} {size : Nat}
    (sm : u64At m a.value < size) (h64 : size < 2 ^ 64)
    (start : St base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem) s) :
    ∃ t, Done base s t (capacityRefusalTrace base a P) (6 + 13) [] := by
  have C := callFacts g hp
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨_, startRun⟩ := gateHeadRun g hp eqW hW hx O size
  obtain ⟨ha, hr, hv, hq⟩ := outCapacity g hp hvar hx O
  obtain ⟨_, check⟩ := gateCapacityExact (base := base) (keep := keepRegs e) (size := size) hf hvar ha hr hv hq
  have refuse := gateRefuse (base := base) (anchor := out.mem) (initial := out.mem)
    (keep := keepRegs e) (a := a) (P := P) h64 (u64_lt m a.value) sm
  have status := li (base := base) (m0 := out.mem) (M := GateMem out.mem)
    (R := GateVar (keepRegs e) a P size (u64At m a.value)) at_1fa
    (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) (by decide)
  obtain ⟨u, seg, hu⟩ := (((startRun.trans check).trans refuse).trans status) O.placed s start
  have huMem : u.mem = out.mem := hu.mem
  obtain ⟨t, tail, -⟩ := finishRestored g C (Auth.trans' O.auth hu.auth) hu.pc (hu.known 2 _ rfl)
    (hu.known 8 _ rfl) (hu.known 27 _ rfl) (fun k hk => by rw [huMem]; exact O.slots k hk)
  exact ⟨t, seg.done tail⟩

end
end Ssz.RISCV64.ssz_deserialize
