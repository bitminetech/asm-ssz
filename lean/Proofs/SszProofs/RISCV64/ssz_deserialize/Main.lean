import SszProofs.RISCV64.ssz_deserialize.Accept
import SszProofs.RISCV64.ssz_deserialize.MeasureSetup

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (Away u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

theorem runMeasured (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    {W xn : List (Addr × Addr)} (heqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 (u64At (mcOf base e a P xn) (slN P + 40)))
    (hGo : P.nSsz ≠ 0 → FixGo P) {J : Nat} (measured : MeasureOutcome base e m a P xn J) :
    ContractRun base e m a := by
  unfold MeasureOutcome at measured
  cases hm : measureWalk m a with
  | error c =>
    rw [hm] at measured
    exact run_of_measureError g hp hm measured
  | ok result =>
    obtain ⟨st, size⟩ := result
    rw [hm] at measured
    obtain ⟨ca, out, tr, s, A, n, cs, hn, qa, qcs, pre, O, state, r19, h64⟩ := measured
    have C := callFacts g hp
    have start : Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1ba2
        (valueView (keepRegs e) a P size) (GateMem out.mem) s :=
      ⟨state.pc, state.auth, valueView_known O state r19, state.mem⟩
    have hA : Away (WN base e a P xn) (ofN (nd m a + 24)) := by
      have h := Wx_eq base e m a P W xn heqW
      unfold Wx Wt at h
      rw [← h]
      exact node_away g hp hW (k := 24) (by decide) (by decide)
    obtain ⟨al, can, value, qnode⟩ := Out.desc g C hx O (rd_node g.ent (k := 24) (by decide) (by decide)) hA
      (ad := ofN (ndP a P) + 0x18) (by rw [← nd_eq g]; addrEqS)
    have field : u64At m (nd m a + 24) = P.nSsz := (pubv g).2.2.2.2.2.2
    rw [field] at value
    have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
    obtain ⟨B, qb, head⟩ := gateHead (base := base) (keep := keepRegs e) (size := size) hf al can value qnode
    by_cases hv : P.nSsz = 0
    · by_cases small : u64At m a.value < size
      · exact capacityRun g hp hv hx O pre hn qa qcs hm small h64 start al can value qnode
      · have room : (root m a).sszSize = 0 → size ≤ u64At m a.value := fun _ => by omega
        obtain ⟨ac, cr, val, qc⟩ := outCapacity g hp hv hx O
        obtain ⟨D, qd, test⟩ := gateCapacity (base := base) (keep := keepRegs e) (size := size) hf hv ac cr val qc
        obtain ⟨E, qe, go⟩ := gateVariable (base := base) (keep := keepRegs e) (a := a) (P := P)
          hf h64 (u64_lt m a.value) (by omega)
        apply runAccepted g C hx O hp pre hn qa qcs start old hm room hGo
        unfold zeroStart
        rw [ite_eq_left hv]
        refine ⟨(B ++ D) ++ E, 8, by decide, ?_, (head.trans test).trans go⟩
        intro x h
        exact (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (qb x) (qd x)) (qe x)
    · have room : (root m a).sszSize = 0 → size ≤ u64At m a.value := by
        rw [rootRec g.ent, nrZ g]
        exact fun h => False.elim (hv h)
      obtain ⟨D, qd, go⟩ := gateFixed (base := base) (keep := keepRegs e) (size := size) hf (pub_lt g).2.1 hv
      apply runAccepted g C hx O hp pre hn qa qcs start old hm room hGo
      unfold zeroStart
      rw [ite_eq_right hv]
      exact ⟨B ++ D, 5, by decide, fun x h => (List.mem_append.mp h).elim (qb x) (qd x), head.trans go⟩

end

theorem outcome {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ContractRun e.base e m a := by
  let P := pubOf e m a
  have g : Good e.base e m a P := ⟨rfl, ent, adm, rfl⟩
  by_cases hp : P.nScr ≤ P.scr
  · have C := callFacts g hp
    by_cases hv : P.nSsz = 0
    · exact runMeasured g hp (varW_eq P) (inFrame_varW P) (xn_var P)
        (measureSetup_variable g C hv) (fun h => False.elim (h hv)) (variableMeasure g hp hv)
    · by_cases hg : FixGo P
      · exact runMeasured g hp (fixW_eq P) (inFrame_fixW P) (xn_fix P)
          (measureSetup_fixed g C hv) (fun _ => hg) (fixedMeasure g hp hv hg)
      · have er := refOut g hp hv hg
        obtain ⟨t, trace, hrun, qa, hn, qc, ends, status, hs, keep⟩ := er
        exact run_of_measureError g hp (measureEarlyError g hv hg)
          ⟨t, trace, hrun, qa, by omega, qc, ends, status, hs, keep⟩
  · exact run_of_small g (by omega)

/-- The actual RV64 deserializer satisfies the exact contract, including zero padding. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  exact guarantees_of_contractRun rfl adm (outcome ent adm)

end Ssz.RISCV64.ssz_deserialize
