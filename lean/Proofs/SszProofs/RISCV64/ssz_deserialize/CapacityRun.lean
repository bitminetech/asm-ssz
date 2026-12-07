import SszProofs.RISCV64.ssz_deserialize.WriteFinish
import SszProofs.RISCV64.ssz_deserialize.Clear

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_child_level (u64_lt toNat_of)
open Ssz.Contract.L2 (scratchNeed)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The variable-root capacity refusal returns without clearing or mutating the value. -/
theorem capacityRun {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hvar : P.nSsz = 0)
    {xn : List (Addr × Addr)} {J : Nat} {ca : Env} {out s : CPU} {tr : List Event}
    (hx : XN P xn) (O : Out base e m a P xn J out tr ca)
    {A : List Access} {n : Nat} {cs : List String}
    (pre : Seg base e.cpu.mem e.cpu 0 s 0 A n cs) (hn : n ≤ 110 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qc : ∀ c ∈ cs, c = "ssz_decode_value")
    {st : Ssz.Reference.DState} {size : Nat}
    (meas : measureWalk m a = .ok (st, size)) (small : u64At m a.value < size) (h64 : size < 2 ^ 64)
    (start : St base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem) s)
    (al : (ofN (ndP a P) + 0x18).toNat % 8 = 0) (can : out.mem.canRead (ofN (ndP a P) + 0x18) 8 = true)
    (nodes : out.mem.read64 (ofN (ndP a P) + 0x18) = ofN P.nSsz)
    (qnode : Q e m a (.read (ofN (ndP a P) + 0x18) .double)) :
    ContractRun base e m a := by
  have C := callFacts g hp
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨A1, q1, startRun⟩ := gateHead (base := base) (keep := keepRegs e) (size := size) hf al can nodes qnode
  obtain ⟨ha, hr, hv, hq⟩ := outCapacity g hp hvar hx O
  obtain ⟨A2, q2, check⟩ := gateCapacity (base := base) (keep := keepRegs e) (size := size)
    hf hvar ha hr hv hq
  have refuse := gateRefuse (base := base) (anchor := out.mem) (initial := out.mem)
    (keep := keepRegs e) (a := a) (P := P) h64 (u64_lt m a.value) small
  have status := li (base := base) (m0 := out.mem) (M := GateMem out.mem)
    (R := GateVar (keepRegs e) a P size (u64At m a.value)) at_1fa (by imgS) (by decide) (by decide)
  obtain ⟨u, seg, hu⟩ := (((startRun.trans check).trans refuse).trans status) O.placed s start
  have huMem : u.mem = out.mem := hu.mem
  have auth := ssz_deserialize.Auth.trans' O.auth hu.auth
  have sp : u.reg 2 = spc P := hu.known 2 _ rfl
  have r8 : u.reg 8 = e.cpu.reg 8 := hu.known 8 _ rfl
  have r27 : u.reg 27 = e.cpu.reg 27 := hu.known 27 _ rfl
  have hs : u.reg 10 = 1 := hu.known 10 _ rfl
  obtain ⟨t, tail, qt, et, t10, tm⟩ := finishRestored g C auth hu.pc sp r8 r27 (by rw [huMem]; exact O.slots)
  have trans := pre.trans (ssz_deserialize.Seg.reauth seg auth)
  have done := trans.done tail
  have since : RunOut base e m a (140 + ssz_decode_value.stepsFor 22) 1 none := by
    apply runOut_mk done (by omega)
    · intro x h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | ((h | h) | rfl) | rfl) | h
      · exact qa x h
      · exact q1 x h
      · exact q2 x h
      · exact hf _ _
      · exact hf _ _
      · exact qt x h
    · intro c h
      simpa using qc c (by simpa using h)
    · exact et
    · rw [t10, hs]; rfl
    · intro n h; cases h
    · intro p hw hstack
      rw [tm, huMem]
      exact Out.unch g C hx O p hw hstack
  apply knownRun_contract since (by unfold stepBound; omega)
  intro after
  unfold result
  have hscratch : ¬scratchSize m a.scratch < scratchNeed m a.type := by
    rw [Ssz.Proofs.Reference.DecodeWalk.scratchNeed_eq m a.type g.ent.1.2.2.2.2.2.2.2.1]
    exact scrOk g hp
  obtain ⟨v, _, hv, _⟩ := measureToWrite g.ent meas
  have hs : (root m a).sszSize = 0 := by rw [rootRec g.ent, nrZ g]; exact hvar
  rw [ite_eq_right hscratch, hv]
  dsimp only
  rw [ite_eq_left ⟨hs, small⟩]
  rfl

end Ssz.RISCV64.ssz_deserialize
