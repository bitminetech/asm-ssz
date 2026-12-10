import SszProofs.ARM64.ssz_encode_value.Cont7
import SszProofs.ARM64.ssz_encode_value.ContChildRefusal
import SszProofs.ARM64.ssz_encode_value.RefusalSpec

/-! The container's first rejected variable field is reached after the exact
fixed pass and a prefix of successful variable-field iterations. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem p2_prefix {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (ih : IHyp m a) {v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {s : State} {tr : List Event} (inv : P2 e m a v 0 s tr) :
    ∀ k, k ≤ (fsl m a).length →
      (∀ j, j < k → ∀ hj : j < (fsl m a).length, FieldAccepted m a v j hj) →
      ∃ t L, P2 e m a v k t L
  | 0, _, _ => ⟨s, tr, inv⟩
  | k + 1, h, good => by
    obtain ⟨t, L, prev⟩ := p2_prefix he A ih hb inv k (by omega) (fun j hj hJ => good j (by omega) hJ)
    have hk : k < (fsl m a).length := by omega
    exact p2_step_accepted he A ih hb prev hk (good k (by omega) hk)

theorem cont_refused {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    (ih : IHyp m a) (refuses : ¬Accepted m a)
    {v : Nat} {s : State} {tr : List Event} (at_ : At e m a s tr)
    (pc : s.pc = e.base + BitVec.ofNat 64 5308)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (mem : s.mem = M1 e m a) (len : tr.length ≤ 40) : ∃ f L, Refused e m a f L := by
  classical
  let bad (k : Nat) := ∃ hk : k < (fsl m a).length, ¬FieldAccepted m a v k hk
  have exists_bad : ∃ k, bad k := by
    by_contra allGood
    apply refuses
    apply accepted_fields he hb
    intro k hk
    by_contra h
    exact allGood ⟨k, hk, h⟩
  let k := Nat.find exists_bad
  obtain ⟨hk, fails⟩ : bad k := Nat.find_spec exists_bad
  have earlier (j : Nat) (hj : j < k) (hJ : j < (fsl m a).length) : FieldAccepted m a v j hJ := by
    by_contra h
    exact Nat.find_min exists_bad hj ⟨hJ, h⟩
  obtain ⟨x, L, init⟩ := cont_ready he A ih at_ pc x22 hb mem len
  obtain ⟨y, L2, state⟩ := p2_prefix he A ih hb init k (by omega) earlier
  have hv : Ssz.Reference.fieldVariable ((fsl m a)[k]'hk) = true := by
    by_contra no
    exact fails (fun h => False.elim (no h))
  by_cases fit : (vB m a v k).size < 2 ^ 32
  · apply p2_child_refusal he A ih hb state hk hv fit
    intro good
    exact fails (fun _ => ⟨fit, good⟩)
  · exact p2_offset_refusal he A hb state hk hv (by omega)

end Ssz.ARM64.ssz_encode_value
