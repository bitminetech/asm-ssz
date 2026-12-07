import SszProofs.ARM64.ssz_decode_value.PathFA
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue
open Ssz.Reference (u32At fieldVariable DState decFixedPass)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt)

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

def J41K : Prop :=
  ∀ u evs v stf k st, Core e m a u evs → evs.length ≤ 128 + k * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 6068 →
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf → k ≤ (nd m a).length →
    decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st →
    st.pos = stf.pos + (((fsl m a).take k).map (Ssz.Proofs.Reference.EncodeComposes.fw (D m a))).sum →
    st.pos ≤ endAddr m a →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) →
    u.mem.read64 (S0 e.state + 184#64) = BitVec.ofNat 64 (fa m a (nd m a).length) →
    u.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos →
    u.mem.read64 (S0 e.state + 176#64) = BitVec.ofNat 64 (fv m a k) →
    CurAt m a u st → StoresIn m a st → KeepsUnstored m a u st → DoneKeeping e m a stB

def J44K : Prop :=
  ∀ u evs v stf st, Core e m a u evs → evs.length ≤ 136 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 6208 → PS e m a v stf (nd m a).length st u → KeepsUnstored m a u st → DoneKeeping e m a stB

def J46K : Prop :=
  ∀ u evs v stf st, Core e m a u evs → evs.length ≤ 144 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 6240 → PS e m a v stf (nd m a).length st u → fv m a (nd m a).length ≠ 0 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) →
    u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fv m a (nd m a).length) → KeepsUnstored m a u st → DoneKeeping e m a stB

def J47K : Prop :=
  ∀ u evs v stf st (i : Nat) (hi : i < (fsl m a).length), Core e m a u evs →
    evs.length ≤ 160 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 6256 → PS e m a v stf (nd m a).length st u →
    (fsl m a).filter fieldVariable = (fsl m a)[i] :: ((fsl m a).drop (i + 1)).filter fieldVariable →
    fv m a (nd m a).length = fa m a i →
    u32At m (stf.pos + (fsl m a)[i].sszOffset) = st.pos - stf.pos →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stf.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.pos - stf.pos) →
    u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (fa m a i) → KeepsUnstored m a u st → DoneKeeping e m a stB

end
end Ssz.ARM64.ssz_decode_value
