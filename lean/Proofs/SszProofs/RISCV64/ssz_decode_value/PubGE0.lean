import SszProofs.RISCV64.ssz_decode_value.PubGBm
import SszProofs.RISCV64.ssz_decode_value.PubGC1
import SszProofs.RISCV64.ssz_decode_value.PathE18
import SszProofs.RISCV64.ssz_decode_value.PubSelf4
import SszProofs.RISCV64.ssz_decode_value.PubGA4
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! Agreement for two runs of group E, including element descriptors and encoded offsets. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

open Ssz.RISCV64.SailRun (imageSpan)

local notation "ofN" => BitVec.ofNat 64

section
variable {C : Call} (g : Good C)
include g

theorem ldCurX {N kw : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm : Addr} {k : Nat} {val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, kw⟩))) (hN : N + kw ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0)
    (hb : R b = some (cur C)) (himm : imm = ofN k) (hk : k + 8 ≤ 16) (h8 : k % 8 = 0)
    (rv : ∀ mem, M mem → mem.read64 (cur C + ofN k) = val) :
    RunC C N R M (N + kw) (Function.update R dst (some val)) M 1 := by
  have q := g.qCur hk false
  simp only [Bool.false_eq_true, if_false] at q
  exact RunC.f2 (ssz_encode_value.E.ld listed hN even hd0 hb
    (by rw [himm]; exact g.curAl hk h8) (by rw [himm]; exact g.curR hk)
    (fun mem h => by rw [himm]; exact rv mem h)) (by rw [himm]; exact q)

end

end Ssz.RISCV64.ssz_decode_value

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr cnt vE)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.Proofs.Reference.DecodeAgree (EncSame)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {C₁ C₂ : Call}

theorem Agree2.D_same (g : Good C₁) (h : Agree2 C₁ C₂) : Ssz.Proofs.Reference.Frame.DescSame (D C₁.m C₁.a) (D C₂.m C₂.a) := by
  have e1 : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
  rw [e1]; exact (Agree2.nums g h).1

theorem Agree2.nodeAddr (g : Good C₁) (h : Agree2 C₁ C₂) (j : Nat) :
    (D C₂.m C₂.a).nodeAddr j = (D C₁.m C₁.a).nodeAddr j := by
  have := (Agree2.D_same g h)
  unfold Ssz.Layout.Descriptor.nodeAddr
  rw [this.base, this.nodesOffset]

theorem Agree2.eAddr (g : Good C₁) (h : Agree2 C₁ C₂) : eAddr C₂ = eAddr C₁ := by
  unfold PathE.eAddr; rw [Agree2.nodeAddr g h, Agree2.nd g h]

theorem Agree2.en (g : Good C₁) (h : Agree2 C₁ C₂) (hs : (ssz_decode_value.nd C₁).kind = kindVector ∨ (ssz_decode_value.nd C₁).kind = kindList) :
    en C₂ = en C₁ := by
  unfold PathE.en
  rw [Agree2.nd g h]
  exact Ssz.Proofs.Reference.Frame.nodeRec_same (Agree2.D_same g h) (PathE.Good.elemLtE g hs)

theorem Agree2.cnt (g : Good C₁) (h : Agree2 C₁ C₂) (hs : (ssz_decode_value.nd C₁).kind = kindVector ∨ (ssz_decode_value.nd C₁).kind = kindList) :
    cnt C₂ = cnt C₁ := by
  unfold PathE.cnt; rw [Agree2.scope g h, Agree2.en g h hs]

theorem Agree2.vE (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h30 : Is30 C₁)
    (k1 : (ssz_decode_value.nd C₁).kind ≠ kindContainer) (k2 : (ssz_decode_value.nd C₁).kind ≠ kindByteList) (k3 : (ssz_decode_value.nd C₁).kind ≠ kindBitList) :
    vE C₁ = vE C₂ := by
  have e := Agree2.decPart g₁ h h30
  have n := Agree2.nd g₁ h
  unfold verd30 at e
  rw [PathE.decPart_elems g₁ k1 k2 k3, PathE.decPart_elems g₂ (by rw [n]; exact k1) (by rw [n]; exact k2)
    (by rw [n]; exact k3)] at e
  exact e

/-- The u32 of the encoding agrees. -/
theorem agr_readLE (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x + 4 ≤ endAddr C₁.m C₁.a) : readLE C₂.m x 4 = readLE C₁.m x 4 := by
  rw [PathE.u32_eq, PathE.u32_eq, agr_byteAt g h (x := x) h1 (by omega), agr_byteAt g h (x := x + 1) (by omega) (by omega),
    agr_byteAt g h (x := x + 2) (by omega) (by omega), agr_byteAt g h (x := x + 3) (by omega) (by omega)]

theorem agr_u32 (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x + 4 ≤ endAddr C₁.m C₁.a) : u32At C₂.m x = u32At C₁.m x := agr_readLE g h h1 h2

theorem decodeEncSame (gp : GoodPair C₁ C₂) :
    EncSame C₁.m C₂.m (pos C₁.m C₁.a) (endAddr C₁.m C₁.a) := by
  obtain ⟨hp, he, -⟩ := PathE.Good.encFitE gp.g₁
  exact Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => gp.agree.mem p (Or.inr (Or.inr (Or.inr (Or.inr hp))))) (by omega)

theorem varTable_same (gp : GoodPair C₁ C₂) :
    varTable C₂.m (nd C₂) (scope C₂.m C₂.a) (endAddr C₂.m C₂.a) (pos C₂.m C₂.a) =
    varTable C₁.m (nd C₁) (scope C₁.m C₁.a) (endAddr C₁.m C₁.a) (pos C₁.m C₁.a) := by
  have g := gp.g₁
  have h := gp.agree
  rw [Agree2.nd g h, Agree2.scope g h, Agree2.endAddr g h, Agree2.pos g h]
  exact Ssz.Proofs.Reference.DecodeAgree.varTable_mem (decodeEncSame gp) _ _ _ (le_refl _)
    (fun hv => Nat.ne_of_gt (PathE.Good.vecLenE g hv).1)

theorem checkOffsets_same (gp : GoodPair C₁ C₂) {count : Nat}
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) :
    checkOffsets C₂.m (pos C₂.m C₂.a) (scope C₂.m C₂.a) count =
    checkOffsets C₁.m (pos C₁.m C₁.a) (scope C₁.m C₁.a) count := by
  have g := gp.g₁
  have h := gp.agree
  rw [Agree2.pos g h, Agree2.scope g h]
  exact Ssz.Proofs.Reference.DecodeAgree.checkOffsets_mem (decodeEncSame gp) _ _ _ (le_refl _) tf


end

end Ssz.RISCV64.ssz_decode_value.Pub
