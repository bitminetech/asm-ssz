import SszProofs.RISCV64.ssz_deserialize.PubMeasurePair
import SszProofs.RISCV64.ssz_deserialize.WriteFinish

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event localAt)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.VL
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (Verdict)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem rawRejectTail {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    {xn J} {ca : Env} {out : CPU} {tr : List Event}
    (O : Out base e m a P xn J out tr ca) {c : Nat} (hw : rawMeasure m a = .error c)
    {imm : Addr} (listed : localAt (J + 4) = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 4 + 2 ≤ imageSpan) (hj : (J + 4) % 2 = 0) (ht : ofN (J + 4) + imm = ofN 0x1ba0) :
    ∃ t, Done base out t
      ([.fetch (base + ofN (J + 4)) 2, .fetch (base + ofN 0x1ba0) 2] ++ leaveAcc base 0x1c7c P.sp)
      (2 + 13) [] := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (rawMeasure m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  have h0 := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ hw
  have h64 : c < 2 ^ 64 := H ▸ (out.reg 10).isLt
  have h10 : out.reg 10 = ofN c := (reg_ofN _).trans (congrArg (BitVec.ofNat 64) H)
  have hTaken : Branch.taken .ne (ofN c) (0 : Addr) = true := by
    rw [show (0 : Addr) = ofN 0 from rfl, tkN h64 (by decide)]
    simp [h0]
  have br1 := brT (base := base) (c0 := out) (Tr := Tr2) (W := []) (R := viewA a P c)
    listed hJ hj rfl rfl hTaken ht
  have br2 := brT (base := base) (c0 := out) (Tr := Tr2) (W := []) (R := viewA a P c)
    at_120 (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) rfl rfl hTaken
    (T := 0x1c7c) (by decide)
  have st : St Tr2 base out (J + 4) [] (viewA a P c) out :=
    ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known_after O c h10⟩
  obtain ⟨u, seg, hu⟩ := (br1.trans br2) O.placed out st
  have huMem : u.mem = out.mem := hu.mem
  obtain ⟨t, tail, -⟩ := finishRestored g (callFacts g hp) (Auth.trans' O.auth hu.auth) hu.pc
    (hu.known 2 _ rfl) ((hu.frame 8 (by decide)).trans O.r8) ((hu.frame 27 (by decide)).trans O.r27)
    (fun k hk => by rw [huMem]; exact O.slots k hk)
  exact ⟨t, seg.done tail⟩

theorem tracePairRawReject {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {xn J} (pair : MeasurePair base e₁ e₂ m₁ m₂ a P xn J) {c : Nat} (hw : rawMeasure m₁ a = .error c)
    {imm : Addr} (listed : localAt (J + 4) = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 4 + 2 ≤ imageSpan) (hj : (J + 4) % 2 = 0) (ht : ofN (J + 4) + imm = ofN 0x1ba0) :
    TracePair base e₁ e₂ := by
  obtain ⟨ca₁, ca₂, out₁, out₂, tr₁, tr₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pair
  have hw₂ := (rawMeasure_same g₁ g₂ hp agree).trans hw
  obtain ⟨t₁, D₁⟩ := rawRejectTail g₁ hp O₁ hw listed hJ hj ht
  obtain ⟨t₂, D₂⟩ := rawRejectTail g₂ hp O₂ hw₂ listed hJ hj ht
  exact ⟨t₁, t₂, _, _, _, S₁.done D₁, S₂.done D₂⟩

end Ssz.RISCV64.ssz_deserialize
