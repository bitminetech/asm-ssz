import SszProofs.ARM64.ssz_encode_value.PubRefusalChecks
import SszProofs.ARM64.ssz_encode_value.PubCallTwo

/-! The native child call and the status branch on a refusing subvalue. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.Layout (HoldsU64 SlotRef slotAt)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem one_child_refusedW {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}
    {o j : Nat} {off branch : BitVec 64} {t : SlotRef} {pre : ByteArray}
    (he : entry m a) (A : Adm e m a) (ih : IHyp m a)
    (at_ : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o)
    (ho : Plain o) (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 4880)
    (ho' : Plain (o + 4)) (code' : instrAt (o + 4) = some (.cbz .W64 true (.gpr 0#5) branch))
    (tgt' : BitVec.ofNat 64 (o + 4) + branch = BitVec.ofNat 64 5820)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = slA e) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (slot : slotAt (cm u) (slA e).toNat = t) (cur : HoldsU64 (cm u) a.cursor (out m a + pre.size))
    (hc : ParentCall m a j t pre)
    (bad : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m j t = .ok bytes) :
    ∃ f finish inner,
      RefusedW e m a finish ((evs ++ (mkEvent e.sha (.bl off) u :: inner)) ++ [pev e.base (o + 4) (T0 e).sp]) ∧
      DWalk e.base e.sha 0 (cE e off u j m a).state f inner ∧
      entry (cm u) (cA m a e j) ∧ Adm (cE e off u j m a) (cm u) (cA m a e j) ∧
      encMeasure (cm u) (cA m a e j) < encMeasure m a := by
  obtain ⟨f, inner, bytes, ok, sg, ctx, regs, _, _, result, _, _, status, _, _, walk, en, adm, lt⟩ :=
    call_any_x he A ih at_.ctx pc ho code tgt x0 x1 x2 x3 slot cur hc
  cases ok with
  | true => exact False.elim (bad ⟨bytes, result.1⟩)
  | false =>
    have atf := at_.ext sg ctx (fun j hj => regs.kept j (by
      rcases hj with rfl | rfl | rfl <;> exact keptR_of (by decide)))
    obtain ⟨finish, H⟩ := child_refusalW atf regs.pc ho' code' tgt' status
    exact ⟨f, finish, inner, H, walk, en, adm, lt⟩

/-- A rejected child has the same reference verdict at both admissible entries. -/
theorem EntryPair.child_encode_eq {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (P : EntryPair e₁ e₂ m₁ m₂ a) {j : Nat} {t : SlotRef} {pre : ByteArray} (hc : ParentCall m₁ a j t pre) :
    Ssz.Reference.encodeValue (D m₂ a) m₂ j t = Ssz.Reference.encodeValue (D m₁ a) m₁ j t := by
  obtain ⟨valid, contained⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot P.he₁ hc
  exact Ssz.Proofs.Reference.Frame.encodeValue_frame_at P.he₁.1.1
    (fun q hq => (P.ag q (Or.inl (Or.inl hq))).symm) valid
    (fun q hq => (P.ag q (Or.inr (Or.inr (Or.inr (contained q hq))))).symm)

end Ssz.ARM64.ssz_encode_value
