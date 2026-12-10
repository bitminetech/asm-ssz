import SszProofs.ARM64.ssz_decode_value.PubDef
import SszProofs.ARM64.ssz_decode_value.Done
import SszProofs.ARM64.ssz_decode_value.Exit

/-!
The refusal end of the pair proofs, without the step count. `DoneErr` (Done.lean) has a field
`len : evs.length + 16 ≤ stB m a`; the pair label facts (`At5276` ..) do not bound `evs`, so no group
of the pair proof can build a `DoneErr`. `DoneErrA` is `DoneErr` without that field; `TailErrA` is
`TailErrP` for it. (The step count plays no part in the walk to the RET.)

- `DoneErrA`, `TailErrA`.
- `err_exit`: from a refusal exit of the table to label 280.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at label 280 (8460) of one refused call, X0 the refusal code `c` (`DoneErr` without `len`). -/
structure DoneErrA (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (c : Nat) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 8460
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  walk : wv m a = .error c
  code : (u.readReg64 (x 0)).toNat = c
  cur : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor
  saved : ∀ k, k < 16 → u.mem.read8 (S0 e.state + 128#64 + BitVec.ofNat 64 k) =
    m (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k)

/-- Label 280 to the RET, both runs, from `DoneErrA` (`TailErrP` without the step count). -/
def TailErrA : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → ∀ u₁ evs₁ u₂ evs₂ c,
    DoneErrA e₁ m₁ a u₁ evs₁ c → DoneErrA e₂ m₂ a u₂ evs₂ c → RestTwo e₁ e₂ u₁ u₂

section
variable {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

/-- From a refusal exit of the table (`mov x0, #c; b 280`) to label 280. -/
theorem err_exit {o c : Nat} (A : Adm e m a) (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o)
    (hr : (o, c) ∈ refusals) (hw : wv m a = .error c) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp] ∧
      DoneErrA e m a v (evs ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) c := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse (ret := ret e) hr core.ctx pc rfl
  have core' : Core e m a v (evs ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) :=
    { seg := core.seg.trans sg, ctx := cv, good := core.good.append (good_pev2 A o (o + 4)),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.saved k hk,
      slotP := by rw [mv]; exact core.slotP, slotForm := by rw [mv]; exact core.slotForm }
  exact ⟨v, sg, core'.seg, core'.ctx, pv, core'.good, hw, x0v, core'.x21, core'.saved⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
