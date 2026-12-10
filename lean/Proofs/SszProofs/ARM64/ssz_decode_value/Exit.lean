import SszProofs.ARM64.ssz_decode_value.ProAt

/-!
The refusal end of the body from `Core`, for every path group:

- `done_err`: from a refusal exit of the table (`refusals`, `mov x0, #code; b 280`).
- `done_unordered`: from 8456 (`OFFSET_UNORDERED`, falls into 280).
- `done_here`: at 280 (8460) with X0 = the code (a child's refusal, `cbnz x0`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

theorem good_pev1 (A : Adm e m a) (o : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) [pev e.base o (T0 e).sp] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ownOk_plainEvent (low0 A)

theorem good_pev2 (A : Adm e m a) (o o' : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [pev e.base o (T0 e).sp, pev e.base o' (T0 e).sp] :=
  (good_pev1 A o).append (good_pev1 A o')

/-- At 280 with X0 = the code of a refused walk. -/
theorem done_here {c : Nat} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 8460)
    (h0 : (u.readReg64 (x 0)).toNat = c) (hw : wv m a = .error c) (hl : evs.length + 16 ≤ stB m a) :
    Done e m a stB :=
  Or.inr ⟨u, evs, c, ⟨core.seg, core.ctx, pc, core.good, hw, h0, core.x21, core.saved, hl⟩⟩

/-- From a refusal exit of the table. -/
theorem done_err {o c : Nat} (A : Adm e m a) (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o)
    (hr : (o, c) ∈ refusals) (hw : wv m a = .error c) (hl : evs.length + 18 ≤ stB m a) : Done e m a stB := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse (ret := ret e) hr core.ctx pc rfl
  have core' : Core e m a v (evs ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) :=
    { seg := core.seg.trans sg, ctx := cv, good := core.good.append (good_pev2 A o (o + 4)),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.saved k hk,
      slotP := by rw [mv]; exact core.slotP, slotForm := by rw [mv]; exact core.slotForm }
  exact done_here core' pv x0v hw (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

/-- From 8456 (`OFFSET_UNORDERED`). -/
theorem done_unordered (A : Adm e m a) (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 8456)
    (hw : wv m a = .error 8) (hl : evs.length + 17 ≤ stB m a) : Done e m a stB := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse_unordered (ret := ret e) core.ctx pc rfl
  have core' : Core e m a v (evs ++ [pev e.base 8456 (T0 e).sp]) :=
    { seg := core.seg.trans sg, ctx := cv, good := core.good.append (good_pev1 A 8456),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.saved k hk,
      slotP := by rw [mv]; exact core.slotP, slotForm := by rw [mv]; exact core.slotForm }
  exact done_here core' pv x0v hw (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

end

end Ssz.ARM64.ssz_decode_value
