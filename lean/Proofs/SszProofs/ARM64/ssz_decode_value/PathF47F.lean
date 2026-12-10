import SszProofs.ARM64.ssz_decode_value.PathF47E

/-!
Group (f), label 49: the bodies loop (7608 to 7760).

- `stopOf_lt64`, `bud_d`: the end of a span is below 2^64; the step budget of one iteration.
- `LS.call`: `LS` after a child call.
- `dc6460`: the `DE_CHILD` words of label 49.
- `bodies_loop`: from 7608 at the variable field `i` (number `k`) to `Done`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies decStep)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq fields_bodies step_fields)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem stopOf_lt64 (m : Bytes) (e sc : Nat) (V : List TypeField) (k : Nat) (h : sc < 2 ^ 64) :
    stopOf m e sc V k < 2 ^ 64 := by
  unfold stopOf
  split
  · exact h
  · rename_i g _
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (e + g.sszOffset)
    omega

/-- The budget of the iterations from `i` to `i + d`, `d ≥ 1`. -/
theorem bud_d (L i d C E T : Nat) (hd : 1 ≤ d) (hdL : i + d ≤ L)
    (hT : E + (L - i) * (C + 40) + 64 ≤ T) :
    E + 6 * d + 29 + C + 16 ≤ T ∧ E + 6 * d + 29 + C + 32 ≤ T ∧
      E + 6 * d + 28 + C + (L - (i + d)) * (C + 40) + 64 ≤ T := by
  have h1 : (L - i) * (C + 40) = d * (C + 40) + (L - (i + d)) * (C + 40) := by
    rw [← Nat.add_mul]; congr 1; omega
  have h2 : d * (C + 40) = d * C + d * 40 := Nat.mul_add _ _ _
  have h3 : C ≤ d * C := Nat.le_mul_of_pos_left C (by omega)
  omega

theorem loc_in128 {c : Nat} (h1 : 128 ≤ c) (h2 : c + 8 ≤ 192) (k : Nat) (hk : k < 8) {e : Env} :
    Within (S0 e.state + 128#64) 64 (S0 e.state + BitVec.ofNat 64 c + BitVec.ofNat 64 k) := by
  unfold Within; bv_omega

/-- The `DE_CHILD` words of label 49. -/
theorem dc6460 : DeCode 7708 10#5 22#5 0#16 27#5 24#5 :=
  ⟨i7708, i7712, i7716, i7720, i7724, i7728, i7732, i7736, i7740⟩

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `LS` after a child call that kept X22 and X25 and the frame from `S0 + 128`. -/
theorem LS.call {v w : Nat} {stf s1 st st'' : DState} {u g : State} (p : LS e m a v stf s1 st w u)
    (r : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ q, Within (S0 e.state + 128#64) 64 q → g.mem.read8 q = u.mem.read8 q)
    (cur : CurAt m a g st'') (so : StoresIn m a st'') : LS e m a v stf s1 st'' w g := by
  have l : ∀ c, 128 ≤ c → c + 8 ≤ 192 →
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
    fun c h1 h2 => read64_congr fun k hk => fr _ (loc_in128 h1 h2 k hk)
  exact ⟨p.hF, p.pass, p.pos, p.pe, by rw [r _ (Or.inl rfl)]; exact p.x22, by rw [r _ (Or.inr rfl)]; exact p.x25,
    by rw [l 184 (by omega) (by omega)]; exact p.l184, by rw [l 168 (by omega) (by omega)]; exact p.l168,
    by rw [l 176 (by omega) (by omega)]; exact p.l176, cur, so⟩

end

end Ssz.ARM64.ssz_decode_value
