import SszProofs.ARM64.ssz_level_root.Af
import SszProofs.ARM64.ssz_hash_pair.Equal

/-!
`ssz_level_root`: the BL to `ssz_hash_pair` (1176) and the whole callee, from
`ssz_hash_pair.equal`, when a length is mixed in.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The argument registers of the call of `ssz_hash_pair`, for the length bytes at `x`. -/
theorem hp_args {t : State} {a : LevelRoot.Args} {xN : Nat} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 xN)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out) :
    ∀ i (h : i < (ssz_hash_pair.argList (LevelRootCall.hpArgs a xN)).length),
      t.readReg64 (x i) = BitVec.ofNat 64 (ssz_hash_pair.argList (LevelRootCall.hpArgs a xN))[i] := by
  intro i hi
  simp only [ssz_hash_pair.argList, LevelRootCall.hpArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem hp_fit {a : LevelRoot.Args} {xN : Nat} (f1 : a.ctx < 2 ^ 64) (f2 : a.out < 2 ^ 64) (hx : xN < 2 ^ 64) :
    ∀ v ∈ ssz_hash_pair.argList (LevelRootCall.hpArgs a xN), v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_hash_pair.argList, LevelRootCall.hpArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact hx
  · exact f2

theorem hp_len (a : LevelRoot.Args) (xN : Nat) : (ssz_hash_pair.argList (LevelRootCall.hpArgs a xN)).length ≤ 30 := by
  simp only [ssz_hash_pair.argList, List.length_cons, List.length_nil]; omega

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args} {ret : BitVec 64}

/-- The length bytes and the stores before the BL are stack bytes. -/
theorem mix_byte (he : LevelRoot.entry m a) (A : Adm e m a) (M : Arm64.Memory) (v : BitVec 64) {p : BitVec 64}
    (h : ¬stack e p) : (mixMem M (S0 e.state) v).read8 p = M.read8 p := by
  have st : ∀ c, c + 8 ≤ 144 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 p := fun c hc hw =>
    h (frame_within he A hc hw)
  unfold mixMem
  rw [read8_write64_out _ _ _ _ (by
      have e1 : S0 e.state + 128#64 + 8#64 = S0 e.state + BitVec.ofNat 64 136 := by rw [BitVec.add_assoc]; rfl
      rw [e1]; exact st 136 (by omega)),
    read8_write64_out _ _ _ _ (st 128 (by omega)), read8_write64_out _ _ _ _ (st 120 (by omega)),
    read8_write64_out _ _ _ _ (st 112 (by omega))]

theorem mix_setup_gen (he : LevelRoot.entry m a) (A : Adm e m a) {M : Bytes}
    (kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → M p = m p)
    (hx : rootAt M (xA e.state) = LevelRootCall.mixWordOf (LevelRoot.D m a) (LevelRoot.L m a))
    (hout : rootAt M a.out = dataRoot (LevelRoot.D m a) m (valueFuel (LevelRoot.D m a)) (LevelRoot.L m a)) :
    LevelRootCall.MixSetup m M a (xA e.state) := by
  have r := room he A
  have hxN := xA_toNat r.1
  have al := A.spAligned
  have shF : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := he.1.2.2.2.2.2.1.2.1
  have ctxF : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have notR : ∀ p, Ssz.Layout.Within (xA e.state) 32 p → stack e p := fun p hp => by
    unfold Ssz.Layout.Within at hp; rw [stack_iff A]; have := (bound he).2.1; omega
  have rd : ∀ p, LevelRoot.readable m a p → ¬LevelRoot.writable m a p → M p = m p := fun p hr hw =>
    kept0 p hw (notStack A (Or.inl hr))
  refine ⟨fun i hi => ?_, fun i hi => ?_, ⟨?_, ?_⟩, ?_, hx, hout⟩
  · have hp : Ssz.Layout.Within a.ctx 64 (addr (a.ctx + i)) := by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact (rd _ (Or.inl (Or.inr (Or.inl hp))) (shared_notW he (Or.inl hp)))
  · have hp : Ssz.Layout.Within (ctxSha m a.ctx) 24 (addr (ctxSha m a.ctx + i)) := by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hp' : Ssz.Layout.Within (ctxSha m a.ctx) 88 (addr (ctxSha m a.ctx + i)) := by
      unfold Ssz.Layout.Within at hp ⊢; omega
    exact (rd _ (Or.inl (Or.inr (Or.inr (Or.inl hp')))) (shared_notW he (Or.inr hp)))
  · rw [hxN]; omega
  · unfold Fits; rw [hxN]; have := e.state.sp.isLt; omega
  · apply MerkleRec.apart_of_disjoint (by rw [hxN]; have := e.state.sp.isLt; omega) shF (by omega) (by omega)
    intro p h1 h2
    exact notStack A (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h2))))) (notR p h1)

/-- The call memory of the hash call when the length was written (mixin 1). -/
theorem mix_setup (he : LevelRoot.entry m a) (A : Adm e m a) (hm1 : (LevelRoot.L m a).mixin = 1) {f : State}
    (kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → f.mem.read8 p = m p)
    (out : rootAt (fun p => f.mem.read8 p) a.out =
      dataRoot (LevelRoot.D m a) m (valueFuel (LevelRoot.D m a)) (LevelRoot.L m a)) :
    LevelRootCall.MixSetup m (fun p => (mixMem f.mem (S0 e.state)
      (BitVec.ofNat 64 (LevelRoot.L m a).length)).read8 p) a (xA e.state) := by
  refine mix_setup_gen he A (fun p hw hs => by rw [mix_byte he A _ _ hs, kept0 p hw hs]) ?_ ?_
  · unfold LevelRootCall.mixWordOf
    rw [if_pos hm1, mixMem_eq]
    exact rootAt_mixin _ _ _ (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.level + 56))
  · rw [← out]
    apply rootAt_congr
    intro i hi
    have hoF : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.1.2
    have hp : Ssz.Layout.Within a.out 32 (addr (a.out + i)) := by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact mix_byte he A _ _ (notStack A (Or.inr (Or.inl hp)))

end

end Ssz.ARM64.ssz_level_root
