import SszProofs.ARM64.ssz_encode_value.Cont4

/-!
Label 40: the pass 1 loop (`p1_all`), its end (`p1_done`, to the head of pass 2), and
`P2 k`, the head of label 46 (552) at field `k`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes)
open Ssz.Reference (nodeRec fieldRecs fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody varBefore varStep)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The head of label 46 at field `k`. -/
structure P2 (e : Env) (m : Bytes) (a : Args) (v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : At e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 5444
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = F25 m a
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fsl m a).length
  x27 : u.readReg64 (.gpr 27#5) = Oc m a
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (vB m a v k).size)
  out : writes m a = true → OutH (fun p => u.mem.read8 p) (out m a) (vB m a v k) (H2 (fsl m a) k)
  len : evs.length + Rs (fsl m a) (fsl m a).length ≤ 70 + 256 * encMeasure m a * (vB m a v k).size + Rs (fsl m a) k
  hk : k ≤ (fsl m a).length
  saved : SavedOut e m a u.mem

section
variable {e : Env} {m : Bytes} {a : Args}

theorem p1_all (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : State} {evs : List Event} (inv0 : P1 e m a v 0 u evs) :
    ∀ n, n ≤ (fsl m a).length → ∃ u' evs', P1 e m a v n u' evs'
  | 0, _ => ⟨u, evs, inv0⟩
  | n + 1, h => by
    obtain ⟨u', evs', i'⟩ := p1_all he A ih hb inv0 n (by omega)
    exact p1_step he A ih hb i' (by omega)

theorem p1_done (he : entry m a) (A : Adm e m a) {v : Nat} {u : State} {evs : List Event}
    (inv : P1 e m a v (fsl m a).length u evs) : ∃ u' evs', P2 e m a v 0 u' evs' := by
  have l := low0' he A
  have hn64 := (nd_lt he).2.2.1
  obtain ⟨u1, s1, c1, t1⟩ := p1_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, if_pos (Nat.le_refl _)] at t1
  obtain ⟨u2, s2, c2, r2⟩ := p2_init (ret := ret e) c1 t1.pc rfl
  have g : GoodE e m a ([pev e.base 5332 (T0 e).sp, pev e.base 5336 (T0 e).sp] ++ [pev e.base 5440 (T0 e).sp]) := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
    rcases hev with rfl | rfl | rfl <;> exact ok_pev l
  have ru : ∀ j : BitVec 5, j ≠ 28#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [r2.other j h, t1.regs]
  have m2 : u2.mem = u.mem := by rw [r2.mem, t1.mem]
  refine ⟨u2, _, ⟨inv.at_.ext (s1.trans s2) c2 g (fun j hj => ru j (by rcases hj with rfl | rfl | rfl <;> decide)),
    r2.pc, by rw [ru _ (by decide), inv.x22], by rw [ru _ (by decide), inv.x25], by rw [ru _ (by decide), inv.x26],
    by rw [ru _ (by decide), inv.x27], r2.val, ?_, ?_, ?_, Nat.zero_le _, by rw [m2]; exact inv.saved⟩⟩
  · rw [m2, vB_zero]; exact inv.cur
  · intro hw; rw [m2, vB_zero]
    exact outH_mono (inv.out hw) (fun i hn hh => hn (by obtain ⟨j, h1, h2⟩ := hh; exact ⟨j, Nat.zero_le _, h2⟩))
  · have hl := inv.len
    rw [vB_zero]
    have : Rs (fsl m a) 0 = 0 := by simp [Rs]
    rw [this]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem vB_ge {v k : Nat} : (fP m a v (fsl m a).length).size ≤ (vB m a v k).size := by
  rw [← vB_zero]
  unfold vB varBefore
  simp only [List.take_zero, List.foldl_nil]
  refine Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (fun o f => ?_) _ _
  unfold varStep; split
  · exact Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
      (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)
  · exact Nat.le_refl _

end

end Ssz.ARM64.ssz_encode_value
