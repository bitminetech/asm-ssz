import SszProofs.ARM64.ssz_deserialize.Final

/-!
`ssz_deserialize`: facts that turn the root node and the count into the register
facts of the CBZ chain, and the refusing path (a fixed-size root that is neither a
container nor a vector, with a count that is not `ssz_size`): label 89 with X0 = COUNT or
TRUNCATED.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro h; rw [h]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem root_lt (he : entry m a) : (rootNode m a.type).kind < 2 ^ 64 ∧ (rootNode m a.type).sszSize < 2 ^ 64 ∧
    (rootNode m a.type).memSize < 2 ^ 64 := by
  rw [rootNode_eq he]
  exact ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _,
    Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _⟩

theorem cnt_lt (he : entry m a) : byteListCount m a.serialized < 2 ^ 64 := by
  have := (bl_facts he).2; omega

theorem szz_ne (he : entry m a) (A : Adm e m a) (h : (rootNode m a.type).sszSize ≠ 0) : szz e.state ≠ 0#64 := by
  intro h'
  rw [szz_val he A, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    ofNat_eq_iff (root_lt he).2.1 (by norm_num)] at h'
  exact h h'

theorem szz_zero (he : entry m a) (A : Adm e m a) (h : (rootNode m a.type).sszSize = 0) : szz e.state = 0#64 := by
  rw [szz_val he A, h]

theorem fix_args (he : entry m a) (A : Adm e m a)
    (k : ¬((rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize)) :
    kindW e.state = 9#64 ∨ kindW e.state = 7#64 ∨ cnt e.state = szz e.state := by
  by_contra hc
  push_neg at hc
  obtain ⟨h9, h7, hc'⟩ := hc
  apply k
  refine ⟨fun h => h9 ?_, fun h => h7 ?_, fun h => hc' ?_⟩
  · rw [kindW_val he A, h]; rfl
  · rw [kindW_val he A, h]; rfl
  · rw [cnt_val he A, szz_val he A, h]

theorem refuse_args (he : entry m a) (A : Adm e m a)
    (k : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize) :
    kindW e.state ≠ 9#64 ∧ kindW e.state ≠ 7#64 ∧ cnt e.state ≠ szz e.state := by
  have rl := root_lt he
  refine ⟨fun h => k.1 ?_, fun h => k.2.1 ?_, fun h => k.2.2 ?_⟩
  · rw [kindW_val he A, show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, ofNat_eq_iff rl.1 (by norm_num)] at h
    exact h
  · rw [kindW_val he A, show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ofNat_eq_iff rl.1 (by norm_num)] at h
    exact h
  · rw [cnt_val he A, szz_val he A, ofNat_eq_iff (cnt_lt he) rl.2.1] at h
    exact h

theorem kind3_iff (he : entry m a) (A : Adm e m a) :
    kindW e.state = 3#64 ↔ (rootNode m a.type).kind = kindByteVector := by
  rw [kindW_val he A, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ofNat_eq_iff (root_lt he).1 (by norm_num)]
  rfl

theorem mF_outside_scratch (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hw : ¬scratchBytes m a.scratch p) (hs : ¬stack e p) : mF e p = m p := by
  have b := big_size he big
  rw [mF_byte he A big hs ?_, A.memory]
  intro c h1 h2 hww
  apply hw
  unfold scratchBytes
  unfold Ssz.Layout.Within at hww ⊢
  omega

/-- The refusing path: label 89 with the COUNT or TRUNCATED status. -/
theorem at89_refuse_trace (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {ret : BitVec 64}
    (fx : (rootNode m a.type).sszSize ≠ 0)
    (k : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (hb : SetB e.base e.state u) :
    ∃ t, Seg e.base e.sha ret u t (fixRefuseEvents e.base e.state) ∧
      (fixRefuseEvents e.base e.state).length ≤ 12 ∧ GoodH e m a (fixRefuseEvents e.base e.state) ∧ At89C e m a t := by
  have ra := refuse_args he A k
  obtain ⟨t, pc, ct, p89, mem, sp, kp, x0⟩ := fix_refuse_trace (ret := ret) (P := OK e m a) c hb (fun o => ok_pev A)
    (szz_ne he A fx) ra.1 ra.2.1 ra.2.2
  obtain ⟨sg, l, g⟩ := good_of_pcTrace pc
  refine ⟨t, sg, l, g, ⟨ct, p89, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [kp 22#5 (by decide) (by decide), hb.x22]
  · rw [kp 19#5 (by decide) (by decide), hb.x19]
  · rw [kp 20#5 (by decide) (by decide), hb.x20]
  · rw [kp 21#5 (by decide) (by decide), hb.x21]
  · intro p hw hs
    rw [mem, hb.mem, memB_eq]
    exact mF_outside_scratch he A big hw hs
  · intro p _
    rw [mem, hb.mem, memB_eq]
  · rw [top_fix_refuse he fx k]
    simp only []
    rw [x0]
    by_cases h3 : (rootNode m a.type).kind = kindByteVector
    · rw [if_pos ((kind3_iff he A).mpr h3), if_pos h3]
      exact ⟨rfl, by decide⟩
    · rw [if_neg (fun h => h3 ((kind3_iff he A).mp h)), if_neg h3]
      exact ⟨rfl, by decide⟩

theorem at89_refuse (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {ret : BitVec 64}
    (fx : (rootNode m a.type).sszSize ≠ 0)
    (k : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (hb : SetB e.base e.state u) :
    ∃ t L, Seg e.base e.sha ret u t L ∧ L.length ≤ 12 ∧ GoodH e m a L ∧ At89C e m a t := by
  obtain ⟨t, seg, len, good, at89⟩ := at89_refuse_trace he A big fx k c hb
  exact ⟨t, _, seg, len, good, at89⟩

end

end Ssz.ARM64.ssz_deserialize
