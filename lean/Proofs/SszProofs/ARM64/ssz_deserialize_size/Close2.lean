import SszProofs.ARM64.ssz_deserialize_size.Close1

/-!
`ssz_deserialize_size`: `OwnOk` of each kind of own access, and `Good` of the head and
setup traces.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

abbrev GoodH (e : Env) (m : Bytes) (a : Args) (L : List Event) : Prop :=
  Good e (readable m a) (writable m a) spec.callees 4384 L

theorem ok_desc (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size)
    {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rT e.state + BitVec.ofNat 64 k)) := by
  rw [rT_add A]; exact ok_rd A (desc_fit he hk) (desc_rd hk)

theorem ok_node (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (nodeA e.state + BitVec.ofNat 64 k)) := by
  have hn := node_in he
  have hf := (dfacts he).2.1
  rw [nodeA_val he A, ofNat_add64]
  exact ok_rd A (by omega) (node_rd he hk)

theorem ok_bl (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 24) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rB e.state + BitVec.ofNat 64 k)) := by
  have bl := bl_facts he
  rw [reg1 A, ofNat_add64]
  exact ok_rd A (by omega) (fun p hp => bl_rd hk p hp)

theorem ok_size (he : entry m a) (A : Adm e m a) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) false (rS e.state + BitVec.ofNat 64 0)) := by
  have hf := scr_fit he
  rw [BitVec.add_zero, reg2 A]
  exact ok_rd A (by omega) (fun p hp => Or.inr (Or.inr (Or.inr hp)))

theorem ok_scrW (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) {base : BitVec 64} {o : Nat} {w : Bool} :
    OK e m a (aev base o (S0 e.state) w (BitVec.ofNat 64 (a.scratch + k))) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  exact ownOk_aev (S0_dist A) fun p hp => by
    have h := (within_nat_iff (by omega) p).mp hp
    have hw : writable m a p := by right; unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
    exact Or.inr (Or.inr ⟨fun _ => hw, fun _ => Or.inr hw⟩)

theorem ok_cA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : 96 + k + 8 ≤ 144) {base : BitVec 64} {o : Nat} {w : Bool} :
    OK e m a (aev base o (S0 e.state) w (cA e.state + BitVec.ofNat 64 k)) := by
  rw [cA_add, reg2 A, ofNat_add64]; exact ok_scrW he A big hk

theorem ok_hA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : 8 + k + 8 ≤ 144) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (hA e.state + BitVec.ofNat 64 k)) := by
  rw [hA_add, reg2 A, ofNat_add64]; exact ok_scrW he A big hk

theorem good_pev (A : Adm e m a) (o : Nat) : GoodH e m a [pev e.base o (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  subst hev
  exact ok_pev A

theorem good_head (he : entry m a) (A : Adm e m a) : GoodH e m a (headTr e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [headTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_desc he A (k := 40) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_size he A
  · exact ok_node he A (k := 64) (by omega)
  · exact ok_pev A

theorem good_setA (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodH e m a (setTrA e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [setTrA, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 0) (by omega)
  · exact ok_desc he A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 8) (by omega)
  · exact ok_cA he A big (k := 16) (by omega)
  · exact ok_cA he A big (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 32) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 0) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 16) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 40) (by omega)

theorem good_setB (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodH e m a (setTrB e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [setTrB, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_bl he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_bl he A (k := 16) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 24) (by omega)
  · exact ok_frame A (c := 128) (by omega)
  · exact ok_frame A (c := 96) (by omega)
  · exact ok_frame A (c := 104) (by omega)
  · exact ok_frame A (c := 120) (by omega)
  · exact ok_node he A (k := 0) (by omega)
  · exact ok_node he A (k := 24) (by omega)

/-- `Pc` pieces of own events are `Good`. -/
theorem good_of_pc {ret : BitVec 64} {n : Nat} {u t : State} (h : Pc e.base e.sha ret (OK e m a) n u t) :
    ∃ L, Seg e.base e.sha ret u t L ∧ L.length ≤ n ∧ GoodH e m a L := by
  obtain ⟨L, s, l, p⟩ := h
  exact ⟨L, s, l, good_of_own p⟩

theorem good_of_pcTrace {ret : BitVec 64} {n : Nat} {u t : State} {L : List Event}
    (h : PcTrace e.base e.sha ret (OK e m a) n u t L) :
    Seg e.base e.sha ret u t L ∧ L.length ≤ n ∧ GoodH e m a L :=
  ⟨h.1, h.2.1, good_of_own h.2.2⟩

end

end Ssz.ARM64.ssz_deserialize_size
