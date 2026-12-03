import SszProofs.ARM64.ssz_get_generalized_index.Sim

/-!
One pass of the model loop of `ssz_get_generalized_index` against one turn of
`Ssz.Reference.gindexStep` (`iter_sim`), and the loop exit at the path end.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.GindexStep Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes
open Ssz.Proofs.Reference.MerkleSeq

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section

variable {m : Crypto.Baseline.Memory} {d path : Nat} {rd : BitVec 64 → BitVec 64} {K : Kc}

theorem rel_len {x1 x15 : BitVec 64} {i : Nat} {o : Bool} (hi : i < 2 ^ 64) (h : MRel x1 x15 i o) :
    MRel (x1 ||| shift64 x15 .LSR 63) ((x15 <<< 1) + 1#64) (i * 2 % 2 ^ 64 + 1) (o || decide (2 ^ 63 ≤ i)) ∧
      i * 2 % 2 ^ 64 + 1 < 2 ^ 64 := by
  have h1 := rel_list x1 x15 i o hi h true
  simp only [t51, nstep1, ite_true] at h1
  refine ⟨⟨h1.1, fun hz => ?_⟩, by omega⟩
  rw [h1.2 hz, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add]

theorem iter_sim (w : W m d path rd K) {st : GState} {dd : EthLib.Serialization.Ssz.Desc} {A : Nat}
    (hinv : Inv (descriptorAt m d) st dd A) {l : Lp} {k : Nat} (hl : LRel (descriptorAt m d) l st k)
    (hk : k < pathCount m path) :
    LoadsOk m d path (iter K rd l).1 ∧
      Corr (descriptorAt m d) k (iter K rd l).2
        (gindexStep (descriptorAt m d) st (stepAt m path k) (decide (k + 1 = pathCount m path))) := by
  have hcnt : pathCount m path < 2 ^ 64 := u64_lt _ _
  have fin : ¬K.x13.toNat ≤ l.x14.toNat := by
    rw [w.k13, hl.x14, bv_toNat _ hcnt, bv_toNat _ (by omega)]; omega
  have a4 : K.x12 + (l.x14 <<< 3) = BitVec.ofNat 64 (path + pathOffset m path + 8 * k) := by
    rw [hl.x14, step_addr w]
  have hslt : stepAt m path k < 2 ^ 64 := u64_lt _ _
  have v4 : rd (K.x12 + (l.x14 <<< 3)) = BitVec.ofNat 64 (stepAt m path k) := by
    rw [a4]; exact w.rd _ (step_rd w hk)
  unfold iter
  rw [if_neg fin]
  dsimp only
  rw [a4]
  cases hp : st.packed
  · -- inside a node
    have x3 : l.x3 = 0#64 := by rw [hl.x3, hp]; rfl
    have x11 := hl.x11 hp
    obtain ⟨_, _, hcase⟩ := hinv
    have hg : ∃ g, (descriptorAt m d).desc g st.node = some dd := by
      rcases hcase with ⟨h, _⟩ | ⟨_, h⟩
      · rw [hp] at h; cases h
      · exact h
    obtain ⟨g, hd⟩ := hg
    obtain ⟨n, hn⟩ := Ssz.Proofs.Reference.GindexTurn.desc_node _ _ _ _ hd
    have hlt := node_lt hn
    have hnr := nodeRec_eq hn
    obtain ⟨k1, k9⟩ := kind_range hd hn
    have hkind : n.kind < 2 ^ 64 := by omega
    have node0 : Rd m d path ((descriptorAt m d).nodeAddr st.node) := by simpa using node_rd w hlt 0 (by decide)
    have v5 : rd l.x11 = BitVec.ofNat 64 n.kind := by rw [x11, w.rd _ node0, ← hnr]; rfl
    rw [if_pos x3, v5, bv_toNat _ hkind]
    by_cases basic : n.kind ≤ 2
    · rw [if_pos basic, walk_noParts _ st _ _ (Or.inr (by rw [hnr]; exact basic))]
      refine ⟨?_, by decide, by decide, by decide⟩
      rw [x11]
      exact loadsOk_append (loadsOk_ps _) (loadsOk_cons_R (step_rd w hk) (loadsOk_cons_P (loadsOk_cons_R node0 (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil)))))
    rw [if_neg basic]
    have pre_ok : LoadsOk m d path (Ps [6760, 6764] ++ [R 6768 (BitVec.ofNat 64 (path + pathOffset m path + 8 * k)),
        P 6772, R 6776 l.x11, P 6780, P 6784, P 6788, P 6792]) := by
      rw [x11]; exact loadsOk_append (loadsOk_ps _) (loadsOk_cons_R (step_rd w hk) (loadsOk_cons_P (loadsOk_cons_R node0 (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil)))))))
    rw [w.rd _ (step_rd w hk), show u64At m (path + pathOffset m path + 8 * k) = stepAt m path k from rfl,
      bv_toNat _ hslt]
    have hkb : ¬(nodeRec (descriptorAt m d) st.node).kind ≤ kindBoolean := by rw [hnr]; exact basic
    by_cases len : stepAt m path k = 2 ^ 64 - 1
    · rw [if_pos len]
      have hsl : stepAt m path k = stepLength := len
      rw [hsl, walk_len _ st _ n hp hnr (show ¬n.kind ≤ kindBoolean from basic), ← lenK_list _ hkind]
      refine ⟨?_, ?_⟩
      · simp only [pre]
        apply loadsOk_append pre_ok
        unfold lenPath; dsimp only
        have : ∃ os, (lenK (BitVec.ofNat 64 n.kind)).1 = Ps os := by unfold lenK; split_ifs <;> exact ⟨_, rfl⟩
        obtain ⟨os, e⟩ := this
        split_ifs <;> (rw [e]; first | exact loadsOk_ps _ | exact loadsOk_append (loadsOk_ps _) (loadsOk_ps _))
      · simp only [pre]
        unfold lenPath; dsimp only
        have hlast : (l.x14 + 1#64 = K.x13) ↔ k + 1 = pathCount m path := by
          rw [hl.x14, w.k13, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add]
          exact bv_eq_iff _ _ (by omega) hcnt
        cases hL : (lenK (BitVec.ofNat 64 n.kind)).2
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by decide, by decide, by decide⟩
        · simp only [if_true]
          by_cases e : k + 1 = pathCount m path
          · rw [if_pos (hlast.mpr e)]
            simp only [e, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
            exact rel_len hl.idx hl.rel
          · rw [if_neg (fun h => e (hlast.mp h))]
            simp only [e, decide_false, Bool.not_false, if_true]
            exact ⟨by decide, by decide, by decide⟩
    · rw [if_neg len]
      have hs : stepAt m path k ≠ stepLength := len
      have hk3 : 3 ≤ n.kind := by omega
      obtain ⟨lo, co⟩ := pos_sim w hp hn hk3 k9 hl hs hslt (decide (k + 1 = pathCount m path))
      refine ⟨?_, ?_⟩
      · simp only [pre]; exact loadsOk_append pre_ok lo
      · simp only [pre]; exact co
  · -- inside a byte or bit leaf
    have x3 : l.x3 ≠ 0#64 := by rw [hl.x3, hp]; decide
    rw [if_neg x3, walk_noParts _ st _ _ (Or.inl hp)]
    exact ⟨loadsOk_append (loadsOk_ps _) (loadsOk_cons_R (step_rd w hk) (loadsOk_cons_P loadsOk_nil)), by decide, by decide, by decide⟩

end

end Ssz.ARM64.ssz_get_generalized_index
