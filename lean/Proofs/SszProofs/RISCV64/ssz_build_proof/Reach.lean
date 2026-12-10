import SszProofs.RISCV64.ssz_build_proof.TreeRun
import SszProofs.Reference.BuildProofWalk
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.CallSiteMeasure
import SszProofs.Reference.CallSiteBounds

/-! `ssz_build_proof`: the outcome of a run from a level (`Reach`): for a reference result `.ok
nodes`, label 70 with the nodes appended; for `.error c`, LEAVE with status `c`. Composition
lemmas, and the reference child level (`childRef`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Reference (valueLevel childLevel childLevelWalk)
open Ssz.Contract.L0 (WalkOf LevelOf)

local notation "ofN" => BitVec.ofNat 64

/-- The outcome of a run from `u` in pass `P` with the nodes `acc` written before. -/
def Reach (b : Nat) (e : Env) (m : Bytes) (a : Args) (P : Nat) (acc : List ByteArray)
    (r : Except Nat (List ByteArray)) (B : Nat) (u : CPU) : Prop :=
  ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ B ∧
    (∀ c ∈ cs, c ∈ spec.callees) ∧
    match r with
    | .ok nodes => t.pc = e.base + ofN 0xe1c ∧ (∃ lv w i s, Cr b e m a P lv w i s (dD m a) (acc ++ nodes) t) ∧
        (P = 1 → (acc ++ nodes).length = dD m a)
    | .error c => c < 2 ^ 64 ∧ ExitSt b e m a c t

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P : Nat} {acc : List ByteArray}
  {r : Except Nat (List ByteArray)} {B : Nat} {u v : CPU}

theorem Reach.pre {A : List Access} {n : Nat} {cs : List String} (g : Seg e.base e.cpu.mem u 0 v 0 A n cs)
    (hq : ∀ x ∈ A, Q b e m a x) (hc : ∀ c ∈ cs, c ∈ spec.callees) (h : Reach b e m a P acc r B v) :
    Reach b e m a P acc r (n + B) u := by
  obtain ⟨t, A2, n2, cs2, g2, q2, hn2, hc2, ht⟩ := h
  exact ⟨t, A ++ A2, n + n2, cs ++ cs2, g.trans g2, fun x hx => (List.mem_append.mp hx).elim (hq x) (q2 x),
    by omega, fun c hc' => (List.mem_append.mp hc').elim (hc c) (hc2 c), ht⟩

theorem Reach.mono {B' : Nat} (hB : B ≤ B') (h : Reach b e m a P acc r B u) : Reach b e m a P acc r B' u := by
  obtain ⟨t, A, n, cs, g, q, hn, hc, ht⟩ := h
  exact ⟨t, A, n, cs, g, q, by omega, hc, ht⟩

/-- Nodes written before a part of the walk move into its result. -/
theorem Reach.map {pre : List ByteArray} (h : Reach b e m a P (acc ++ pre) r B u) :
    Reach b e m a P acc (r.map (pre ++ ·)) B u := by
  obtain ⟨t, A, n, cs, g, q, hn, hc, ht⟩ := h
  refine ⟨t, A, n, cs, g, q, hn, hc, ?_⟩
  cases r with
  | error c => exact ht
  | ok nodes =>
    simp only [Except.map]
    rw [← List.append_assoc]
    exact ht

theorem Reach.cons {x : ByteArray} (h : Reach b e m a P (acc ++ [x]) r B u) :
    Reach b e m a P acc (r.map (x :: ·)) B u := by
  have := Reach.map (pre := [x]) h
  cases r with
  | error c => exact this
  | ok nodes => exact this

end

/-- `ssz_child_level` does not read the walk fields: the child slot is that of the written level. -/
theorem childSlot_walkOf (D : Descriptor) (m : Bytes) {W L : Level} (h : WalkOf m W L) (k : Nat) :
    childSlot D m L k = childSlot D m W k := by
  rcases h with rfl | ⟨_, k', _, rfl⟩
  · rfl
  · unfold childSlot; rfl

/-- `ssz_child_level` does not read the walk fields: the gap test is that of the written level. -/
theorem childGap_walkOf (D : Descriptor) (m : Bytes) {W L : Level} (h : WalkOf m W L) (k : Nat) :
    Ssz.Reference.childGap D L k = Ssz.Reference.childGap D W k := by
  rcases h with rfl | ⟨_, k', _, rfl⟩
  · rfl
  · unfold Ssz.Reference.childGap; rfl

/-- The reference child level is the level of the child slot. -/
theorem childRef {m : Bytes} {a : Args} {M : Bytes} {lv w i : Nat} {s : SlotRef} {q : Nat}
    (ent : entry m a) (st : LevelState m M a lv w i s) (hmode : (levelAt M lv).mode ≠ modePacked)
    (hq : q < (levelAt M lv).count) (hgap : Ssz.Reference.childGap (descriptorAt m a.type) (levelAt M lv) q = false) :
    (childLevelWalk (descriptorAt m a.type) m (refL m a i s) q).1 =
      refL m a (childSlot (descriptorAt m a.type) m (levelAt M lv) q).1
        (childSlot (descriptorAt m a.type) m (levelAt M lv) q).2 := by
  have hv := ent.1.1
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.type hv
  have hs := Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.type hv
  rw [Ssz.Proofs.Reference.ValueLevelWalk.childLevelWalk_eq _ hk hs]
  have hW := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ st.level.2
  have hL : LevelOf (descriptorAt m a.type) m i s (valueLevel (descriptorAt m a.type) m i s) := ⟨st.level.1, Or.inl rfl⟩
  have hm' : (valueLevel (descriptorAt m a.type) m i s).mode ≠ modePacked := by rw [← hW.1]; exact hmode
  have hq' : q < (valueLevel (descriptorAt m a.type) m i s).count := by rw [← hW.2.1]; exact hq
  have hgap' : Ssz.Reference.childGap (descriptorAt m a.type) (valueLevel (descriptorAt m a.type) m i s) q = false :=
    (childGap_walkOf _ m st.level.2 q).symm.trans hgap
  obtain ⟨e1, -, -⟩ := Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.type i s _ q hv hL hm' hq' hgap'
  rw [e1, childSlot_walkOf _ m st.level.2 q]

end Ssz.RISCV64.ssz_build_proof
