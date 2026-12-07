import SszProofs.ARM64.ssz_build_proof.Next

/-!
`ssz_build_proof`: the goal of the level induction. `Goal P n t acc r`: from `t`, with the
nodes `acc` of the pass so far, a run of at most `n` events reaches what the reference `r` of
the rest of the pass says: label 70 (3128) with all `D` turns taken and the nodes
`acc ++ nodes`, or the refusal label of status `c` (`RefAt`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A refusal label of the loop for status `c`. -/
def RefAt (e : Env) (c : Nat) (g : State) : Prop :=
  (c = Status.PATH_INTO_MIXIN ∧ g.pc = e.base + BitVec.ofNat 64 3212) ∨
    (c = Status.PATH_INTO_PACKED ∧ g.pc = e.base + BitVec.ofNat 64 3220) ∨
    (c = Status.PATH_INTO_GAP ∧ g.pc = e.base + BitVec.ofNat 64 3228)

/-- The goal of a run of a pass from `t`. -/
def Goal (e : Env) (m : Bytes) (a : Args) (P n : Nat) (t : State) (acc : List ByteArray) :
    Except Nat (List ByteArray) → Prop
  | .ok nodes => ∃ lv w i s g, Piece e m a n t g ∧ Cr e m a P lv w i s (dN m a) (acc ++ nodes) g ∧
      g.pc = e.base + BitVec.ofNat 64 3128
  | .error c => ∃ g, Piece e m a n t g ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ RefAt e c g

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Goal.mono {P n k : Nat} {t : State} {acc : List ByteArray} {r : Except Nat (List ByteArray)}
    (h : Goal e m a P n t acc r) (hk : n ≤ k) : Goal e m a P k t acc r := by
  cases r with
  | error c =>
    obtain ⟨g, p, c', pc⟩ := h
    exact ⟨g, p.mono hk, c', pc⟩
  | ok l =>
    obtain ⟨lv, w, i, s, g, p, c', pc⟩ := h
    exact ⟨lv, w, i, s, g, p.mono hk, c', pc⟩

theorem Goal.pre {P n k : Nat} {t0 t : State} {acc : List ByteArray} {r : Except Nat (List ByteArray)}
    (p0 : Piece e m a k t0 t) (h : Goal e m a P n t acc r) : Goal e m a P (k + n) t0 acc r := by
  cases r with
  | error c =>
    obtain ⟨g, p, c', pc⟩ := h
    exact ⟨g, p0.trans p, c', pc⟩
  | ok l =>
    obtain ⟨lv, w, i, s, g, p, c', pc⟩ := h
    exact ⟨lv, w, i, s, g, p0.trans p, c', pc⟩

theorem Goal.mapL {P n : Nat} {t : State} {acc xs : List ByteArray} {r : Except Nat (List ByteArray)}
    (h : Goal e m a P n t (acc ++ xs) r) : Goal e m a P n t acc (r.map (xs ++ ·)) := by
  cases r with
  | error c => exact h
  | ok l =>
    obtain ⟨lv, w, i, s, g, p, c', pc⟩ := h
    exact ⟨lv, w, i, s, g, p, by rw [← List.append_assoc]; exact c', pc⟩

theorem Goal.ok {P n : Nat} {t g : State} {acc nodes : List ByteArray} {lv w i : Nat} {s : SlotRef}
    (p : Piece e m a n t g) (c : Cr e m a P lv w i s (dN m a) (acc ++ nodes) g)
    (pc : g.pc = e.base + BitVec.ofNat 64 3128) : Goal e m a P n t acc (.ok nodes) :=
  ⟨lv, w, i, s, g, p, c, pc⟩

theorem Goal.err {P n : Nat} {t g : State} {acc : List ByteArray} {c : Nat}
    (p : Piece e m a n t g) (cg : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g) (r : RefAt e c g) :
    Goal e m a P n t acc (.error c) :=
  ⟨g, p, cg, r⟩

end

end Ssz.ARM64.ssz_build_proof
