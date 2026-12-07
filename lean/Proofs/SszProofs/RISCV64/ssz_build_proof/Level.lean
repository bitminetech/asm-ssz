import SszProofs.RISCV64.ssz_build_proof.Reach

/-! `ssz_build_proof`: the tree part of a level (`treeTail`, label 35 to label 70, a refusal, or
label 31 of the child level through the fuel-`f` induction hypothesis), against `treePart`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.ChildSlot (childSlot)
open Ssz.Proofs.Reference.BuildProofWalk (treePart proofLevels_unfold)
open Ssz.Reference (valueLevel childLevel childLevelWalk treeLoop proofLevels idxBit)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

/-- The steps of one level outside its child levels. -/
def LC : Nat := 65 * (40 + sub12) + 100 + consts.cl

/-- The induction hypothesis: a level of fuel `f`. -/
def LevelIH (b : Nat) (e : Env) (m : Bytes) (a : Args) (P f : Nat) : Prop :=
  ∀ lv w i s used acc u, Cr b e m a P lv w i s used acc u → u.pc = e.base + ofN 0x94c →
    (P = 1 → acc.length = used) → levelsOf (descriptorAt m a.type) i ≤ f → 1 ≤ levelsOf (descriptorAt m a.type) i →
    Reach b e m a P acc (proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dD m a - used))
      ((f + 1) * LC) u

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- A run of straight code from a `Cr` state to label 70 gives the `.ok` outcome. -/
theorem reach_ok (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) {N : Nat} (pc : u.pc = e.base + ofN N) {W : List (Addr × Addr)} {R : Regs}
    {A : List Access} {n : Nat} (R0 : RQ Tr e.base u (Q b e m a) N [] (viewK m a e lv w used) 0xa5e W R A n)
    (hR : ∀ x v, viewK m a e lv w used x = some v → R x = some v)
    (hW : ∀ w ∈ W, ∃ k, k + 8 ≤ 96 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e + ofN k)
    (hu : used = dD m a) {nodes : List ByteArray} (hc : Cr b e m a P lv w i s used acc u → Cr b e m a P lv w i s used (acc ++ nodes) u)
    (hl : P = 1 → (acc ++ nodes).length = dD m a) {B : Nat} (hB : n ≤ B) :
    Reach b e m a P acc (.ok nodes) B u := by
  obtain ⟨t, g, q, st, cr⟩ := (hc h).run ent adm hb hs pc R0 hR hW
  exact ⟨t, A, n, [], g, q, hB, fun c hc' => absurd hc' List.not_mem_nil, st.pc, ⟨lv, w, i, s, hu ▸ cr⟩, hl⟩

/-- A run of straight code from a `Cr` state to LEAVE with no store gives the `.error` outcome. -/
theorem reach_err (h : Cr b e m a P lv w i s used acc u) {N : Nat} (pc : u.pc = e.base + ofN N) {R : Regs}
    {A : List Access} {n : Nat} {c : Nat} (R0 : RQ Tr e.base u (Q b e m a) N [] (viewK m a e lv w used) 0xa9c [] R A n)
    (h2 : R 2 = some (sp1 e)) (h10 : R 10 = some (ofN c)) (hc : c < 2 ^ 64) {B : Nat} (hB : n ≤ B) :
    Reach b e m a P acc (.error c) B u := by
  obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
  exact ⟨t, A, n, [], Seg.lift h.auth g, R0.2, hB, fun c hc' => absurd hc' List.not_mem_nil,
    hc, exit_of h st rfl h2 h10⟩

end

end Ssz.RISCV64.ssz_build_proof
