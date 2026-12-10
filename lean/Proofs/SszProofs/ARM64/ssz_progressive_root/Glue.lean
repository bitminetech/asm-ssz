import SszProofs.ARM64.ssz_progressive_root.Fold2

/-!
Glue for `ssz_progressive_root`: the memory facts after the head and after zeroing `out`.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem rootAt_zeroNode {M : Bytes} {x : Nat} (h : ∀ i, i < 32 → M (addr (x + i)) = 0#8) : rootAt M x = zeroNode := by
  unfold rootAt bytesAt zeroNode
  congr 1
  rw [← List.toArray_replicate]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  show (⟨M (addr (x + i))⟩ : UInt8) = 0
  rw [h i hi]; rfl

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

/-- `Inv` of any state whose memory is the entry memory outside the stack and the written. -/
theorem inv_out (he : ProgressiveRoot.entry m a) {t g : State} (I : Inv e m a t)
    (same : ∀ p, ¬Ssz.Layout.Within a.out 32 p → g.mem.read8 p = t.mem.read8 p) : Inv e m a g := by
  have h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  have w8 := work_w8 he
  have wf := work_w8_fit he
  unfold Ssz.Layout.Apart at h11 h12 h13
  unfold levelSize at h12 h13 hF
  refine inv_of_same he I (fun p hp => same p ?_) ?_
  · unfold Ssz.Layout.Within at hp ⊢; omega
  · rw [levelAt_same (m := fun p => t.mem.read8 p) (m' := fun p => g.mem.read8 p) (a := a.level) (fun i hi => same _ (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact I.walk

/-- `Inv` of a state whose memory is the memory after ENTER. -/
theorem inv0 (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t : State} (hm : t.mem = (s0 e.state).mem) :
    Inv e m a t := by
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  have w8 := work_w8 he
  have wf := work_w8_fit he
  refine ⟨?_, ?_⟩
  · rw [levelAt_same (m := m) (m' := fun p => t.mem.read8 p) (a := a.level) (fun i hi => by
      have rd : ProgressiveRoot.readable m a (addr (a.level + i)) := Or.inr (Or.inl (by
        unfold Ssz.Layout.Within addr; unfold levelSize
        unfold levelSize at hF
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      have ns := notStack A (Or.inl rd)
      show t.mem.read8 _ = m _
      rw [hm]; exact m0_byte he A ns)]
    exact he.2.1.2
  · apply u64At_same
    intro i hi
    have hl : a.work + workSize m a.work < 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have wr : ProgressiveRoot.writable m a (addr (a.work + i)) :=
      Or.inr (Or.inl (byte_addr (b := a.work) (n := workSize m a.work) (by omega) (by omega)))
    have ns := notStack A (Or.inr wr)
    show t.mem.read8 _ = m _
    rw [hm]; exact m0_byte he A ns

end

end Ssz.ARM64.ssz_progressive_root
