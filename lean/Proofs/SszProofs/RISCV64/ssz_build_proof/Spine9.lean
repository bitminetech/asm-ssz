import SszProofs.RISCV64.ssz_build_proof.Spine8
import SszProofs.RISCV64.ssz_build_proof.Level2

/-! `ssz_build_proof`: the spine loop against `proofSpine` (`spineRun`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)

local notation "ofN" => BitVec.ofNat 64

/-- The bound of the tree part. -/
abbrev TTb (f : Nat) : Nat := 64 * (40 + sub12) + 50 + cst.cl + (f + 1) * LC

theorem bnd {n c r T : Nat} (hn : n ≤ c) : n + (r * c + T) ≤ (r + 1) * c + T := by
  rw [Nat.succ_mul]; omega

theorem bnd2 {n c r T : Nat} (hn : n ≤ c) : n + T ≤ (r + 1) * c + T := by
  rw [Nat.succ_mul]; omega

theorem spM_eq {k : Nat} (hk : k ≤ 32) : spM k = Ssz.Reference.spineLo k := by unfold spM; rw [if_pos hk]

theorem spine_succ (k : Nat) : Ssz.Reference.spineLo k + 2 ^ (2 * k) = Ssz.Reference.spineLo (k + 1) := by
  rw [Ssz.Reference.spineLo_succ, Nat.pow_mul]

theorem spineLo33 : 2 ^ 64 ≤ Ssz.Reference.spineLo 33 := by
  rw [Ssz.Reference.spineLo_succ]
  have : 2 ^ 64 = 4 ^ 32 := by norm_num
  omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

theorem AtSp.any0 {acc' : List ByteArray} (h : AtSp b e m a 0 lv w i s used acc k u) :
    AtSp b e m a 0 lv w i s used acc' k u :=
  ⟨h.cr.any0, h.pc, h.loW, h.dW, h.hd, h.hk, fun h1 => absurd h1 (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The spine loop, from the head with `r` bits left. -/
theorem spineRun (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    ∀ (r used k : Nat) (acc : List ByteArray) (u : CPU), dD m a - used = r → used ≤ dD m a →
      AtSp b e m a P lv w i s used acc k u →
      Reach b e m a P acc (proofSpine (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) r
        (Ssz.Reference.spineLo k) (2 * k)) (r * (60 + sub12) + TTb f) u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have dl := dD_lt m a
  intro r
  induction r with
  | zero =>
    intro used k acc u hr hle h
    have hud : used = dD m a := by omega
    rw [proofSpine]
    exact reach_ok ent adm (by omega) hs h.cr h.pc (spEnd h.cr hr) (by unfold viewK; wkr)
      (fun w hw => absurd hw List.not_mem_nil) hud (nodes := []) (fun c => by rw [List.append_nil]; exact c)
      (fun hP => by rw [List.append_nil, h.alen hP]; omega) (by unfold TTb; omega)
  | succ r ih =>
    intro used k acc u hr hle h
    have hu : used < dD m a := by omega
    rw [proofSpine]
    by_cases hc : (refL m a i s).count ≤ spM k
    · have hc' : (refL m a i s).count ≤ Ssz.Reference.spineLo k := by
        by_cases hk : k ≤ 32
        · rw [← spM_eq hk]; exact hc
        · obtain rfl : k = 33 := by have := h.hk; omega
          have := (refL_lt h.cr.st).2.2.2.2
          have := spineLo33
          omega
      rw [if_pos hc']
      obtain ⟨A, R, R0, h2, h10⟩ := spPast ent adm (by omega) h hu hc
      exact reach_err (c := Status.PATH_PAST_SPINE) h.cr h.pc R0 h2 (by rw [h10]; rfl) (by decide)
        (by unfold TTb; omega)
    · have hlt : spM k < (refL m a i s).count := by omega
      have hk32 := k32_of_lt h hlt
      have hc' : ¬ (refL m a i s).count ≤ Ssz.Reference.spineLo k := by rw [← spM_eq hk32]; exact hc
      rw [if_neg hc']
      have hbm : bitM m a used = idxBit (index m a) r := by unfold bitM; congr 1; omega
      have hrr : dD m a - (used + 1) = r := by omega
      have hmul : (r + 1) * (60 + sub12) = r * (60 + sub12) + (60 + sub12) := Nat.succ_mul _ _
      have e2 : 2 * k + 2 = 2 * (k + 1) := by omega
      rcases Nat.lt_or_ge 1 (bitM m a used + 1) with hb1 | hb0
      · -- bit is 1
        have hbit : bitM m a used = 1 := by have := bitM_le m a used; omega
        rw [if_pos (by rw [← hbm]; exact hbit), spine_succ k, e2]
        have hlo := spM_eq hk32
        rw [← hlo]
        have hP : P = 0 ∨ P = 1 := by have := h.cr.p01; omega
        rcases hP with rfl | rfl
        · obtain ⟨t, A, n, g, q, hn, h'⟩ := stepR0 ent adm (by omega) hs h hu hlt hbit
          have := ih (used + 1) (k + 1) (acc ++ [sibR m a i s (spM k) (2 * k)]) t (by omega) (by omega) h'.any0
          exact (Reach.pre g q (fun c hc => absurd hc List.not_mem_nil) (Reach.cons this)).mono
            (bnd (by omega))
        · obtain ⟨t, A, n, cs, g, q, hn, hcs, h'⟩ := stepR1 ent adm hb hbig h hu hlt hbit
          have := ih (used + 1) (k + 1) _ t (by omega) (by omega) h'
          exact (Reach.pre g q hcs (Reach.cons this)).mono (bnd (by omega))
      · -- bit is 0
        have hbit : bitM m a used = 0 := by omega
        rw [if_neg (by rw [← hbm]; omega), spine_succ k, e2]
        have hlo := spM_eq hk32
        rw [← hlo]
        have hP : P = 0 ∨ P = 1 := by have := h.cr.p01; omega
        rcases hP with rfl | rfl
        · obtain ⟨t, A, n, g, q, hn, h'⟩ := stepL0 ent adm (by omega) hs h hu hlt hbit
            (acc ++ [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (Ssz.Reference.spineLo (k + 1)) (2 * (k + 1))])
          have := treeTailG ent adm hb hbig IH h' hlev
          rw [hrr] at this
          exact (Reach.pre g q (fun c hc => absurd hc List.not_mem_nil) (Reach.cons this)).mono
            (bnd2 (by omega))
        · by_cases hk' : k < 32
          · obtain ⟨t, A, n, cs, g, q, hn, hcs, h'⟩ := stepL1 ent adm hb hbig h hu hlt hbit hk'
            rw [spM_eq (by omega : k + 1 ≤ 32)] at h'
            have := treeTailG ent adm hb hbig IH h' hlev
            rw [hrr] at this
            exact (Reach.pre g q hcs (Reach.cons this)).mono (bnd2 (by omega))
          · obtain rfl : k = 32 := by omega
            obtain ⟨t, A, n, g, q, hn, h'⟩ := stepL1z ent adm (by omega) hs h hu hlt hbit
            have hz : proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (Ssz.Reference.spineLo (32 + 1)) (2 * (32 + 1)) =
                Ssz.Reference.zeroNode := by
              unfold proofSpineRoot Ssz.Reference.spineWith
              have h33 : 2 ^ 64 ≤ Ssz.Reference.spineLo (32 + 1) := spineLo33
              rw [if_pos (by have := (refL_lt h.cr.st).2.2.2.2; omega)]
            rw [hz]
            rw [spM_eq (le_refl _)] at h'
            have := treeTailG ent adm hb hbig IH h' hlev
            rw [hrr] at this
            exact (Reach.pre g q (fun c hc => absurd hc List.not_mem_nil) (Reach.cons this)).mono
              (bnd2 (by omega))

end

end Ssz.RISCV64.ssz_build_proof
