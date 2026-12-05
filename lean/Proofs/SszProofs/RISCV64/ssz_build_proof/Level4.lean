import SszProofs.RISCV64.ssz_build_proof.Level3

/-! `ssz_build_proof`: one level against `proofLevels` (`levelStep`), and the level induction
(`levelRun`): from label 31 of a level with fuel `f ≥ levelsOf`, the run reaches label 70 with the
nodes of `proofLevels`, or LEAVE with its refusal. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.BuildProofWalk (treePart proofLevels_unfold)
open Ssz.Reference (valueLevel idxBit proofLevels)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P : Nat}

theorem lc_ge : 64 * (40 + sub12) + 81 + consts.cl ≤ LC := by unfold LC; omega

/-- A run to label 35 and the tree part after it. -/
theorem viaTree (ent : entry m a) (adm : Adm b e m a) (hb : 4944 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) {lv w i : Nat} {s : SlotRef} {used used' : Nat} {acc acc' : List ByteArray}
    {u : CPU} (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0x94c) {W : List (Addr × Addr)}
    {R : Regs} {A : List Access} {n : Nat}
    (R0 : RQ Tr e.base u (Q b e m a) 0x94c [] (viewK m a e lv w used) 0x9b4 W R A n) (hn : n ≤ 21)
    (cr : ∀ t, St Tr e.base u 0x9b4 W R t → Cr b e m a P lv w i s used' acc' t)
    (hl : P = 1 → acc'.length = used') (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Reach b e m a P acc' (treePart (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) (dD m a - used'))
      (LC + (f + 1) * LC) u := by
  obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
  have T := treeTail ent adm hb hbig IH (cr t st) st.pc hl hlev
  exact Reach.mono (by have := lc_ge; omega) (Reach.pre (Seg.lift h.auth g) R0.2
    (fun c hc => absurd hc List.not_mem_nil) T)

set_option maxHeartbeats 8000000 in
/-- One level with fuel `f + 1`. -/
theorem levelStep (ent : entry m a) (adm : Adm b e m a) (hb : 4944 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) : LevelIH b e m a P (f + 1) := by
  intro lv w i s used acc u h pc hl hlev hpos
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have dl := dD_lt m a
  have hU := h.usedLe
  have hLC : (f + 1 + 1) * LC = LC + (f + 1) * LC := by rw [Nat.succ_mul, Nat.add_comm]
  rw [hLC, proofLevels_unfold]
  by_cases ht : dD m a - used = 0
  · rw [if_pos ht]
    exact reach_ok ent adm (by omega) hs h pc (r31end h ht) (by unfold view31 viewK; wkr)
      (fun y hy => absurd hy List.not_mem_nil) (by omega) (fun c => by rw [List.append_nil]; exact c)
      (fun hP => by rw [List.append_nil, hl hP]; omega) (by have := lc_ge; omega)
  rw [if_neg ht]
  have hu : used < dD m a := by omega
  by_cases hmx : (refL m a i s).mixin ≠ 0
  · rw [if_pos hmx]
    by_cases hbit : idxBit (index m a) (dD m a - used - 1) = 1
    · rw [if_pos hbit]
      by_cases hl1 : dD m a - used - 1 ≠ 0
      · rw [if_pos hl1]
        obtain ⟨A, R, R0, r2, r10⟩ := mixMix ent adm h hu hmx hbit hl1
        exact reach_err h pc R0 r2 r10 (by decide) (by have := lc_ge; omega)
      · rw [if_neg hl1]
        have hl1' : dD m a - used - 1 = 0 := by omega
        have hP := h.p01
        by_cases hP0 : P = 0
        · subst hP0
          obtain ⟨A, R, R0, hR⟩ := mixR0 ent adm (by omega) h hu hmx hbit hl1'
          obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
          have cr := h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
            (by omega) (fun h1 => absurd h1 (by decide))
          exact ⟨t, A, 16, [], Seg.lift h.auth g, R0.2, by have := lc_ge; omega,
            fun c hc => absurd hc List.not_mem_nil, st.pc,
            ⟨lv, w, i, s, by rw [show used + 1 = dD m a by omega] at cr; exact cr.any0⟩,
            fun h1 => absurd h1 (by decide)⟩
        · have hP1 : P = 1 := by omega
          subst hP1
          exact Reach.mono (by have := lc_ge; omega) (mixRight1 ent adm hb hbig h pc (hl rfl) hu hmx hbit hl1')
    · rw [if_neg hbit]
      have hbit0 : bitM m a used = 0 := by unfold bitM idxBit at *; omega
      have hP := h.p01
      apply Reach.cons
      rw [show dD m a - used - 1 = dD m a - (used + 1) by omega]
      by_cases hP0 : P = 0
      · subst hP0
        obtain ⟨A, R, R0, hR⟩ := mixL0 ent adm (by omega) h hu hmx hbit0
        exact viaTree ent adm hb hbig IH h pc R0 (by omega)
          (fun t st => (h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
            (by omega) (fun h1 => absurd h1 (by decide))).any0)
          (fun h1 => absurd h1 (by decide)) hlev
      · have hP1 : P = 1 := by omega
        subst hP1
        obtain ⟨A, R, R0, hR⟩ := mixL1 ent adm (by omega) hs h (hl rfl) hu hmx hbit0
        exact viaTree ent adm hb hbig IH h pc R0 (by omega)
          (fun t st => h.node ent adm (by omega) hs (hl rfl) hu st hR)
          (fun _ => by rw [List.length_append, List.length_singleton, hl rfl]) hlev
  · rw [if_neg hmx]
    have hmx0 : (refL m a i s).mixin = 0 := by omega
    obtain ⟨A, R0⟩ := r31tree ent adm h ht hmx0
    exact viaTree ent adm hb hbig IH h pc R0 (by omega)
      (fun t st => h.frame ent adm (by omega) hs st (by unfold view31 viewK; wkr)
        (fun y hy => absurd hy List.not_mem_nil) h.usedLe h.len) hl hlev

/-- **The level induction.** -/
theorem levelRun (ent : entry m a) (adm : Adm b e m a) (hb : 4944 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∀ f, LevelIH b e m a P f := by
  intro f
  induction f with
  | zero => intro lv w i s used acc u h pc hl hlev hpos; omega
  | succ f ih => exact levelStep ent adm hb hbig ih

end

end Ssz.RISCV64.ssz_build_proof
