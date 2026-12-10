import SszProofs.RISCV64.ssz_build_proof.Data
import SszProofs.RISCV64.ssz_build_proof.MixL2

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
open Ssz.Reference (valueLevel idxBit proofLevels proofData proofSpineRoot walkMixinWord dataRoot)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P : Nat}

theorem lc_ge : 22 + (13 * 2 ^ 64 + 20) + (64 * (60 + sub12) + 64 * (40 + sub12) + 50 + cst.cl + 10) ≤ LC := by
  unfold LC; omega

theorem lcB {n f : Nat} (hn : n ≤ 22 + (13 * 2 ^ 64 + 20)) : n + DBb f ≤ LC + (f + 1) * LC := by
  have := lc_ge
  unfold DBb TTb; omega

theorem lc_lo : 130 * (60 + sub12) ≤ LC := by unfold LC; omega

theorem lcS {n f : Nat} (hn : n ≤ 60 + sub12 + 22) : n ≤ LC + (f + 1) * LC := by
  have := lc_lo; omega

/-- The data part after a run to label 35, with the bound of a level. -/
theorem viaData (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) {lv w i : Nat} {s : SlotRef} {used' : Nat} {acc' : List ByteArray}
    {t : CPU} (cr : Cr b e m a P lv w i s used' acc' t) (pc : t.pc = e.base + ofN 0xc78)
    (hl : P = 1 → acc'.length = used') (hlev : levelsOf (descriptorAt m a.type) i ≤ f + 1) :
    Reach b e m a P acc' (proofData (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) (dD m a - used'))
      (DBb f) t :=
  dataRun ent adm hb hbig IH cr pc hl hlev

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- One level with fuel `f + 1`. -/
theorem levelStep (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) {f : Nat}
    (IH : LevelIH b e m a P f) : LevelIH b e m a P (f + 1) := by
  intro lv w i s used acc u h pc hl hlev hpos
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have dl := dD_lt m a
  have hU := h.usedLe
  have hLC : (f + 1 + 1) * LC = LC + (f + 1) * LC := by rw [Nat.succ_mul, Nat.add_comm]
  rw [hLC, proofLevels]
  by_cases ht : dD m a - used = 0
  · rw [if_pos ht]
    exact reach_ok ent adm (by omega) hs h pc (r31end h ht) (by unfold view31 viewK; wkr)
      (fun y hy => absurd hy List.not_mem_nil) (by omega) (fun c => by rw [List.append_nil]; exact c)
      (fun hP => by rw [List.append_nil, hl hP]; omega) (lcS (by omega))
  rw [if_neg ht]
  have hu : used < dD m a := by omega
  by_cases hmx' : (refL m a i s).mixin ≠ mixinNone
  · rw [if_pos hmx']
    have hmx : (refL m a i s).mixin ≠ 0 := hmx'
    have hm12 : (refL m a i s).mixin = 1 ∨ (refL m a i s).mixin = 2 := by
      have h2 : (refL m a i s).mixin ≤ 2 := (Ssz.Proofs.Reference.LevelWalk.valueLevel_mixin (descriptorAt m a.type) m i s).1
      omega
    by_cases hbit : idxBit (index m a) (dD m a - used - 1) = 1
    · rw [if_pos hbit]
      by_cases hl1 : dD m a - used - 1 ≠ 0
      · rw [if_pos hl1]
        obtain ⟨A, R, R0, r2, r10⟩ := mixMix ent adm h hu hmx hbit hl1
        exact reach_err h pc R0 r2 r10 (by decide) (lcS (by omega))
      · rw [if_neg hl1]
        have hl1' : dD m a - used - 1 = 0 := by omega
        have hP := h.p01
        by_cases hP0 : P = 0
        · subst hP0
          obtain ⟨A, R, R0, hR⟩ := mixR0 ent adm (by omega) h hu hmx hbit hl1'
          obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
          have cr := h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
            (by omega) (fun h1 => absurd h1 (by decide))
          exact ⟨t, A, 16, [], Seg.lift h.auth g, R0.2, lcS (by omega),
            fun c hc => absurd hc List.not_mem_nil, st.pc,
            ⟨lv, w, i, s, by rw [show used + 1 = dD m a by omega] at cr; exact cr.any0⟩,
            fun h1 => absurd h1 (by decide)⟩
        · have hP1 : P = 1 := by omega
          subst hP1
          by_cases hd : (refL m a i s).depth = depthSpine
          · have := mixRight1p ent adm hb hbig h pc (hl rfl) hu hmx hbit hl1' hd
            have e1 : dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s) =
                proofSpineRoot (descriptorAt m a.type) m (refL m a i s) 0 0 := by
              unfold dataRoot proofSpineRoot; rw [if_pos hd]
            rw [e1]
            exact Reach.mono (lcS (by omega)) this
          · have := mixRight1 ent adm hb hbig h pc (hl rfl) hu hmx hbit hl1' hd
            have e1 : dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s) =
                sibR m a i s 0 (refL m a i s).depth := by
              unfold dataRoot; rw [if_neg hd]
            rw [e1]
            exact Reach.mono (lcS (by omega)) this
    · rw [if_neg hbit]
      have hbit0 : bitM m a used = 0 := by unfold bitM idxBit at *; omega
      have hP := h.p01
      apply Reach.cons
      rw [show dD m a - used - 1 = dD m a - (used + 1) by omega]
      by_cases hP0 : P = 0
      · subst hP0
        obtain ⟨A, R, R0, hR⟩ := mixL0 ent adm (by omega) h hu hmx hbit0
        obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
        have cr : Cr b e m a 0 lv w i s (used + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) t :=
          (h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
            (by omega) (fun h1 => absurd h1 (by decide))).any0
        exact Reach.mono (lcB (by omega)) (Reach.pre (Seg.lift h.auth g) R0.2
          (fun c hc => absurd hc List.not_mem_nil)
          (viaData ent adm hb hbig IH (acc' := acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) cr st.pc
            (fun h1 => absurd h1 (by decide)) hlev))
      · have hP1 : P = 1 := by omega
        subst hP1
        rcases hm12 with hml | hm2
        · obtain ⟨A, R, R0, hR⟩ := mixL1 ent adm (by omega) hs h (hl rfl) hu hmx hml hbit0
          obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
          have cr := h.node ent adm (by omega) hs (hl rfl) hu st hR
          have ew : walkMixinWord (descriptorAt m a.type) (refL m a i s) = lengthWord (refL m a i s).length := by
            unfold walkMixinWord; rw [if_pos (show (refL m a i s).mixin = mixinLength from hml)]
          rw [ew]
          exact Reach.mono (lcB (by omega)) (Reach.pre (Seg.lift h.auth g) R0.2
            (fun c hc => absurd hc List.not_mem_nil)
            (viaData ent adm hb hbig IH cr st.pc
              (fun _ => by rw [List.length_append, List.length_singleton, hl rfl]) hlev))
        · obtain ⟨t, A, n, cs, g, q, hn, hcs, tpc, cr⟩ := mixL2 ent adm hb hbig h pc (hl rfl) hu hmx hm2 hbit0
          exact Reach.mono (lcB (by omega)) (Reach.pre g q hcs
            (viaData ent adm hb hbig IH cr tpc
              (fun _ => by rw [List.length_append, List.length_singleton, hl rfl]) hlev))
  · rw [if_neg hmx']
    have hmx0 : (refL m a i s).mixin = 0 := by have : (refL m a i s).mixin = mixinNone := not_not.mp hmx'; exact this
    obtain ⟨A, R0⟩ := r31tree ent adm h ht hmx0
    obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
    have cr := h.frame ent adm (by omega) hs st (by unfold view31 viewK; wkr)
      (fun y hy => absurd hy List.not_mem_nil) h.usedLe h.len
    exact Reach.mono (lcB (by omega)) (Reach.pre (Seg.lift h.auth g) R0.2
      (fun c hc => absurd hc List.not_mem_nil)
      (viaData ent adm hb hbig IH cr st.pc hl hlev))

/-- **The level induction.** -/
theorem levelRun (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∀ f, LevelIH b e m a P f := by
  intro f
  induction f with
  | zero => intro lv w i s used acc u h pc hl hlev hpos; omega
  | succ f ih => exact levelStep ent adm hb hbig ih

end

end Ssz.RISCV64.ssz_build_proof
