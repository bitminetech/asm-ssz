import SszProofs.RISCV64.ssz_decode_value.PubGB8

/-! Group B for two calls (public trace): the `BitList` outcome (label 33) of two calls,
`outBSPair`, and the group statement `groupBT`. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

section
variable {C : Call} (g : Good C)
include g

/-- The side conditions of an accepted `BitList` part (from the walk), for one call. -/
theorem bsFacts (h30 : Is30 C) (hk : (nd C).kind = kindBitList)
    (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) (h0 : ¬scope C.m C.a = 0)
    (hl : ¬(lastB C).toNat = 0) (hL : ¬(nd C).length < bitsB C) :
    vBS C = .ok (bsF C) ∧ dataB C < 2 ^ 57 ∧
    (writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i))) ∧
    (writes C.m C.a = true → (sB C).next + dataB C ≤ 2 ^ 64 ∧
      (∀ j < dataB C, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < dataB C, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a) ∧
    (writes C.m C.a = true → ∀ x b, lastStore (bsT C).writes x = some b →
      x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) ∧
    (dB C ≠ 0 → writes C.m C.a = true → (sB C).next + dataB C < 2 ^ 64 ∧
        VR C (ofN ((sB C).next + dataB C - 1))) := by
  have hk9 : (nd C).kind ≠ kindContainer := by rw [hk]; decide
  have hk4 : (nd C).kind ≠ kindByteList := by rw [hk]; decide
  have hin : inner C = v30 C := inner_30 h30 hk9
  have hv0 : v30 C = vBS C := by
    unfold v30 vBS decPart; rw [if_neg hk9, if_neg hk4, if_pos hk]
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPp := sB_pos C
  have hS56 : scope C.m C.a < 2 ^ 57 := g.scopeSmall h2
  have hd8 := dLt C
  have hv := vBS_ok h2 h0 hl hL
  have hin' : inner C = .ok (bsF C) := (hin.trans hv0).trans hv
  have hnx : (sB C).next + roundUp8 (dataB C) < 2 ^ 64 := by rw [← bsF_next]; exact g.okNext hin'
  have hdS : dataB C ≤ scope C.m C.a := by unfold dataB bitsB; omega
  have hle := le_rnd8 (dataB C)
  have hm0 : partRefWrite (rA C) (sB C).next (bA C) (bitsB C) ∈ (bsC C).writes := by
    rw [bsC_writes]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hm1 := bsC_sub C _ hm0
  have hcm0 : ((sB C).next, bytesAt C.m (sB C).pos (dataB C)) ∈ (bsC C).writes := by
    rw [bsC_writes]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hcm := bsC_sub C _ hcm0
  refine ⟨hv, by omega, fun hw => g.prFacts alignW alignP baseNext h30 hin' hm1 (by omega) hw, fun hw => ?_,
    fun hw => g.storeCur hin' hw (fun w h => by rw [bsF_writes]; exact h), fun hd hw => ?_⟩
  · have hst := g.okStores hin' hw _ hcm
    exact ⟨by omega, fun j hj => (hst ((sB C).next + j) (by show (sB C).next ≤ _; omega)
      (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (dataB C)).size; rw [bytesAt_size]; omega)).2,
      fun j hj => ⟨by omega, by omega⟩⟩
  · have hd8 := dLt C
    have hda : 1 ≤ dataB C := by unfold dataB bitsB; omega
    refine ⟨by omega, ?_⟩
    exact (g.okStores hin' hw _ hcm ((sB C).next + dataB C - 1) (by show (sB C).next ≤ _; omega)
      (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (dataB C)).size; rw [bytesAt_size]; omega)).2

end

/-- The `COPY_IN` instructions at 0x13d0. -/
theorem bsL : CopyIn 0x13d0 26 25 := ⟨at_250, at_254, at_258, at_25a, at_25c, at_25e, at_262, at_266, at_26a,
  at_26c, at_26e, at_270, by have := span_ge; omega, by decide, by decide⟩

section
variable {C₁ C₂ : Call}

/-- **`BitList` (label 33) outcome of two calls.** -/
theorem outBSPair (g : GoodPair C₁ C₂) (h30 : Is30 C₁) (hk : (nd C₁).kind = kindBitList) :
    Out30Pair C₁ C₂ := by
  obtain ⟨g₁, g₂, ha, -⟩ := g
  have hk₂ : (nd C₂).kind = kindBitList := by rw [Agree2.nd g₁ ha]; exact hk
  have hk9 : (nd C₁).kind ≠ kindContainer := by rw [hk]; decide
  have hk9₂ : (nd C₂).kind ≠ kindContainer := by rw [hk₂]; decide
  have hk4 : (nd C₁).kind ≠ kindByteList := by rw [hk]; decide
  have hk4₂ : (nd C₂).kind ≠ kindByteList := by rw [hk₂]; decide
  have h30₂ : Is30 C₂ := (Agree2.is30 g₁ ha).mpr h30
  have hv0 : v30 C₁ = vBS C₁ := by
    unfold v30 vBS decPart; rw [if_neg hk9, if_neg hk4, if_pos hk]
  have hv0₂ : v30 C₂ = vBS C₂ := by
    unfold v30 vBS decPart; rw [if_neg hk9₂, if_neg hk4₂, if_pos hk₂]
  have hvv : vBS C₁ = vBS C₂ := by
    have := Agree2.decPart g₁ ha h30
    unfold verd30 at this
    rw [stA_eq C₁, stA_eq C₂] at this
    rw [← hv0, ← hv0₂]; exact this
  unfold Out30Pair
  rw [stA_eq C₁, stA_eq C₂]
  show OutcomePair C₁ C₂ 0x12a8 (V30 C₁) (V30 C₂) (MA C₁) (MA C₂) (v30 C₁) (v30 C₂)
  rw [hv0, hv0₂]
  have head := (bHead_pair g₁ g₂ ha hk9 hk9₂).trans (blsHead_pair g₁ g₂ ha hk hk₂)
  have hS := Agree2.scope g₁ ha
  have hnd := Agree2.nd g₁ ha
  have hE := Agree2.endAddr g₁ ha
  have hB := gbSB g₁ ha
  have hPp := sB_pos C₁
  by_cases h2 : endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a
  · have h2₂ : endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a := by rw [hE, hB, hS]; exact h2
    exact gbPre head (gbErr hvv (c := 5) (vBS_trunc h2) (blsTrunc_pair g₁ g₂ ha h2 h2₂))
  have h2₂ : ¬endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a := by rw [hE, hB, hS]; exact h2
  obtain ⟨hPE, hlt, hEE⟩ := g₁.encFacts
  have hPS : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a := by omega
  have hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a := by rw [hE, hB, hS]; exact hPS
  have hS56 := g₁.scopeSmall h2
  have hS56₂ : scope C₂.m C₂.a < 2 ^ 57 := by rw [hS]; exact hS56
  have P0 := head.trans (blsNT_pair g₁ g₂ ha h2 h2₂)
  by_cases h0 : scope C₁.m C₁.a = 0
  · have h0₂ : scope C₂.m C₂.a = 0 := by rw [hS]; exact h0
    exact gbPre P0 (gbErr hvv (c := 12) (vBS_empty h2 h0) (blsEmpty_pair g₁ g₂ ha h0 h0₂))
  have h0₂ : ¬scope C₂.m C₂.a = 0 := by rw [hS]; exact h0
  have P1 := P0.trans (blsLast_pair g₁ g₂ ha h30 hPS h0 h30₂ hPS₂ h0₂)
  have hlast := gbLast g₁ ha h0 h2
  by_cases hl : (lastB C₁).toNat = 0
  · have hl₂ : (lastB C₂).toNat = 0 := by rw [hlast]; exact hl
    have hc : scanCode C₁ < 2 ^ 64 := by unfold scanCode; split <;> decide
    have sp := scanPair g₁ g₂ ha hPS (scope C₁.m C₁.a) 0 (by omega) (by omega) (fun i hi => absurd hi (by omega))
    rw [gbScan g₁ ha h2] at sp
    exact gbErr hvv (c := scanCode C₁) (vBS_scan h2 h0 hl) ((P1.trans (blsZ_pair g₁ g₂ ha hl hl₂)).trans sp)
  have hl₂ : ¬(lastB C₂).toNat = 0 := by rw [hlast]; exact hl
  have hd8 := dLt C₁
  have hdb := gbD g₁ ha h0 h2
  have hbits := gbBits g₁ ha h0 h2
  have hdat := gbData g₁ ha h0 h2
  have P2 := ((P1.trans (blsNZ_pair g₁ g₂ ha hl hl₂)).trans
    (logPair g₁ g₂ ha hl h0 h2 (dB C₁) 0 (by omega) (by omega))).trans
    (blsBits_pair g₁ g₂ ha h0 hS56 h0₂ hS56₂)
  by_cases hL : (nd C₁).length < bitsB C₁
  · have hL₂ : (nd C₂).length < bitsB C₂ := by rw [hnd, hbits]; exact hL
    exact gbPre P2 (gbErr hvv (c := 17) (vBS_limit h2 h0 hl hL) (blsLimit_pair g₁ g₂ ha hS56 hL hS56₂ hL₂))
  have hL₂ : ¬(nd C₂).length < bitsB C₂ := by rw [hnd, hbits]; exact hL
  obtain ⟨hv₁, hdS, hpr₁, hcp₁, hws₁, hcl₁⟩ := bsFacts g₁ h30 hk h2 h0 hl hL
  obtain ⟨hv₂, hdS₂, hpr₂, hcp₂, hws₂, hcl₂⟩ := bsFacts g₂ h30₂ hk₂ h2₂ h0₂ hl₂ hL₂
  have hF : bsF C₂ = bsF C₁ := by
    have := hvv
    rw [hv₁, hv₂] at this
    exact (Except.ok.inj this).symm
  have mid : RunPair C₁ C₂ 0x13a8 (bW8 C₁) (bW8 C₂) (MA C₁) (MA C₂) 0x13d0 (VB2 C₁) (VB2 C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (bs1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bs1 C₂) mem) := by
    have A := blsMidA_pair g₁ g₂ ha hS56 hL hS56₂ hL₂
    cases hw : writes C₁.m C₁.a
    · have hw₂ : writes C₂.m C₂.a = false := by rw [Agree2.writes g₁ ha]; exact hw
      exact A.trans (blsMidM_pair g₁ g₂ ha hw hw₂)
    · have hw₂ : writes C₂.m C₂.a = true := by rw [Agree2.writes g₁ ha]; exact hw
      obtain ⟨hal, hbc, hc, hr, hX⟩ := hpr₁ hw
      obtain ⟨hal₂, hbc₂, hc₂, hr₂, hX₂⟩ := hpr₂ hw₂
      exact A.trans (blsMidW_pair g₁ g₂ ha hS56 hw hal hbc hc hr hX hS56₂ hw₂ hal₂ hbc₂ hc₂ hr₂ hX₂)
  have hW₂ : writes C₂.m C₂.a = true → (sB C₁).next + dataB C₁ ≤ 2 ^ 64 ∧
      (∀ j < dataB C₁, VR C₂ (ofN ((sB C₁).next + j))) ∧
      ∀ j < dataB C₁, pos C₂.m C₂.a ≤ (sB C₁).pos + j ∧ (sB C₁).pos + j < endAddr C₂.m C₂.a := fun hw => by
    have := hcp₂ hw
    rw [hB, hdat] at this
    exact this
  have cp : RunPair C₁ C₂ 0x13d0 (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bs1 C₁) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (bs1 C₂) mem) (0x13d0 + 0x22) (VB2 C₁) (VB2 C₂)
      (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁))
      (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) := by
    have c1 := cpInPair g₁ g₂ ha bsL (R₁ := VB2 C₁) (R₂ := VB2 C₂) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (c := (sB C₁).next) (src := (sB C₁).pos)
      (n := dataB C₁) rfl rfl rfl (by rw [← hB]; rfl) rfl (by rw [← hB]; rfl) rfl
      (by rw [← hdat]; rfl) (by omega) (st₁ := bs1 C₁) (st₂ := bs1 C₂) hcp₁ hW₂
    rw [hB, hdat]
    exact c1
  have P3 := (P2.trans mid).trans cp
  have tl := blsTail_pair g₁ g₂ ha hdS hws₁ hdS₂ hws₂
  by_cases hd : dB C₁ = 0
  · have hd₂ : dB C₂ = 0 := by rw [hdb]; exact hd
    have run := (P3.trans (blsD0_pair g₁ g₂ ha hd hd₂)).trans tl
    rw [hF] at run
    exact gbOk hvv hv₁ run
  · have hd₂ : dB C₂ ≠ 0 := by rw [hdb]; exact hd
    have A := blsClrA_pair g₁ g₂ ha hd hd₂
    have K : RunPair C₁ C₂ 0x13fa (Function.update (VB2 C₁) 16 (some (ofN (ctxWrite C₁.m C₁.a.ctx))))
        (Function.update (VB2 C₂) 16 (some (ofN (ctxWrite C₂.m C₂.a.ctx))))
        (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁))
        (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) 0x1418 (VB2 C₁) (VB2 C₂)
        (fun mem => Frm C₁ mem ∧ Cur C₁ (bsT C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsT C₂) mem) := by
      cases hw : writes C₁.m C₁.a
      · have hw₂ : writes C₂.m C₂.a = false := by rw [Agree2.writes g₁ ha]; exact hw
        exact blsClrM_pair g₁ g₂ ha hd hw hd₂ hw₂
      · have hw₂ : writes C₂.m C₂.a = true := by rw [Agree2.writes g₁ ha]; exact hw
        obtain ⟨hc, hX⟩ := hcl₁ hd hw
        obtain ⟨hc₂, hX₂⟩ := hcl₂ hd₂ hw₂
        exact blsClrW_pair g₁ g₂ ha h0 h2 hd hw hc hX hd₂ hw₂ hc₂ hX₂
    have run := ((P3.trans A).trans K).trans tl
    rw [hF] at run
    exact gbOk hvv hv₁ run

/-- **Group B for two calls**: `ByteList` (label 31) and `BitList` (label 33). -/
theorem groupBT : GroupBT := by
  intro C₁ C₂ g h30 _ hk
  rcases hk with hk | hk
  · exact outBLPair g h30 hk
  · exact outBSPair g h30 hk

end

end Ssz.RISCV64.ssz_decode_value.Pub
