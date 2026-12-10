import SszProofs.RISCV64.ssz_decode_value.PubGB7

/-! Group B for two calls (public trace): the `ByteList` outcome (label 31) of two calls,
`outBLPair`, from the pieces of `PubGB5` and the copy of `PubGB7`. -/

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
variable {C₁ C₂ : Call}

theorem gbPre {N N1 : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState}
    (h1 : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ N1 R₁1 R₂1 M₁1 M₂1) (h2 : OutcomePair C₁ C₂ N1 R₁1 R₂1 M₁1 M₂1 v₁ v₂) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h2.1, fun st e => h1.trans (h2.2.1 st e), fun c e => h1.trans (h2.2.2 c e)⟩

theorem gbErr {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {c : Nat}
    (hv : v₁ = v₂) (h₁ : v₁ = .error c)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1cbe (viewErr C₁ c) (viewErr C₂ c) (Frm C₁) (Frm C₂)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st e => (by rw [h₁] at e; cases e), fun c' e => (by rw [h₁] at e; cases e; exact h)⟩

theorem gbOk {N : Nat} {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop} {v₁ v₂ : Except Nat DState} {st : DState}
    (hv : v₁ = v₂) (h₁ : v₁ = .ok st)
    (h : RunPair C₁ C₂ N R₁ R₂ M₁ M₂ 0x1c62 (viewOk C₁) (viewOk C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ st mem) (fun mem => Frm C₂ mem ∧ Cur C₂ st mem)) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨hv, fun st' e => (by rw [h₁] at e; cases e; exact h), fun c e => (by rw [h₁] at e; cases e)⟩

end

section
variable {C : Call} (g : Good C)
include g

/-- The side conditions of an accepted `ByteList` part (from the walk), for one call. -/
theorem blFacts (h30 : Is30 C) (hk : (nd C).kind = kindByteList) (hL : ¬(nd C).length < scope C.m C.a)
    (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    v30 C = .ok (blF C) ∧ scope C.m C.a < 2 ^ 57 ∧
    (writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i))) ∧
    (writes C.m C.a = true → (sB C).next + scope C.m C.a ≤ 2 ^ 64 ∧
      (∀ j < scope C.m C.a, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < scope C.m C.a, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a) ∧
    (writes C.m C.a = true → ∀ x b, lastStore ((bl1 C).store ((sB C).next,
      bytesAt C.m (sB C).pos (scope C.m C.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) := by
  have hk9 : (nd C).kind ≠ kindContainer := by rw [hk]; decide
  have hin : inner C = v30 C := inner_30 h30 hk9
  have hv : v30 C = .ok (blF C) := by
    unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_neg hL, if_neg h2]; rfl
  have hin' : inner C = .ok (blF C) := hin.trans hv
  have hnx : (sB C).next + roundUp8 (scope C.m C.a) < 2 ^ 64 := by rw [← blF_next]; exact g.okNext hin'
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPp := sB_pos C
  have hS56 : scope C.m C.a < 2 ^ 57 := g.scopeSmall h2
  have hle := le_rnd8 (scope C.m C.a)
  have hm1 : partRefWrite (rA C) (sB C).next (bA C) (scope C.m C.a) ∈ (blF C).writes := by
    rw [blF_writes]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨hv, hS56, fun hw => g.prFacts alignW alignP baseNext h30 hin' hm1 (by omega) hw, fun hw => ?_,
    fun hw => g.storeCur hin' hw (fun w h => h)⟩
  have hm : ((sB C).next, bytesAt C.m (sB C).pos (scope C.m C.a)) ∈ (blF C).writes := by
    rw [blF_writes]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hst := g.okStores hin' hw _ hm
  exact ⟨by omega, fun j hj => (hst ((sB C).next + j) (by show (sB C).next ≤ _; omega)
    (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (scope C.m C.a)).size; rw [bytesAt_size]; omega)).2,
    fun j hj => ⟨by omega, by omega⟩⟩

end

/-- The `COPY_IN` instructions at 0x16e2. -/
theorem blL : CopyIn 0x16e2 24 23 := ⟨at_1a2, at_1a6, at_1aa, at_1ac, at_1ae, at_1b0, at_1b4, at_1b8, at_1bc,
  at_1be, at_1c0, at_1c2, by have := span_ge; omega, by decide, by decide⟩

section
variable {C₁ C₂ : Call}

/-- **`ByteList` (label 31) outcome of two calls.** -/
theorem outBLPair (g : GoodPair C₁ C₂) (h30 : Is30 C₁) (hk : (nd C₁).kind = kindByteList) :
    Out30Pair C₁ C₂ := by
  obtain ⟨g₁, g₂, ha, -⟩ := g
  have hk₂ : (nd C₂).kind = kindByteList := by rw [Agree2.nd g₁ ha]; exact hk
  have hk9 : (nd C₁).kind ≠ kindContainer := by rw [hk]; decide
  have hk9₂ : (nd C₂).kind ≠ kindContainer := by rw [hk₂]; decide
  have h30₂ : Is30 C₂ := (Agree2.is30 g₁ ha).mpr h30
  have hvv : v30 C₁ = v30 C₂ := by
    have := Agree2.decPart g₁ ha h30
    unfold verd30 at this
    rw [stA_eq C₁, stA_eq C₂] at this
    exact this
  unfold Out30Pair
  rw [stA_eq C₁, stA_eq C₂]
  show OutcomePair C₁ C₂ 0x1668 (V30 C₁) (V30 C₂) (MA C₁) (MA C₂) (v30 C₁) (v30 C₂)
  have head := (bHead_pair g₁ g₂ ha hk9 hk9₂).trans (blK_pair g₁ g₂ ha hk hk₂)
  have hS := Agree2.scope g₁ ha
  have hnd := Agree2.nd g₁ ha
  have hE := Agree2.endAddr g₁ ha
  have hB := gbSB g₁ ha
  by_cases hL : (nd C₁).length < scope C₁.m C₁.a
  · have hL₂ : (nd C₂).length < scope C₂.m C₂.a := by rw [hnd, hS]; exact hL
    exact gbPre head (gbErr hvv (c := 17)
      (by unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_pos hL]; rfl)
      (blLimit_pair g₁ g₂ ha hL hL₂))
  have hL₂ : ¬(nd C₂).length < scope C₂.m C₂.a := by rw [hnd, hS]; exact hL
  have P1 := head.trans (blPre_pair g₁ g₂ ha hL hL₂)
  by_cases h2 : endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a
  · have h2₂ : endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a := by rw [hE, hB, hS]; exact h2
    exact gbPre P1 (gbErr hvv (c := 5)
      (by unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_neg hL, if_pos h2]; rfl)
      (blTrunc_pair g₁ g₂ ha h2 h2₂))
  have h2₂ : ¬endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a := by rw [hE, hB, hS]; exact h2
  obtain ⟨hv₁, hS56, hpr₁, hcp₁, hws₁⟩ := blFacts g₁ h30 hk hL h2
  obtain ⟨hv₂, hS56₂, hpr₂, hcp₂, hws₂⟩ := blFacts g₂ h30₂ hk₂ hL₂ h2₂
  have mid : RunPair C₁ C₂ 0x16be (B6 C₁) (B6 C₂) (MA C₁) (MA C₂) 0x16e2 (VB C₁) (VB C₂)
      (fun mem => Frm C₁ mem ∧ Cur C₁ (bl1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bl1 C₂) mem) := by
    have A := blMidA_pair g₁ g₂ ha h2 h2₂
    cases hw : writes C₁.m C₁.a
    · have hw₂ : writes C₂.m C₂.a = false := by rw [Agree2.writes g₁ ha]; exact hw
      exact A.trans (blMidM_pair g₁ g₂ ha hw hw₂)
    · have hw₂ : writes C₂.m C₂.a = true := by rw [Agree2.writes g₁ ha]; exact hw
      obtain ⟨hal, hbc, hc, hr, hX⟩ := hpr₁ hw
      obtain ⟨hal₂, hbc₂, hc₂, hr₂, hX₂⟩ := hpr₂ hw₂
      exact A.trans (blMidW_pair g₁ g₂ ha hw hal hbc hc hr hX hw₂ hal₂ hbc₂ hc₂ hr₂ hX₂)
  have hW₂ : writes C₂.m C₂.a = true → (sB C₁).next + scope C₁.m C₁.a ≤ 2 ^ 64 ∧
      (∀ j < scope C₁.m C₁.a, VR C₂ (ofN ((sB C₁).next + j))) ∧
      ∀ j < scope C₁.m C₁.a, pos C₂.m C₂.a ≤ (sB C₁).pos + j ∧ (sB C₁).pos + j < endAddr C₂.m C₂.a := fun hw => by
    have := hcp₂ hw
    rw [hB, hS] at this
    exact this
  have cp : RunPair C₁ C₂ 0x16e2 (VB C₁) (VB C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bl1 C₁) mem)
      (fun mem => Frm C₂ mem ∧ Cur C₂ (bl1 C₂) mem) (0x16e2 + 0x22) (VB C₁) (VB C₂)
      (cpM C₁ (bl1 C₁) (sB C₁).next (sB C₁).pos (scope C₁.m C₁.a))
      (cpM C₂ (bl1 C₂) (sB C₂).next (sB C₂).pos (scope C₂.m C₂.a)) := by
    have c1 := cpInPair g₁ g₂ ha blL (R₁ := VB C₁) (R₂ := VB C₂) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (c := (sB C₁).next) (src := (sB C₁).pos)
      (n := scope C₁.m C₁.a) rfl rfl rfl (by rw [← hB]; rfl) rfl (by rw [← hB]; rfl) rfl
      (by rw [← hS]; rfl) g₁.scopeLt (st₁ := bl1 C₁) (st₂ := bl1 C₂) hcp₁ hW₂
    rw [hB, hS]
    exact c1
  have tl := blTail_pair g₁ g₂ ha hS56 hws₁ hS56₂ hws₂
  have hF : blF C₂ = blF C₁ := by
    have := hvv
    rw [hv₁, hv₂] at this
    exact (Except.ok.inj this).symm
  have run := ((P1.trans mid).trans cp).trans tl
  rw [hF] at run
  exact gbOk hvv hv₁ run

end

end Ssz.RISCV64.ssz_decode_value.Pub
