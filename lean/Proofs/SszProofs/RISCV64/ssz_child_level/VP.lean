import SszProofs.RISCV64.ssz_child_level.CallRef

/-! The callee's public values: every word that `ssz_value_level.pubOf` reads at the call,
other than the slot words, is a shared byte of the entry (the child's node record, the
`Ctx`, the element node), so `ssz_value_level.pubOf` at the call memory is `P.vp`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.L0 (sharedReads)
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference
open Ssz.RISCV64.ssz_value_level (usesElem eAddr)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 1000000

/-- The words `vpOf` reads, besides the slot words. -/
structure VpShared (m : Bytes) (a : Args) (nd form : Nat) : Prop where
  node : ∀ k, k ≤ 64 → k % 8 = 0 → ∀ i < 8, sharedReads m a.ctx a.desc (ofN (nd + k + i))
  ctx : ∀ k, k ≤ 56 → k % 8 = 0 → ∀ i < 8, sharedReads m a.ctx a.desc (ofN (a.ctx + k + i))
  elem : usesElem form (u64At m nd) (u64At m (nd + 24)) → ∀ k, k ≤ 32 → k % 8 = 0 → ∀ i < 8,
    sharedReads m a.ctx a.desc (ofN (eAddr (ctxNodes m a.ctx) (u64At m (nd + 16)) + k + i))

theorem desc_shared {m : Bytes} {a : Args} {x : Nat} (hlo : a.desc ≤ x) (hhi : x + 8 ≤ a.desc + (D m a).size)
    (hF : a.desc + (D m a).size ≤ 2 ^ 64) : ∀ i < 8, sharedReads m a.ctx a.desc (ofN (x + i)) := by
  intro i hi; left; unfold descriptorBytes Within; rw [toNat_of (by omega)]; unfold D at hhi; omega

theorem vp_shared {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) :
    VpShared m a P.node P.sform := by
  have he := g.ent
  obtain ⟨hs, hn⟩ := slot_child g ng
  obtain ⟨-, -, -, hf, -⟩ := slot_ref he ng
  have hgap : childGap (D m a) (L m a) (idx m a) = false := by
    cases h : childGap (D m a) (L m a) (idx m a)
    · rfl
    · exact absurd ((childGap_iff g.ent).mp h) ng
  have hP := g.pub
  obtain ⟨⟨hv, hctx⟩, hL, -, -, -, -, hmode, hk, -⟩ := he
  have hN : ∀ j, j < (D m a).nodesCount → (D m a).NodeValid j := by
    obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := hv; exact hN
  obtain ⟨-, hsv, -⟩ := child_slot_all m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk hgap
  generalize hc : csOf (D m a) m (L m a) (idx m a) = c at hs hn hf hsv
  have hsv' : Ssz.Contract.L0.SlotValid (D m a) m c.1 c.2 := by rw [← hc]; exact hsv
  obtain ⟨hi, hsome, -, -⟩ := hsv'
  obtain ⟨nd, hnd⟩ : ∃ nd, (D m a).node? c.1 = some nd := by unfold Descriptor.node?; simp [hi]
  have hnat : nd = nodeAt m ((D m a).nodeAddr c.1) := by
    unfold Descriptor.node? at hnd; rw [if_pos hi] at hnd; cases hnd; rfl
  obtain ⟨dA, dF, -, noA, h1, -, h2, -⟩ := hv
  simp only [nodeStride, fieldStride] at h1 h2
  unfold Fits at dF
  have hb : (D m a).base = a.desc := rfl
  have hF : a.desc + (D m a).size ≤ 2 ^ 64 := dF
  have nodeW : ∀ j, j < (D m a).nodesCount → ∀ k, k ≤ 64 → k % 8 = 0 → ∀ i < 8,
      sharedReads m a.ctx a.desc (ofN ((D m a).nodeAddr j + k + i)) := by
    intro j hj k hk hk8
    have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
    apply desc_shared _ _ hF <;> unfold Descriptor.nodeAddr nodeStride <;> rw [hb] <;> unfold D at * <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact nodeW c.1 hi
  · intro k hk hk8 i hi'
    right; left; unfold Within; rw [toNat_of (by have := hctx.2.1; unfold Fits at this; omega)]; omega
  · intro hu k hk hk8
    have hform : P.sform = c.2.form := by rw [← hP] at *; exact hf
    rw [hn, hform] at hu
    rw [hn]
    have hkind : u64At m ((D m a).nodeAddr c.1) = nd.kind := by rw [hnat]; rfl
    have hssz : u64At m ((D m a).nodeAddr c.1 + 24) = nd.sszSize := by rw [hnat]; rfl
    have helem : u64At m ((D m a).nodeAddr c.1 + 16) = nd.element := by rw [hnat]; rfl
    rw [hkind, hssz] at hu
    rw [helem]
    have hsf := ssz_value_level.sv_facts hnd hsome
    have hk78 : nd.kind = 7 ∨ nd.kind = 8 := by
      unfold usesElem at hu
      split at hu
      · next h =>
        have := (hsf.2 (by simpa [formPlace] using h)).2.2 hu.1
        omega
      · next h =>
        split at hu
        · next h' =>
          have := hsf.1 (by simpa [formPlace] using h) h'
          omega
        · omega
    have hel := ssz_value_level.elem_lt hN hnd hk78
    have hea : eAddr (ctxNodes m a.ctx) nd.element = (D m a).nodeAddr nd.element := by
      rw [hctx.2.2.1]; unfold eAddr Descriptor.nodeAddr nodeStride; rw [hb]; rfl
    rw [hea]
    exact nodeW nd.element hel k (by omega) hk8

theorem vpOf_congr {m1 m2 : Bytes} {a : Args} {nd p form : Nat} (hs : VpShared m1 a nd form)
    (agree : ∀ x, (∀ i < 8, sharedReads m1 a.ctx a.desc (ofN (x + i))) → u64At m1 x = u64At m2 x) :
    vpOf m1 a.ctx nd p form = vpOf m2 a.ctx nd p form := by
  have h0 := agree nd (by simpa using hs.node 0 (by omega) rfl)
  have h16 := agree (nd + 16) (hs.node 16 (by omega) rfl)
  have h24 := agree (nd + 24) (hs.node 24 (by omega) rfl)
  have h56 := agree (nd + 56) (hs.node 56 (by omega) rfl)
  have hc := agree a.ctx (by simpa using hs.ctx 0 (by omega) rfl)
  have hc8 := agree (a.ctx + 8) (hs.ctx 8 (by omega) rfl)
  have h8 := agree (nd + 8) (hs.node 8 (by omega) rfl)
  unfold vpOf ctxNodes
  by_cases hu : usesElem form (u64At m1 nd) (u64At m1 (nd + 24))
  · have e0 := agree _ (by simpa using hs.elem hu 0 (by omega) rfl)
    have e24 := agree _ (hs.elem hu 24 (by omega) rfl)
    unfold ctxNodes at e0 e24
    simp only [h0, h16, h24, h56, hc, hc8, h8] at hu e0 e24 ⊢
    simp only [hu, if_true, e0, e24]
  · simp only [h0, h16, h24, h56, hc, hc8, h8] at hu ⊢
    simp only [hu, if_false]

/-- The callee's public values at the call are `P.vp`. -/
theorem not_gap {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hok : P.mode ≠ modePositions ∨ P.hit < P.len) : ¬IsGap m a := by
  have hp := g.pub
  subst hp
  rintro ⟨h1, h2⟩
  rcases hok with h | h
  · exact h h1
  · exact absurd h2 (Nat.ne_of_lt h)

theorem vp_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) : ssz_value_level.pubOf (mcOf e a P m) (calleeB a P) = P.vp := by
  obtain ⟨w0, -, w16⟩ := slot_words g
  have hsf : P.sform < 2 ^ 64 := by
    rw [← g.pub]; show sformOf m a < _; unfold sformOf; split <;> decide
  have hvp : P.vp = vpOf m a.ctx P.node (P.sp0 % 2 ^ 64) P.sform := by
    rw [← g.pub]; show (if IsGap m a then vpZero else _) = _; rw [if_neg ng]; rfl
  have h1 : ssz_value_level.pubOf (mcOf e a P m) (calleeB a P) =
      vpOf (mcOf e a P m) a.ctx P.node (P.sp0 % 2 ^ 64) P.sform := by
    unfold ssz_value_level.pubOf vpOf
    simp only [calleeB, Ssz.Proofs.Reference.Frame.calleeArgs, slotP, slotForm, w0, w16, Nat.mod_eq_of_lt hsf]
  rw [h1, hvp]
  exact (vpOf_congr (vp_shared g ng) fun x hx => ssz_value_level.u64At_agree fun i hi =>
    (mc_out g fun hc => (chg_apart g hc).1 (hx i hi)).symm).symm

end Ssz.RISCV64.ssz_child_level
