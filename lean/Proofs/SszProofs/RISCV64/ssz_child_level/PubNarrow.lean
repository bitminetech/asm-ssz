import SszProofs.RISCV64.ssz_child_level.Main

/-! A narrower two-run lemma of `ssz_child_level` (`pubN`), for its call in `ssz_level_leaf`:
two finished runs from the same base and `sp` have the same accesses, calls and length when
their memories agree only on `RdC`: the descriptor, the 64 `Ctx` bytes, the first 80 bytes of
`level` (its ten fields), `index` and the slot span. The `sha` ByteList and `level` bytes 80
to 96 may differ. Same proof as `public_trace` (`pub_agree`): every word that fixes the public
values `pubOf` lies in `RdC`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0
open Ssz.Contract.ChildLevel
open Ssz.Proofs.Reference
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 8000000

/-- The `Ctx` bytes the trace reads: offsets below 48 except the word at 24 (the child level reads 0 and 8). -/
def ctxRd (c : Nat) (p : Address) : Prop := Within c 48 p ∧ ¬Within (c + 24) 8 p

theorem ctxRd_of_16 {c : Nat} {p : Address} (hc : c + 64 ≤ 2 ^ 64) (h : Within c 16 p) : ctxRd c p := by
  unfold ctxRd Within at *
  refine ⟨by omega, ?_⟩
  intro h2
  omega

/-- The bytes the trace depends on. -/
def RdC (m : Bytes) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ ctxRd a.ctx p ∨ Within a.level 80 p ∨ Within a.index 8 p ∨
    slotSpan (D m a) m a.node a.slot p

/-- The eight bytes of a word lie in `RdC`. -/
def RdW (m : Bytes) (a : Args) (x : Nat) : Prop := ∀ i < 8, RdC m a (ofN (x + i))

theorem rdW_bytes {m : Bytes} {a : Args} {x B n : Nat} (hB : B ≤ x) (hn : x + 8 ≤ B + n)
    (hfit : B + n ≤ 2 ^ 64) (hrd : ∀ p, Within B n p → RdC m a p) : RdW m a x :=
  fun i hi => hrd _ (by unfold Within; rw [toNat_of (by omega)]; omega)

theorem rdW_desc {m : Bytes} {a : Args} (he : entry m a) {x : Nat} (hB : a.desc ≤ x)
    (hn : x + 8 ≤ a.desc + (D m a).size) : RdW m a x := by
  have hF := he.1.1.2.1
  unfold Fits at hF
  exact rdW_bytes hB hn hF fun p hp => Or.inl hp

theorem rdW_ctx {m : Bytes} {a : Args} (he : entry m a) {k : Nat} (hk : k ≤ 8) : RdW m a (a.ctx + k) := by
  obtain ⟨cA, cF, -⟩ := he.1.2
  unfold Fits at cF
  exact rdW_bytes (B := a.ctx) (n := 16) (by omega) (by omega) (by omega)
    fun p hp => Or.inr (Or.inl (ctxRd_of_16 cF hp))

theorem rdW_level {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 72) : RdW m a (a.level + k) := by
  obtain ⟨-, -, lA, lF, -⟩ := ent
  unfold Fits levelSize at lF
  exact rdW_bytes (B := a.level) (n := 80) (by omega) (by omega) (by omega) fun p hp => Or.inr (Or.inr (Or.inl hp))

theorem rdW_index {m : Bytes} {a : Args} (ent : entry m a) : RdW m a a.index := by
  obtain ⟨-, -, -, -, iA, iF, -⟩ := ent
  unfold Fits at iF
  exact rdW_bytes (le_refl _) (by omega) iF fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))

/-- A size header that the scan reads (`rd_walk`). -/
theorem rdW_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) {j : Nat}
    (hj : j < (L m a).count) : RdW m a (walkFrom m j (L m a).b) := by
  obtain ⟨⟨hv, -⟩, hL, -, -, -, -, hmode, -⟩ := he
  have hN : ∀ j, j < (D m a).nodesCount → (D m a).NodeValid j := by
    obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := hv; exact hN
  obtain ⟨-, hsv, hsp⟩ := child_slot_all m a.desc a.node a.slot (L m a) j hv hL hmode hj
    (childGap_false_of_ne (by rw [hm]; decide))
  rw [csOf_var _ m _ _ hm] at hsv hsp
  generalize walkFrom m j (L m a).b = w at hsv hsp ⊢
  dsimp only at hsv hsp
  obtain ⟨hi, hsome, hal, hfits⟩ := hsv
  obtain ⟨c, hc⟩ : ∃ c, (descriptorAt m a.desc).node? ((descriptorAt m a.desc).nodeIndex (L m a).a) = some c := by unfold Descriptor.node?; simp [hi]
  generalize (descriptorAt m a.desc).nodeIndex (L m a).a = i at hc hsome hal hfits hsp
  have hne : formNested ≠ formPlace := by decide
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some, if_neg hne] at hfits
  unfold slotValue at hsome
  rw [hc] at hsome
  simp only [if_neg hne] at hsome
  split at hsome
  · next hs =>
    split at hsome
    · next hvf =>
      have h8 := node_vf_ge' (descriptorAt m a.desc) hN i c hc hs.1
      unfold Fits at hfits
      refine rdW_bytes (B := w) (n := u64At m w) (le_refl _) (by omega) hfits.1 fun p hp => ?_
      right; right; right; right
      apply hsp
      unfold slotSpan
      simp only [hc, Option.getD_some, if_neg hne]
      exact hp
    · simp at hsome
  · simp at hsome

theorem rdW_rec {m : Bytes} {a : Args} (he : entry m a) {k t : Nat} (hk : k < (D m a).fieldsCount) (ht : t ≤ 24) :
    RdW m a (a.desc + (D m a).fieldsOffset + 32 * k + t) := by
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -⟩ := he.1.1
  simp only [nodeStride, fieldStride] at h1 h2
  have : 32 * k + 32 ≤ 32 * (D m a).fieldsCount := by omega
  have hDs : (D m a).size = (descriptorAt m a.desc).size := rfl
  have hDo : (D m a).fieldsOffset = (descriptorAt m a.desc).fieldsOffset := rfl
  have hDc : (D m a).fieldsCount = (descriptorAt m a.desc).fieldsCount := rfl
  exact rdW_desc he (by omega) (by omega)

/-- A word of the node record of the level's node (fields and positions modes). -/
theorem rdW_node {m : Bytes} {a : Args} (he : entry m a) (m1 : (L m a).mode ≠ modeFixed)
    (m2 : (L m a).mode ≠ modeVariable) {k : Nat} (hk : k ≤ 16) : RdW m a ((L m a).a + k) := by
  obtain ⟨n, hn, h⟩ := lv_shape he
  have hi : a.node < (D m a).nodesCount := he.2.1.1.1
  have ha : (L m a).a = (D m a).nodeAddr a.node := by
    rcases h with h | h | h | h | h
    · exact absurd h he.2.2.2.2.2.2.1
    · exact absurd h.1 m1
    · exact absurd h.1 m2
    · exact h.2.2.2.1
    · exact h.2.2.2.1
  rw [ha]
  unfold Descriptor.nodeAddr nodeStride
  have hb : (D m a).base = a.desc := rfl
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -⟩ := he.1.1
  simp only [nodeStride, fieldStride] at h1 h2
  have : 72 * a.node + 72 ≤ 72 * (D m a).nodesCount := by omega
  have hDs : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact rdW_desc he (by rw [hb]; unfold D at *; omega) (by rw [hb]; unfold D at *; omega)

theorem rdW_field {e : Env} {m : Bytes} {a : Args} (he : entry m a) (h1 : (L m a).mode ≠ modeFixed)
    (h2 : (L m a).mode ≠ modeVariable) (hng : ¬IsGap m a) {k : Nat} (hk : k ≤ 24) :
    RdW m a ((pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).ridx) + k) := by
  obtain ⟨n, -, -, -, -, -, hel, hr, hf, hfl, -⟩ := rec_vals he h1 h2 hng
  have hP : (pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).ridx) =
      a.desc + (D m a).fieldsOffset + 32 * (n.element + ridxOf m a) := by
    show fldsOf m a + 32 * (elemOf m a + ridxOf m a) = _
    rw [hfl, hel]
  rw [hP]
  exact rdW_rec he (by omega) hk

/-- The words `vpOf` reads, in `RdC` (`VpShared`). -/
structure VpN (m : Bytes) (a : Args) (nd form : Nat) : Prop where
  node : ∀ k, k ≤ 64 → k % 8 = 0 → RdW m a (nd + k)
  ctx : ∀ k, k ≤ 8 → k % 8 = 0 → RdW m a (a.ctx + k)
  elem : ssz_value_level.usesElem form (u64At m nd) (u64At m (nd + 24)) → ∀ k, k ≤ 32 → k % 8 = 0 →
    RdW m a (ssz_value_level.eAddr (ctxNodes m a.ctx) (u64At m (nd + 16)) + k)

theorem vpN {base : Crypto.RISCV64.Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) :
    VpN m a P.node P.sform := by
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
  have nodeW : ∀ j, j < (D m a).nodesCount → ∀ k, k ≤ 64 → k % 8 = 0 → RdW m a ((D m a).nodeAddr j + k) := by
    intro j hj k hk hk8
    have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
    apply rdW_bytes (B := a.desc) (n := (D m a).size) _ _ hF (fun p hp => Or.inl hp) <;>
      unfold Descriptor.nodeAddr nodeStride <;> rw [hb] <;> unfold D at * <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact nodeW c.1 hi
  · intro k hk hk8
    exact rdW_ctx g.ent hk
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
      unfold ssz_value_level.usesElem at hu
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
    have hea : ssz_value_level.eAddr (ctxNodes m a.ctx) nd.element = (D m a).nodeAddr nd.element := by
      rw [hctx.2.2.1]; unfold ssz_value_level.eAddr Descriptor.nodeAddr nodeStride; rw [hb]; rfl
    rw [hea]
    exact nodeW nd.element hel k (by omega) hk8

theorem vpOf_congrN {m1 m2 : Bytes} {a : Args} {nd p form : Nat} (hs : VpN m1 a nd form)
    (agree : ∀ x, RdW m1 a x → u64At m1 x = u64At m2 x) :
    vpOf m1 a.ctx nd p form = vpOf m2 a.ctx nd p form := by
  have h0 := agree nd (by simpa using hs.node 0 (by omega) rfl)
  have h16 := agree (nd + 16) (hs.node 16 (by omega) rfl)
  have h24 := agree (nd + 24) (hs.node 24 (by omega) rfl)
  have h56 := agree (nd + 56) (hs.node 56 (by omega) rfl)
  have hc := agree a.ctx (by simpa using hs.ctx 0 (by omega) rfl)
  have hc8 := agree (a.ctx + 8) (hs.ctx 8 (by omega) rfl)
  have h8 := agree (nd + 8) (hs.node 8 (by omega) rfl)
  unfold vpOf ctxNodes
  by_cases hu : ssz_value_level.usesElem form (u64At m1 nd) (u64At m1 (nd + 24))
  · have e0 := agree _ (by simpa using hs.elem hu 0 (by omega) rfl)
    have e24 := agree _ (hs.elem hu 24 (by omega) rfl)
    unfold ctxNodes at e0 e24
    simp only [h0, h16, h24, h56, hc, hc8, h8] at hu e0 e24 ⊢
    simp only [hu, if_true, e0, e24]
  · simp only [h0, h16, h24, h56, hc, hc8, h8] at hu ⊢
    simp only [hu, if_false]

/-- `pub_agree` with agreement on `RdC` only. -/
theorem pub_agreeN {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent : entry m₁ a) (adm : Adm e₁ m₁ a)
    (agree : ∀ p, RdC m₁ a p → m₁ p = m₂ p) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    pubOf e₁ m₁ a = pubOf e₂ m₂ a := by
  have U : ∀ x, RdW m₁ a x → u64At m₁ x = u64At m₂ x :=
    fun x h => u64At_eq_of fun i hi => agree _ (h i hi)
  have g₁ := good_of ent adm
  have hlv1 : lvOf m₁ a = L m₁ a := lvOf_eq m₁ a
  have hix1 : idxOf m₁ a = idx m₁ a := idxOf_eq m₁ a
  have rl : ∀ k, k ≤ 72 → u64At m₁ (a.level + k) = u64At m₂ (a.level + k) :=
    fun k hk => U _ (rdW_level ent hk)
  have hlv : lvOf m₁ a = lvOf m₂ a := by
    rw [lvOf_eq, lvOf_eq]
    have l0 : u64At m₁ a.level = u64At m₂ a.level := by simpa using rl 0 (by omega)
    simp only [levelAt, l0, rl 8 (by omega), rl 16 (by omega), rl 24 (by omega), rl 32 (by omega),
      rl 40 (by omega), rl 48 (by omega), rl 56 (by omega), rl 64 (by omega), rl 72 (by omega)]
  have hix : idxOf m₁ a = idxOf m₂ a := by rw [idxOf_eq, idxOf_eq]; exact U _ (rdW_index ent)
  have hi0 : i0Of m₁ a = i0Of m₂ a := by unfold i0Of; rw [hlv, hix]
  have hv0 : v0Of m₁ a = v0Of m₂ a := by unfold v0Of; rw [hlv, hix]
  have hF : IsF m₁ a ↔ IsF m₂ a := by unfold IsF; rw [hlv]
  -- The walk.
  have hwalk : (lvOf m₁ a).mode = modeVariable → vsOf m₁ a = vsOf m₂ a ∧ endOf m₁ a = endOf m₂ a := by
    intro hm
    have hm' : (L m₁ a).mode = modeVariable := by rw [← hlv1]; exact hm
    have hvs : vsOf m₁ a = walkList m₁ (idxOf m₁ a - i0Of m₁ a) (v0Of m₁ a) := by unfold vsOf; rw [if_pos hm]
    have hk : idx m₁ a < (L m₁ a).count := ent.2.2.2.2.2.2.2.1
    obtain ⟨w1, w2⟩ := walk_congr (m₂ := m₂) (idxOf m₁ a - i0Of m₁ a) (v0Of m₁ a) fun x hx => U x (by
      obtain ⟨hi, hv0'⟩ := start_walk ent hm'
      obtain ⟨j, hj, rfl⟩ := mem_walkList m₁ _ _ x hx
      rw [hv0', ← walkFrom_add']
      rw [hix1] at hj
      exact rdW_walk ent hm' (by omega))
    constructor
    · unfold vsOf; rw [if_pos hm, ← hlv, if_pos hm, w1, hix, hi0, hv0]
    · unfold endOf; rw [w2, hix, hi0, hv0]
  have hvsE : vsOf m₁ a = vsOf m₂ a := by
    by_cases hm : (lvOf m₁ a).mode = modeVariable
    · exact (hwalk hm).1
    · unfold vsOf; rw [if_neg hm, ← hlv, if_neg hm]
  -- Fields mode.
  have hel : elemOf m₁ a = elemOf m₂ a := by
    unfold elemOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h), ← hlv]
      apply U
      have m1 : (L m₁ a).mode ≠ modeFixed := by rw [← hlv1]; exact h.1
      have m2 : (L m₁ a).mode ≠ modeVariable := by rw [← hlv1]; exact h.2
      have := rdW_node ent m1 m2 (k := 16) (by omega)
      rw [hlv1]; exact this
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h'))]
  have hfl : fldsOf m₁ a = fldsOf m₂ a := by
    unfold fldsOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h)]; exact U _ (rdW_ctx ent (k := 8) (by decide))
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h'))]
  have hlen : lenOf m₁ a = lenOf m₂ a := by
    unfold lenOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
      rw [← hlv]
      have h' : (L m₁ a).mode = modePositions := by rw [← hlv1]; exact h
      have := rdW_node ent (by rw [h']; decide) (by rw [h']; decide) (k := 8) (by omega)
      rw [hlv1]; exact U _ this
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
  have hB : fldsOf m₁ a + 32 * elemOf m₁ a = fldsOf m₂ a + 32 * elemOf m₂ a := by rw [hfl, hel]
  have hhit : hitOf m₁ a = hitOf m₂ a ∧ psOf m₁ a = psOf m₂ a := by
    unfold hitOf psOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]
      rw [← hB, ← hlen, ← hix]
      have hps1 : psOf m₁ a = posAddrs m₁ (fldsOf m₁ a + 32 * elemOf m₁ a) (lenOf m₁ a) (idxOf m₁ a) 0 := by
        unfold psOf; simp only [h, ↓reduceIte]
      have h' : (L m₁ a).mode = modePositions := by rw [← hlv1]; exact h
      obtain ⟨n, -, -, -, -, -, -, -, hfc, -, -, -, -, -, -, hps⟩ := pos_vals ent h'
      exact posScan_congr m₁ m₂ _ _ _ _ 0 rfl fun r hr => by
        obtain ⟨j, hj, rfl⟩ := hps r (by show r ∈ psOf m₁ a; rw [hps1]; exact hr)
        exact U _ (rdW_rec ent (k := n.element + j) (t := 24) (by omega) (by omega))
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte, and_self]
  have hridx : ridxOf m₁ a = ridxOf m₂ a := by
    unfold ridxOf
    by_cases h : (lvOf m₁ a).mode = modePositions
    · have h2 : (lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]; exact hhit.1
    · have h2 : ¬(lvOf m₂ a).mode = modePositions := by rw [← hlv]; exact h
      simp only [h, h2, ↓reduceIte]; exact hix
  have hG : IsGap m₁ a ↔ IsGap m₂ a := by unfold IsGap; rw [hlv, hhit.1, hlen]
  have hH : HasRec m₁ a ↔ HasRec m₂ a := by unfold HasRec; rw [hF, hG]
  have hno : nodesOf m₁ a = nodesOf m₂ a := by
    unfold nodesOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h)]; exact U _ (by simpa using rdW_ctx ent (k := 0) (by decide))
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hfr : frOf m₁ a = frOf m₂ a := by unfold frOf; rw [hfl, hel, hridx]
  have hfr1 : frOf m₁ a = (pubOf e₁ m₁ a).flds + 32 * ((pubOf e₁ m₁ a).elem + (pubOf e₁ m₁ a).ridx) := by
    unfold frOf; rfl
  have hmo : moOf m₁ a = moOf m₂ a := by
    unfold moOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h), ← hfr, hfr1]
      exact U _ (rdW_field (e := e₁) (k := 8) ent (by rw [← hlv1]; exact h.1.1) (by rw [← hlv1]; exact h.1.2)
        h.2 (by decide))
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hfn : fnodeOf m₁ a = fnodeOf m₂ a := by
    unfold fnodeOf
    by_cases h : HasRec m₁ a
    · rw [if_pos h, if_pos (hH.mp h), ← hfr, hfr1]
      have W0 := rdW_field (e := e₁) (k := 0) ent (by rw [← hlv1]; exact h.1.1)
        (by rw [← hlv1]; exact h.1.2) h.2 (by decide)
      rw [Nat.add_zero] at W0
      exact U _ W0
    · rw [if_neg h, if_neg (fun h' => h (hH.mpr h'))]
  have hnd : nodeOf m₁ a = nodeOf m₂ a := by
    unfold nodeOf
    by_cases h : IsF m₁ a
    · rw [if_pos h, if_pos (hF.mp h), hno, hfn]
    · rw [if_neg h, if_neg (fun h' => h (hF.mpr h')), hlv]
  have hs0 : sp0Of m₁ a = sp0Of m₂ a := by
    unfold sp0Of
    by_cases h1 : (lvOf m₁ a).mode = modeFixed
    · rw [if_pos h1, ← hlv, if_pos h1, hix]
    · by_cases h2 : (lvOf m₁ a).mode = modeVariable
      · rw [if_neg h1, if_pos h2, ← hlv, if_neg h1, if_pos h2]; exact (hwalk h2).2
      · rw [if_neg h1, if_neg h2, ← hlv, if_neg h1, if_neg h2, hmo]
  have hsb : sbOf m₁ a = sbOf m₂ a := by
    unfold sbOf
    by_cases h1 : (lvOf m₁ a).mode = modeFixed
    · rw [if_pos h1, ← hlv, if_pos h1, hix]
    · by_cases h2 : (lvOf m₁ a).mode = modeVariable
      · rw [if_neg h1, if_pos h2, ← hlv, if_neg h1, if_pos h2]; exact (hwalk h2).2
      · rw [if_neg h1, if_neg h2, ← hlv, if_neg h1, if_neg h2]
  have hsf : sformOf m₁ a = sformOf m₂ a := by unfold sformOf; rw [hlv]
  unfold pubOf
  by_cases hg : IsGap m₁ a
  · rw [if_pos hg, if_pos (hG.mp hg)]
    rw [hsp, hix, hlv, hi0, hv0, hvsE, hlen, hhit.1, hhit.2, hridx, hel, hfl, hno, hmo, hfn, hnd, hs0, hsb, hsf]
  · have hvp : vpOf m₁ a.ctx (nodeOf m₁ a) (sp0Of m₁ a % 2 ^ 64) (sformOf m₁ a) =
        vpOf m₂ a.ctx (nodeOf m₁ a) (sp0Of m₁ a % 2 ^ 64) (sformOf m₁ a) :=
      vpOf_congrN (vpN g₁ hg) U
    rw [if_neg hg, if_neg (fun h' => hg (hG.mpr h')), hvp]
    rw [hsp, hix, hlv, hi0, hv0, hvsE, hlen, hhit.1, hhit.2, hridx, hel, hfl, hno, hmo, hfn, hnd, hs0, hsb, hsf]

/-- **Raw trace of `ssz_child_level` from `RdC`.** Two finished runs from admissible entries with
the same base and `sp`, at memories that agree on `RdC`, have the same accesses, calls and
length. -/
theorem pubN {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (agree : ∀ p, RdC m₁ a p → m₁ p = m₂ p) {n₁ n₂ : Nat} {o₁ o₂ : Crypto.RISCV64.CPU} {t₁ t₂ : List Ssz.RISCV64.Event}
    (h₁ : Ssz.RISCV64.runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁))
    (h₂ : Ssz.RISCV64.runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    Machine.accesses t₁ = Machine.accesses t₂ ∧ Machine.calls e₁.base t₁ = Machine.calls e₁.base t₂ ∧
      t₁.length = t₂.length := by
  have hP : pubOf e₁ m₁ a = pubOf e₂ m₂ a := pub_agreeN ent₁ adm₁ agree hsp
  have g₂ : Good e₁.base e₂ m₂ a (pubOf e₁ m₁ a) := by
    rw [hP, hb]; exact good_of ent₂ adm₂
  by_cases hg : IsGap m₁ a
  · obtain ⟨A, n, -, H⟩ := wholeGap e₁.base a (pubOf e₁ m₁ a) hg.1 hg.2
    obtain ⟨-, c₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := H e₁ m₁ (good_of ent₁ adm₁)
    obtain ⟨-, c₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := H e₂ m₂ g₂
    rw [← hb] at h₂
    have u₁ := Ssz.RISCV64.runWith_unique run₁ h₁
    have u₂ := Ssz.RISCV64.runWith_unique run₂ h₂
    simp only [Prod.mk.injEq] at u₁ u₂
    obtain ⟨-, rfl⟩ := u₁
    obtain ⟨-, rfl⟩ := u₂
    refine ⟨?_, ?_, ?_⟩
    · show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
      rw [acc₁, acc₂]
    · rw [calls₁, calls₂]
    · rw [len₁, len₂]
  · obtain ⟨A, n, -, H⟩ := whole e₁.base a (pubOf e₁ m₁ a) (hok_of ent₁ hg)
    obtain ⟨-, c₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := H e₁ m₁ (good_of ent₁ adm₁)
    obtain ⟨-, c₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := H e₂ m₂ g₂
    rw [← hb] at h₂
    have u₁ := Ssz.RISCV64.runWith_unique run₁ h₁
    have u₂ := Ssz.RISCV64.runWith_unique run₂ h₂
    simp only [Prod.mk.injEq] at u₁ u₂
    obtain ⟨-, rfl⟩ := u₁
    obtain ⟨-, rfl⟩ := u₂
    refine ⟨?_, ?_, ?_⟩
    · show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
      rw [acc₁, acc₂]
    · rw [calls₁, calls₂]
    · rw [len₁, len₂]

end Ssz.RISCV64.ssz_child_level
