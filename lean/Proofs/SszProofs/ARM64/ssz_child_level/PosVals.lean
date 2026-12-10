import SszProofs.ARM64.ssz_child_level.ContBr

/-!
POSITIONS mode of `ssz_child_level` against the reference: the scan of the field records of the
container node (`posIdx`) is `Descriptor.findPosition`, a scan that finds nothing is `childGap`, and
the record the scan finds gives the child slot and node (`Ref.cs`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields modePositions
  Descriptor descriptorAt TypeNode TypeField nodeAt fieldAt)
open Ssz.Reference (walkFrom childGap childLevel)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ofNat_inj64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro h; rw [h]

theorem ofNat_shr8 (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 8 = BitVec.ofNat 64 (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]

/-- The scan finds the first record whose word `g` is the index. -/
theorem scanK_spec (mem : Memory) (I : BitVec 64) (idx B : Nat) (g : Nat → Nat)
    (hI : I = BitVec.ofNat 64 idx) (hidx : idx < 2 ^ 64) :
    ∀ n k0, (∀ j, j < k0 + n → g j < 2 ^ 64) →
      (∀ j, j < n → mem.read64 (BitVec.ofNat 64 (B + 32 * (k0 + j)) + 24#64) >>> 8 =
        BitVec.ofNat 64 (g (k0 + j))) →
      (∀ k, scanK mem I n (BitVec.ofNat 64 (B + 32 * k0)) = some k →
        k < n ∧ g (k0 + k) = idx ∧ ∀ j, j < k → g (k0 + j) ≠ idx) ∧
      (scanK mem I n (BitVec.ofNat 64 (B + 32 * k0)) = none → ∀ j, j < n → g (k0 + j) ≠ idx) := by
  intro n
  induction n with
  | zero =>
    intro k0 _ _
    refine ⟨fun k hk => ?_, fun _ j hj => absurd hj (by omega)⟩
    simp [scanK] at hk
  | succ n ih =>
    intro k0 hg h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have hc : (mem.read64 (BitVec.ofNat 64 (B + 32 * k0) + 24#64) >>> 8 = I) ↔ g k0 = idx := by
      rw [h0, hI]; exact ofNat_inj64 (hg k0 (by omega)) hidx
    have hs : BitVec.ofNat 64 (B + 32 * k0) + 32#64 = BitVec.ofNat 64 (B + 32 * (k0 + 1)) := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_ofNat]
      exact congrArg _ (by omega)
    by_cases hq : g k0 = idx
    · refine ⟨fun k hk => ?_, fun hk => ?_⟩
      · simp only [scanK, hc, hq, ↓reduceIte] at hk
        have hk0 : k = 0 := (Option.some.inj hk).symm
        subst hk0
        exact ⟨by omega, by simpa using hq, fun j hj => absurd hj (by omega)⟩
      · simp only [scanK, hc, hq, ↓reduceIte] at hk
        cases hk
    · have h' : ∀ j, j < n → mem.read64 (BitVec.ofNat 64 (B + 32 * (k0 + 1 + j)) + 24#64) >>> 8 =
          BitVec.ofNat 64 (g (k0 + 1 + j)) := by
        intro j hj
        have := h (j + 1) (by omega)
        rw [show k0 + (j + 1) = k0 + 1 + j by omega] at this
        exact this
      have ih' := ih (k0 + 1) (fun j hj => hg j (by omega)) h'
      refine ⟨fun k hk => ?_, fun hk j hj => ?_⟩
      · simp only [scanK, hc, hq, ↓reduceIte, hs] at hk
        cases hsc : scanK mem I n (BitVec.ofNat 64 (B + 32 * (k0 + 1))) with
        | none => rw [hsc] at hk; simp at hk
        | some k' =>
          rw [hsc] at hk
          simp only [Option.map_some, Option.some.injEq] at hk
          subst hk
          obtain ⟨a1, a2, a3⟩ := ih'.1 k' hsc
          refine ⟨by omega, by rw [show k0 + (k' + 1) = k0 + 1 + k' by omega]; exact a2, fun j hj => ?_⟩
          rcases j with _ | j
          · simpa using hq
          · have := a3 j (by omega)
            rw [show k0 + (j + 1) = k0 + 1 + j by omega]
            exact this
      · simp only [scanK, hc, hq, ↓reduceIte, hs] at hk
        have hsc : scanK mem I n (BitVec.ofNat 64 (B + 32 * (k0 + 1))) = none := by
          cases hsc : scanK mem I n (BitVec.ofNat 64 (B + 32 * (k0 + 1))) with
          | none => rfl
          | some k' => rw [hsc] at hk; simp at hk
        rcases j with _ | j
        · simpa using hq
        · have := ih'.2 hsc j (by omega)
          rw [show k0 + (j + 1) = k0 + 1 + j by omega]
          exact this

theorem childGap_pos {D : Descriptor} {L : Level} {k : Nat} (hm : L.mode = modePositions) :
    childGap D L k = (D.positionField ((D.node? (D.nodeIndex L.a)).getD default) k).isNone := by
  unfold childGap
  simp [hm]

/-- A byte of the descriptor or of the `Ctx`. -/
def DescCtx (m : Crypto.Baseline.Memory) (a : Args) (p : BitVec 64) : Prop :=
  Ssz.Layout.descriptorBytes m a.desc p ∨ (Ssz.Layout.Within a.ctx 48 p ∧ ¬Ssz.Layout.Within (a.ctx + 24) 8 p)

theorem DescCtx.shared {m : Crypto.Baseline.Memory} {a : Args} {p : BitVec 64} (h : DescCtx m a p) :
    sharedReads m a.ctx a.desc p := h.elim Or.inl fun c => Or.inr (Or.inl (by have := c.1; unfold Ssz.Layout.Within at *; omega))

/-- The `flags` words the scan reads are bytes of the descriptor. -/
def ScanSh (m : Crypto.Baseline.Memory) (a : Args) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, P => (∀ p, Within (P + 24#64) 8 p → DescCtx m a p) ∧ ScanSh m a n (P + 32#64)

/-- The facts of the POSITIONS path. -/
structure PosVals (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop where
  ok : PosOk (s0 e.state) (W e.state) (cL e.state) (cC e.state) (cI e.state)
  gap : posIdx e.state = none ↔ childGap (D m a) (L m a) (idx m a) = true
  found : ∀ k, posIdx e.state = some k →
    rP (m0 e.state) (cL e.state) (posR e.state) = BitVec.ofNat 64 (Ref.cs m a).2.p ∧
    rA (m0 e.state) (cC e.state) (posR e.state) = BitVec.ofNat 64 ((D m a).nodeAddr (Ref.cs m a).1) ∧
    cB (m0 e.state) (cL e.state) = BitVec.ofNat 64 (Ref.cs m a).2.b ∧ (Ref.cs m a).2.form = formPlace
  len : ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64)).toNat =
    u64At m ((D m a).nodeAddr a.node + 8)
  sEl : ∀ p, Within (cN (m0 e.state) (cL e.state) + 16#64) 8 p → DescCtx m a p
  sFb : ∀ p, Within (cC e.state + 8#64) 8 p → DescCtx m a p
  sLn : ∀ p, Within (cN (m0 e.state) (cL e.state) + 8#64) 8 p → DescCtx m a p
  sScan : ScanSh m a ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64)).toNat
    (r0Of (m0 e.state) (cL e.state) (cC e.state))
  sTail : ∀ k, posIdx e.state = some k →
    (∀ p, Within (r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) + 8#64) 8 p →
      DescCtx m a p) ∧
    (∀ p, Within (r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) + 0#64) 8 p →
      DescCtx m a p) ∧
    (∀ p, Within (cC e.state + 0#64) 8 p → DescCtx m a p)

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem node_bytesD (he : entry m a) (j : Nat) (hj : j < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    ∀ p, Ssz.Layout.Within ((D m a).nodeAddr j + c) 8 p → DescCtx m a p := by
  have := node_rec he.1.1 j hj
  have hf := desc_fit he
  rw [show D m a = descriptorAt m a.desc from rfl] at *
  refine fun p hp => Or.inl ?_
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

theorem field_bytesD (he : entry m a) (j : Nat) (hj : j < (D m a).fieldsCount) (c : Nat) (hc : c + 8 ≤ 32) :
    ∀ p, Ssz.Layout.Within ((D m a).fieldAddr j + c) 8 p → DescCtx m a p := by
  have := field_rec he j hj
  have hf := desc_fit he
  rw [show D m a = descriptorAt m a.desc from rfl] at *
  refine fun p hp => Or.inl ?_
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

theorem ctx_bytesD (he : entry m a) (c : Nat) (hc : c + 8 ≤ 24) :
    ∀ p, Ssz.Layout.Within (a.ctx + c) 8 p → DescCtx m a p := by
  have hf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  refine fun p hp => Or.inr ⟨?_, ?_⟩ <;> unfold Ssz.Layout.Within at * <;> omega

theorem pos_vals (he : entry m a) (adm : Adm e m a) (hm : (L m a).mode = modePositions) : PosVals e m a := by
  obtain ⟨n, hn, hk, hch, hnl, hLa, hnn, hcnt, hl0, hfc⟩ := ChildPositions.pos_facts he hm
  have hcx := he.1.2
  have hcn : u64At m (a.ctx + 0) = a.desc + (D m a).nodesOffset := by rw [Nat.add_zero]; exact hcx.2.2.1
  have hcf : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := hcx.2.2.2.1
  have rN : cN (m0 e.state) (cL e.state) = BitVec.ofNat 64 ((D m a).nodeAddr a.node) := by
    show (m0 e.state).read64 (cL e.state + BitVec.ofNat 64 16) = _
    rw [rdL he adm 16 (by omega)]; rw [← hLa]; rfl
  obtain ⟨nf16, nb16⟩ := node_bytes he a.node hnl 16 (by omega)
  obtain ⟨nf8, nb8⟩ := node_bytes he a.node hnl 8 (by omega)
  have rE : (m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 16#64) = BitVec.ofNat 64 n.element := by
    rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_ofNat,
      rd0 adm nf16 fun p hp => Or.inl (Or.inl (nb16 p hp)), hnn]; rfl
  have rLn : (m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64) = BitVec.ofNat 64 n.length := by
    rw [rN, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
      rd0 adm nf8 fun p hp => Or.inl (Or.inl (nb8 p hp)), hnn]; rfl
  obtain ⟨cf8, cb8⟩ := ctx_bytes he 8 (by omega)
  obtain ⟨cf0, cb0⟩ := ctx_bytes he 0 (by omega)
  have rF : (m0 e.state).read64 (cC e.state + 8#64) = BitVec.ofNat 64 (a.desc + (D m a).fieldsOffset) := by
    rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
      rd0 adm cf8 fun p hp => Or.inl (Or.inl (cb8 p hp)), hcf]
  have rNB : (m0 e.state).read64 (cC e.state + 0#64) = BitVec.ofNat 64 (a.desc + (D m a).nodesOffset) := by
    rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, off_ofNat,
      rd0 adm (A := a.ctx + 0) cf0 fun p hp => Or.inl (Or.inl (cb0 p hp)), hcn]
  have rB : cB (m0 e.state) (cL e.state) = BitVec.ofNat 64 (L m a).b := rdL he adm 24 (by omega)
  obtain ⟨B, hB⟩ : ∃ B, B = (D m a).fieldAddr n.element := ⟨_, rfl⟩
  have r0 : r0Of (m0 e.state) (cL e.state) (cC e.state) = BitVec.ofNat 64 B := by
    show (m0 e.state).read64 (cC e.state + 8#64) +
      ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 16#64) <<< 5) = _
    rw [rF, rE, shl5, ← BitVec.ofNat_add, hB]
    try rfl
  have hlenlt : n.length < 2 ^ 64 := by rw [hnn]; exact lt64 _
  have hlen : ((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 8#64)).toNat = n.length := by
    rw [rLn]; exact toNat_ofNat_lt hlenlt
  let g : Nat → Nat := fun j => (((D m a).field? (n.element + j)).getD default).position
  have hX : ∀ j, B + 32 * j = (D m a).fieldAddr (n.element + j) := by
    intro j
    rw [hB]
    unfold Descriptor.fieldAddr Ssz.Layout.fieldStride
    omega
  have hgj : ∀ j, j < n.length → g j = u64At m ((D m a).fieldAddr (n.element + j) + 24) / 256 := by
    intro j hj
    have hf := ChildPositions.flags_pos (m := m) (a := a) n hfc j hj
    have hadd : a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * j + 24 =
        (D m a).fieldAddr (n.element + j) + 24 := by
      unfold Descriptor.fieldAddr Ssz.Layout.fieldStride
      show a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * j + 24 =
        a.desc + (D m a).fieldsOffset + 32 * (n.element + j) + 24
      omega
    rw [hadd] at hf
    exact hf.symm
  have hgl : ∀ j, j < n.length → g j < 2 ^ 64 := by
    intro j hj
    rw [hgj j hj]
    have := lt64 (m := m) ((D m a).fieldAddr (n.element + j) + 24)
    omega
  have hflag : ∀ j, j < n.length →
      (m0 e.state).read64 (BitVec.ofNat 64 (B + 32 * j) + 24#64) >>> 8 = BitVec.ofNat 64 (g j) := by
    intro j hj
    have hl := field_bytes he (n.element + j) (by omega) 24 (by omega)
    rw [hX j, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off_ofNat,
      rd0 adm hl.1 fun p hp => Or.inl (Or.inl (hl.2 p hp)), ofNat_shr8 _ (lt64 _), hgj j hj]
  have hI := cI_eq he adm
  have hidx : idx m a < 2 ^ 64 := lt64 _
  have hscan := scanK_spec (m0 e.state) (cI e.state) (idx m a) B g hI hidx n.length 0
    (fun j hj => hgl j (by omega)) (fun j hj => by rw [Nat.zero_add]; exact hflag j hj)
  have hposIdx : posIdx e.state = scanK (m0 e.state) (cI e.state) n.length (BitVec.ofNat 64 (B + 32 * 0)) := by
    unfold posIdx
    rw [hlen, r0, Nat.mul_zero, Nat.add_zero]
  have hi : (D m a).nodeIndex (L m a).a = a.node := by rw [hLa]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  have hpf : (D m a).positionField (((D m a).node? ((D m a).nodeIndex (L m a).a)).getD default) (idx m a) =
      (D m a).findPosition (idx m a) n.element n.length := by
    rw [hi, hn, Option.getD_some]; rfl
  -- the record a scan finds
  have hfound : ∀ k, posIdx e.state = some k →
      k < n.length ∧ (D m a).positionField (((D m a).node? ((D m a).nodeIndex (L m a).a)).getD default)
        (idx m a) = some (((D m a).field? (n.element + k)).getD default) := by
    intro k hk
    rw [hposIdx] at hk
    obtain ⟨a1, a2, a3⟩ := hscan.1 k hk
    refine ⟨a1, ?_⟩
    rw [hpf]
    exact ChildPositions.findPosition_first_some _ _ _ _ k a1 (by simpa [g] using a2)
      (fun j hj => by have := a3 j hj; simpa [g] using this)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rdokL he adm 16 (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
      exact rdokA he adm nf16 fun p hp => Or.inl (nb16 p hp)
    · rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact rdokA he adm cf8 fun p hp => Or.inl (cb8 p hp)
    · rw [rN, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact rdokA he adm nf8 fun p hp => Or.inl (nb8 p hp)
    · rw [hlen, r0]
      have key : ∀ n' k0, k0 + n' ≤ n.length →
          ScanOk (s0 e.state) (W e.state) n' (BitVec.ofNat 64 (B + 32 * k0)) := by
        intro n'
        induction n' with
        | zero => intros; trivial
        | succ n' ih =>
          intro k0 hk0
          refine ⟨?_, ?_⟩
          · have hl := field_bytes he (n.element + k0) (by omega) 24 (by omega)
            rw [hX k0, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
            exact rdokA he adm hl.1 fun p hp => Or.inl (hl.2 p hp)
          · have hs : BitVec.ofNat 64 (B + 32 * k0) + 32#64 = BitVec.ofNat 64 (B + 32 * (k0 + 1)) := by
              rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_ofNat]
              exact congrArg _ (by omega)
            rw [hs]
            exact ih (k0 + 1) (by omega)
      have := key n.length 0 (by omega)
      rwa [Nat.mul_zero, Nat.add_zero] at this
    · intro k hk
      obtain ⟨hkl, -⟩ := hfound k hk
      have hR : r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) =
          BitVec.ofNat 64 ((D m a).fieldAddr (n.element + k)) := by
        rw [r0, off_ofNat, ← hX k]
      have hlk := field_bytes he (n.element + k) (by omega) 8 (by omega)
      have hl0 := field_bytes he (n.element + k) (by omega) 0 (by omega)
      refine ⟨rdokL he adm 24 (by omega), ?_, ?_, ?_⟩
      · show RdOk (s0 e.state) (W e.state) (r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) + 8#64)
        rw [hR, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
        exact rdokA he adm hlk.1 fun p hp => Or.inl (hlk.2 p hp)
      · show RdOk (s0 e.state) (W e.state) (r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) + 0#64)
        rw [hR, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
        exact rdokA he adm hl0.1 fun p hp => Or.inl (hl0.2 p hp)
      · rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
        exact rdokA he adm cf0 fun p hp => Or.inl (cb0 p hp)
  · constructor
    · intro hn0
      rw [childGap_pos hm, hpf]
      rw [hposIdx] at hn0
      have := hscan.2 hn0
      rw [ChildPositions.findPosition_first_none _ _ _ _ (fun j hj => by simpa [g] using this j hj)]
      rfl
    · intro hg
      cases hp : posIdx e.state with
      | none => rfl
      | some k =>
        obtain ⟨-, hpk⟩ := hfound k hp
        rw [childGap_pos hm, hpk] at hg
        cases hg
  · intro k hk
    obtain ⟨hkl, hpk⟩ := hfound k hk
    have hcs := ChildSlot.childSlot_pos (D m a) m (L m a) (idx m a) hm _ hpk
    have hcs' : Ref.cs m a = _ := hcs
    have hpr : posR e.state = BitVec.ofNat 64 ((D m a).fieldAddr (n.element + k)) := by
      unfold posR
      rw [hk, Option.getD_some, r0, off_ofNat, ← hX k]
    have hfd : ((D m a).field? (n.element + k)).getD default = fieldAt m ((D m a).fieldAddr (n.element + k)) := by
      unfold Descriptor.field?
      rw [if_pos (by omega)]
      rfl
    have hl0 := field_bytes he (n.element + k) (by omega) 0 (by omega)
    have hl8 := field_bytes he (n.element + k) (by omega) 8 (by omega)
    have rMO : (m0 e.state).read64 (BitVec.ofNat 64 ((D m a).fieldAddr (n.element + k)) + 8#64) =
        BitVec.ofNat 64 (((D m a).field? (n.element + k)).getD default).memOffset := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
        rd0 adm hl8.1 fun p hp => Or.inl (Or.inl (hl8.2 p hp)), hfd]; rfl
    have rFN : (m0 e.state).read64 (BitVec.ofNat 64 ((D m a).fieldAddr (n.element + k)) + 0#64) =
        BitVec.ofNat 64 (((D m a).field? (n.element + k)).getD default).node := by
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, off_ofNat,
        rd0 adm (A := (D m a).fieldAddr (n.element + k) + 0) hl0.1 fun p hp => Or.inl (Or.inl (hl0.2 p hp)), hfd]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · show cB (m0 e.state) (cL e.state) + (m0 e.state).read64 (posR e.state + 8#64) = _
      rw [rB, hpr, rMO, ← BitVec.ofNat_add, hcs']
    · show (m0 e.state).read64 (cC e.state + 0#64) +
        (m0 e.state).read64 (posR e.state + 0#64) * (0x48#16 : BitVec 16).zeroExtend 64 = _
      rw [rNB, hpr, rFN, hcs', show ((0x48#16 : BitVec 16).zeroExtend 64) = BitVec.ofNat 64 72 from by decide,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      unfold Descriptor.nodeAddr Ssz.Layout.nodeStride
      rw [Nat.mul_comm _ 72]; rfl
    · rw [rB, hcs']
    · rw [hcs']
  · rw [hlen, hnn]; rfl
  · rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]; exact nat8 nf16 (node_bytesD he a.node hnl 16 (by omega))
  · rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact nat8 cf8 (ctx_bytesD he 8 (by omega))
  · rw [rN, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact nat8 nf8 (node_bytesD he a.node hnl 8 (by omega))
  · rw [hlen, r0]
    have key : ∀ n' k0, k0 + n' ≤ n.length → ScanSh m a n' (BitVec.ofNat 64 (B + 32 * k0)) := by
      intro n'
      induction n' with
      | zero => intros; trivial
      | succ n' ih =>
        intro k0 hk0
        refine ⟨?_, ?_⟩
        · have hl := field_bytes he (n.element + k0) (by omega) 24 (by omega)
          rw [hX k0, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
          exact nat8 hl.1 (field_bytesD he (n.element + k0) (by omega) 24 (by omega))
        · have hs : BitVec.ofNat 64 (B + 32 * k0) + 32#64 = BitVec.ofNat 64 (B + 32 * (k0 + 1)) := by
            rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_ofNat]
            exact congrArg _ (by omega)
          rw [hs]
          exact ih (k0 + 1) (by omega)
    have := key n.length 0 (by omega)
    rwa [Nat.mul_zero, Nat.add_zero] at this
  · intro k hk
    obtain ⟨hkl, -⟩ := hfound k hk
    have hR : r0Of (m0 e.state) (cL e.state) (cC e.state) + BitVec.ofNat 64 (32 * k) =
        BitVec.ofNat 64 ((D m a).fieldAddr (n.element + k)) := by
      rw [r0, off_ofNat, ← hX k]
    have hlk := field_bytes he (n.element + k) (by omega) 8 (by omega)
    have hl0 := field_bytes he (n.element + k) (by omega) 0 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hR, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact nat8 hlk.1 (field_bytesD he (n.element + k) (by omega) 8 (by omega))
    · rw [hR, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact nat8 (A := (D m a).fieldAddr (n.element + k)) (c := 0) hl0.1 (field_bytesD he (n.element + k) (by omega) 0 (by omega))
    · rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact nat8 (A := a.ctx) (c := 0) cf0 (ctx_bytesD he 0 (by omega))

end

end Ssz.ARM64.ssz_child_level
