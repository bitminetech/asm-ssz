import SszProofs.ARM64.ssz_child_level.VarBr

/-!
The fields mode of `ssz_child_level` against the reference: the container node
`level.a`, its `element`, the field record `element + index` of the `Ctx`
fields table, and the child slot and node (`cP`, `cB`, `cA`) of `Ref.cs`.
Also `rdokA`: `RdOk` of 8 contract bytes that are not in `W`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields Descriptor
  descriptorAt TypeNode TypeField nodeAt fieldAt modePositions)
open Ssz.Reference (walkFrom)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem shl5 (n : Nat) : (BitVec.ofNat 64 n) <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

/-- `RdOk` of 8 bytes outside `W`. -/
theorem rdokA (he : entry m a) (adm : Adm e m a) {A c : Nat} (hA : A + c + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within (A + c) 8 p →
      sharedReads m a.ctx a.desc p ∨ slotSpan (D m a) m a.node a.slot p ∨ Ssz.Layout.Within a.level 64 p) :
    RdOk (s0 e.state) (W e.state) (BitVec.ofNat 64 A + BitVec.ofNat 64 c) := by
  rw [off_ofNat]
  refine rdok0 adm hA (fun p hp => ?_) (fun p hp => notW he adm (h p hp))
  rcases h p hp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · refine Or.inr (Or.inl ?_); unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega

/-- `RdOk` of a `Level` field below the walk fields. -/
theorem rdokL (he : entry m a) (adm : Adm e m a) (j : Nat) (hj : j + 8 ≤ 64) :
    RdOk (s0 e.state) (W e.state) (cL e.state + BitVec.ofNat 64 j) := by
  have hf := lvl_fit he
  rw [cL_eq adm]
  exact rdokA he adm (by omega) fun p hp => Or.inr (Or.inr (by unfold Ssz.Layout.Within at *; omega))

/-- `RdOk` outside `W0` of a `Level` field. -/
theorem rdokL0 (he : entry m a) (adm : Adm e m a) (j : Nat) (hj : j + 8 ≤ 96) :
    RdOk (s0 e.state) (W0 e.state) (cL e.state + BitVec.ofNat 64 j) := by
  have hf := lvl_fit he
  rw [cL_eq adm, off_ofNat]
  have hr : ∀ p, Ssz.Layout.Within (a.level + j) 8 p → readable m a p := fun p hp =>
    Or.inr (Or.inl (by unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega))
  exact rdok0 adm (by omega) hr fun p hp => notW0 he adm (hr p hp)

theorem desc_fit (he : entry m a) : a.desc + (D m a).size ≤ 2 ^ 64 := he.1.1.2.1

/-- Bytes of node record `j` at offset `c`. -/
theorem node_bytes (he : entry m a) (j : Nat) (hj : j < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    (D m a).nodeAddr j + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within ((D m a).nodeAddr j + c) 8 p →
      sharedReads m a.ctx a.desc p := by
  have := node_rec he.1.1 j hj
  have hf := desc_fit he
  rw [show D m a = descriptorAt m a.desc from rfl] at *
  refine ⟨by omega, fun p hp => Or.inl ?_⟩
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

theorem field_rec (he : entry m a) (j : Nat) (hj : j < (D m a).fieldsCount) :
    a.desc ≤ (D m a).fieldAddr j ∧ (D m a).fieldAddr j + 32 ≤ a.desc + (D m a).size := by
  obtain ⟨_, _, _, _, _, _, h2, _⟩ := he.1.1
  rw [show D m a = descriptorAt m a.desc from rfl] at *
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  simp only [e2] at h2
  unfold Descriptor.fieldAddr
  rw [e2]
  have : (descriptorAt m a.desc).base = a.desc := rfl
  rw [this]
  constructor
  · omega
  · have : 32 * j + 32 ≤ 32 * (descriptorAt m a.desc).fieldsCount := by omega
    omega

/-- Bytes of field record `j` at offset `c`. -/
theorem field_bytes (he : entry m a) (j : Nat) (hj : j < (D m a).fieldsCount) (c : Nat) (hc : c + 8 ≤ 32) :
    (D m a).fieldAddr j + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within ((D m a).fieldAddr j + c) 8 p →
      sharedReads m a.ctx a.desc p := by
  have := field_rec he j hj
  have hf := desc_fit he
  rw [show D m a = descriptorAt m a.desc from rfl] at *
  refine ⟨by omega, fun p hp => Or.inl ?_⟩
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩

/-- Bytes of the `Ctx` at offset `c`. -/
theorem ctx_bytes (he : entry m a) (c : Nat) (hc : c + 8 ≤ 64) :
    a.ctx + c + 8 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within (a.ctx + c) 8 p → sharedReads m a.ctx a.desc p := by
  have hf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  refine ⟨by omega, fun p hp => Or.inr (Or.inl ?_)⟩
  unfold Ssz.Layout.Within at *; omega

/-- Bytes in natural-number form. -/
theorem nat8 {A c : Nat} (hA : A + c + 8 ≤ 2 ^ 64) {Q : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within (A + c) 8 p → Q p) :
    ∀ p, Within (BitVec.ofNat 64 A + BitVec.ofNat 64 c) 8 p → Q p := by
  intro p hp
  rw [off_ofNat, within_nat_iff hA] at hp
  exact h p hp

/-- The facts of the fields path. -/
structure ContVals (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop where
  ok : ContOk (s0 e.state) (W e.state) (cL e.state) (cC e.state) (cI e.state)
  sE : ∀ p, Within (cN (m0 e.state) (cL e.state) + 16#64) 8 p → sharedReads m a.ctx a.desc p
  sF : ∀ p, Within (cC e.state + 8#64) 8 p → sharedReads m a.ctx a.desc p
  sMO : ∀ p, Within (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 8#64) 8 p →
    sharedReads m a.ctx a.desc p
  sFN : ∀ p, Within (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 0#64) 8 p →
    sharedReads m a.ctx a.desc p
  sNB : ∀ p, Within (cC e.state + 0#64) 8 p → sharedReads m a.ctx a.desc p
  p : cP (m0 e.state) (cL e.state) (cC e.state) (cI e.state) = BitVec.ofNat 64 (Ref.cs m a).2.p
  b : cB (m0 e.state) (cL e.state) = BitVec.ofNat 64 (Ref.cs m a).2.b
  form : (Ref.cs m a).2.form = formPlace
  node : cA (m0 e.state) (cL e.state) (cC e.state) (cI e.state) = BitVec.ofNat 64 ((D m a).nodeAddr (Ref.cs m a).1)

theorem cont_vals (he : entry m a) (adm : Adm e m a) (hf : (L m a).mode ≠ modeFixed)
    (hv : (L m a).mode ≠ modeVariable) (hp : (L m a).mode ≠ modePositions) : ContVals e m a := by
  obtain ⟨n, f, hn, hLa, hlt, hfd, hcs, _⟩ := Ref.fields_facts he hf hv hp
  have hnl := MerkleReaders.node_lt hn
  have hnn : n = nodeAt m ((D m a).nodeAddr a.node) := by
    unfold Descriptor.node? at hn; rw [if_pos hnl] at hn; cases hn; rfl
  have hff : f = fieldAt m ((D m a).fieldAddr (n.element + idx m a)) := by
    unfold Descriptor.field? at hfd; rw [if_pos hlt] at hfd; cases hfd; rfl
  have hcx := he.1.2
  have hcn : u64At m (a.ctx + 0) = a.desc + (D m a).nodesOffset := by rw [Nat.add_zero]; exact hcx.2.2.1
  have hcf : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := hcx.2.2.2.1
  -- the reads
  have rN : cN (m0 e.state) (cL e.state) = BitVec.ofNat 64 ((D m a).nodeAddr a.node) := by
    show (m0 e.state).read64 (cL e.state + BitVec.ofNat 64 16) = _
    rw [rdL he adm 16 (by omega)]; rw [← hLa]; rfl
  obtain ⟨nf16, nb16⟩ := node_bytes he a.node hnl 16 (by omega)
  have rE : (m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 16#64) = BitVec.ofNat 64 n.element := by
    rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_ofNat,
      rd0 adm nf16 fun p hp => Or.inl (Or.inl (nb16 p hp)), hnn]; rfl
  obtain ⟨cf8, cb8⟩ := ctx_bytes he 8 (by omega)
  obtain ⟨cf0, cb0⟩ := ctx_bytes he 0 (by omega)
  have rF : (m0 e.state).read64 (cC e.state + 8#64) = BitVec.ofNat 64 (a.desc + (D m a).fieldsOffset) := by
    rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
      rd0 adm cf8 fun p hp => Or.inl (Or.inl (cb8 p hp)), hcf]
  have rNB : (m0 e.state).read64 (cC e.state + 0#64) = BitVec.ofNat 64 (a.desc + (D m a).nodesOffset) := by
    rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, off_ofNat,
      rd0 adm (A := a.ctx + 0) cf0 fun p hp => Or.inl (Or.inl (cb0 p hp)), hcn]
  have rR : cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) =
      BitVec.ofNat 64 ((D m a).fieldAddr (n.element + idx m a)) := by
    show (m0 e.state).read64 (cC e.state + 8#64) +
      (((m0 e.state).read64 (cN (m0 e.state) (cL e.state) + 16#64) + cI e.state) <<< 5) = _
    rw [rF, rE, cI_eq he adm, ← BitVec.ofNat_add, shl5, ← BitVec.ofNat_add]
    rfl
  obtain ⟨ff8, fb8⟩ := field_bytes he _ hlt 8 (by omega)
  obtain ⟨ff0, fb0⟩ := field_bytes he _ hlt 0 (by omega)
  have rMO : (m0 e.state).read64 (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 8#64) =
      BitVec.ofNat 64 f.memOffset := by
    rw [rR, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
      rd0 adm ff8 fun p hp => Or.inl (Or.inl (fb8 p hp)), hff]; rfl
  have rFN : (m0 e.state).read64 (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 0#64) =
      BitVec.ofNat 64 f.node := by
    rw [rR, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, off_ofNat,
      rd0 adm (A := (D m a).fieldAddr (n.element + idx m a) + 0) ff0 fun p hp => Or.inl (Or.inl (fb0 p hp)), hff]; rfl
  have rB : cB (m0 e.state) (cL e.state) = BitVec.ofNat 64 (L m a).b := rdL he adm 24 (by omega)
  refine ⟨⟨rdokL he adm 16 (by omega), ?_, ?_, rdokL he adm 24 (by omega), ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
    exact rdokA he adm nf16 fun p hp => Or.inl (nb16 p hp)
  · rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    exact rdokA he adm cf8 fun p hp => Or.inl (cb8 p hp)
  · rw [rR, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    exact rdokA he adm ff8 fun p hp => Or.inl (fb8 p hp)
  · rw [rR, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact rdokA he adm ff0 fun p hp => Or.inl (fb0 p hp)
  · rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact rdokA he adm cf0 fun p hp => Or.inl (cb0 p hp)
  · rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]; exact nat8 nf16 nb16
  · rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact nat8 cf8 cb8
  · rw [rR, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; exact nat8 ff8 fb8
  · rw [rR, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]; exact nat8 (A := (D m a).fieldAddr (n.element + idx m a)) (c := 0) ff0 fb0
  · rw [cC_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]; exact nat8 (A := a.ctx) (c := 0) cf0 cb0
  · show cB (m0 e.state) (cL e.state) + (m0 e.state).read64 (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 8#64) = _
    rw [rB, rMO, ← BitVec.ofNat_add, hcs]
  · rw [rB, hcs]
  · rw [hcs]
  · show (m0 e.state).read64 (cC e.state + 0#64) +
      (m0 e.state).read64 (cR (m0 e.state) (cL e.state) (cC e.state) (cI e.state) + 0#64) *
        (0x48#16 : BitVec 16).zeroExtend 64 = _
    rw [rNB, rFN, hcs, show ((0x48#16 : BitVec 16).zeroExtend 64) = BitVec.ofNat 64 72 from by decide,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    unfold Descriptor.nodeAddr Ssz.Layout.nodeStride
    rw [Nat.mul_comm f.node 72]; rfl

end

end Ssz.ARM64.ssz_child_level
