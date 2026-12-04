import SszProofs.ARM64.ssz_decode_value.Leaf
import SszProofs.Reference.EncodeComposesNodes

/-!
Group (f), shared facts: the field records of a container call and the pass locals of the
frame (`S0 + 160` to `S0 + 192`).

- `fsl m a`: the field records the walk uses; `fa m a k`: the address of record `k`;
  `fsl_len`, `fsl_get`, `fcount` (a container's records lie in the field table), `fa_ge`,
  `fa_fit`.
- `frec`: a word of a field record after ENTER (`RdOk`, its value, `Good` of the load).
- `fields_T0`: the `fields` word of the `Ctx`.
- `loc_ws`, `loc_wr`, `loc_rd`, `good_loc`: the frame words from `S0 + 96`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeField descriptorAt fieldAt)
open Ssz.Reference (nodeRec fieldRec fieldRecs fieldVariable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The field records of the call's node. -/
abbrev fsl (m : Bytes) (a : Args) : List TypeField := fieldRecs (D m a) (nd m a)

/-- The address of field record `k` of the call's node. -/
def fa (m : Bytes) (a : Args) (k : Nat) : Nat := (D m a).fieldAddr ((nd m a).element + k)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem fsl_len : (fsl m a).length = (nd m a).length := by simp [fsl, fieldRecs]

theorem fsl_get {k : Nat} (hk : k < (fsl m a).length) : (fsl m a)[k] = fieldAt m (fa m a k) := by
  simp [fsl, fieldRecs, fieldRec, fa]; rfl

/-- A container's field records lie in the descriptor's field table. -/
theorem fcount (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    (nd m a).element + (nd m a).length ≤ (D m a).fieldsCount := by
  obtain ⟨_, hN, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hi := (node_of he).1
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D m a) hi
  unfold nd at hk ⊢
  generalize nodeRec (D m a) (nodeIndex m a) = n at hn hk ⊢
  obtain ⟨fs, hfs, hne, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D m a) hN _ _ hn hk
  have hfl := Ssz.Proofs.Reference.MerkleNodes.fieldsOf_length (D m a) _ fs hfs
  have hpos : 1 ≤ n.length := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hfl; omega
  obtain ⟨hl, hget⟩ := Ssz.Proofs.Reference.MerkleBase.option_mapM_spec _ _ fs hfs
  have h := hget (n.length - 1) (by simp only [List.length_range]; omega) (by omega)
  simp only [List.getElem_range] at h
  unfold Ssz.Layout.Descriptor.field? at h
  split at h
  · omega
  · cases h

theorem fa_ge (he : entry m a) (k : Nat) : a.desc + 48 + 32 * k ≤ fa m a k := by
  obtain ⟨_, _, h1, _, h2, _⟩ := he.1.1
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  have e3 : Ssz.Layout.descFixed = 48 := rfl
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  show a.desc + 48 + 32 * k ≤ (descriptorAt m a.desc).fieldAddr _
  unfold Ssz.Layout.Descriptor.fieldAddr
  rw [hb, e2]; rw [e3] at h1
  have : 32 * k ≤ 32 * ((nd m a).element + k) := by omega
  omega

/-- The record of field `k ≤ length` of a container ends within the descriptor. -/
theorem fa_fit (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k ≤ (nd m a).length) : fa m a k ≤ a.desc + (D m a).size ∧ a.desc + (D m a).size ≤ 2 ^ 64 := by
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := he.1.1
  have hc := fcount he hk
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  refine ⟨?_, hfit⟩
  show (descriptorAt m a.desc).fieldAddr _ ≤ a.desc + (descriptorAt m a.desc).size
  unfold Ssz.Layout.Descriptor.fieldAddr
  rw [hb, e2]; simp only [e2] at h2
  have : 32 * ((nd m a).element + k) ≤ 32 * (descriptorAt m a.desc).fieldsCount := by
    have : (nd m a).element + k ≤ (descriptorAt m a.desc).fieldsCount := by
      show _ ≤ (D m a).fieldsCount; omega
    omega
  omega

/-- A word of field record `k < length` after ENTER. -/
theorem frec (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k < (nd m a).length) {c : Nat} (hc : c + 8 ≤ 32) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 (fa m a k + c)) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 (fa m a k + c)) = BitVec.ofNat 64 (u64At m (fa m a k + c)) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 (fa m a k + c))] := by
  obtain ⟨h1, h2⟩ := fa_fit he hk (k := k + 1) (by omega)
  have hs : fa m a (k + 1) = fa m a k + 32 := by
    unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega
  have hg := fa_ge he k
  have r : ∀ q, Ssz.Layout.Within (fa m a k + c) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inl (by unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by
      show q.toNat < a.desc + (D m a).size; omega⟩))
  exact ⟨rdok he A (by omega) r, rd_val0 A (by omega) r, good_rd A (by omega) r o⟩

/-- The `fields` word of the `Ctx` after ENTER. -/
theorem fields_T0 (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 8#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 8#64) = BitVec.ofNat 64 (a.desc + (D m a).fieldsOffset) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 8#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have r : ∀ q, Ssz.Layout.Within (a.ctx + 8) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have e8 : BitVec.ofNat 64 a.ctx + 8#64 = BitVec.ofNat 64 (a.ctx + 8) := ofNat_add _ _
  rw [e8]
  refine ⟨rdok he A (by omega) r, ?_, good_rd A (by omega) r o⟩
  rw [rd_val0 A (by omega) r]
  have h2 : Ssz.Layout.ctxFields m a.ctx = a.desc + (descriptorAt m a.desc).fieldsOffset := he.1.2.2.2.2.1
  unfold Ssz.Layout.ctxFields at h2
  rw [h2]; rfl

/-! ## The frame words from `S0 + 96` -/

theorem loc_ws (A : Adm e m a) {c : Nat} (h1 : 96 ≤ c) (h2 : c + 8 ≤ 192) :
    ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p → WS e m a p := by
  intro p hp
  refine Or.inr ⟨within_frame A h2 hp, ?_⟩
  have := A.stackRoom; have := (stack192 : 192 ≤ levelStack m a); have := A.spAligned
  unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega

theorem loc_byte (A : Adm e m a) {c : Nat} (h2 : c < 192) :
    (T0 e).mem.canWrite (S0 e.state + BitVec.ofNat 64 c) 1 = true ∧
      (T0 e).mem.canRead (S0 e.state + BitVec.ofNat 64 c) 1 = true := by
  rw [(enter_regs e.state 192).2.2.2.2.2, enter_canWrite]
  have e1 : S0 e.state + BitVec.ofNat 64 c = e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 c := rfl
  rw [e1]
  have hp := A.stackPerm _ (frame_k A h2)
  exact ⟨hp.2, enter_canRead _ _ _ _ 1 hp.1⟩

theorem loc_wr (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (cx : Ctx e.base e.sha (T0 e) F W u) {c : Nat} (h2 : c + 8 ≤ 192) :
    u.mem.canWrite (S0 e.state + BitVec.ofNat 64 c) 8 = true := by
  have h : ∀ k, k < 192 → u.mem.canWrite (S0 e.state + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    rw [(cx.keep _).2]; exact (loc_byte A hk).1
  have := canWrite_range _ (S0 e.state) 192 c 8 h2 (fun k hk => by simpa using h k hk)
  simpa using this

theorem loc_rd (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (cx : Ctx e.base e.sha (T0 e) F W u) {c : Nat} (h2 : c + 8 ≤ 192) :
    u.mem.canRead (S0 e.state + BitVec.ofNat 64 c) 8 = true := by
  have h : ∀ k, k < 192 → u.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true := fun k hk =>
    (cx.keep _).1 (loc_byte A hk).2
  have := canRead_range _ (S0 e.state) 192 c 8 h2 (fun k hk => by simpa using h k hk)
  simpa using this

theorem good_loc (A : Adm e m a) {c : Nat} (h2 : c + 8 ≤ 192) (o : Nat) (w : Bool) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp w (S0 e.state + BitVec.ofNat 64 c)] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ownOk_aev (low0 A) fun p hp => Or.inl (within_frame A h2 hp)

end

end Ssz.ARM64.ssz_decode_value
