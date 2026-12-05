import SszProofs.ARM64.ssz_decode_value.LeafA3
import SszProofs.ARM64.ssz_decode_value.KeepFrame

/-!
Group (a), the end of the fixed size leaf (5424 to 5468): `cursor.pos := pos + ssz_size`,
`COPY_IN` of the `ssz_size` encoding bytes to `slot.p` in write mode, `b 288`.

- `ssz_le_mem`, `leaf_vr`: the leaf's bytes `[slot.p, slot.p + ssz_size)` lie in the value
  region (in place, `ssz_size ≤ mem_size`).
- `cur_pos`: the cursor after `cursor.pos := x`.
- `cur_keep`: `CurAt` over a stretch that keeps the cursor bytes and adds no store.
- `leafSt`: the walk state of an accepted leaf.
- `leaf_ok`: from the state at 5424, `Done` by `J288`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem ssz_le_mem (he : entry m a) (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer)
    (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) : (nd m a).sszSize ≤ (nd m a).memSize := by
  have hN := (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []).2.1
  exact Ssz.Proofs.Reference.MerkleWalkBounds.flat_ssz_le_mem _ hN _ _
    (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (node_of he).1) ⟨hk7, hk9⟩

theorem inPlace_eq (he : entry m a) (hz : (nd m a).sszSize ≠ 0) : inPlace m a = (nd m a).memSize := by
  unfold inPlace
  rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1]
  exact if_pos hz

/-- The leaf's bytes lie in the value region in write mode. -/
theorem leaf_vr (he : entry m a) (hw : writes m a = true) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize ≠ 0) (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer)
    (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) :
    (slotRef m a).p + (nd m a).sszSize ≤ 2 ^ 64 ∧
      ∀ j, j < (nd m a).sszSize → valueRegion m a (BitVec.ofNat 64 ((slotRef m a).p + j)) := by
  have hle := ssz_le_mem he hk9 hk7
  have hip := inPlace_eq he hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
  obtain ⟨hf, _, _⟩ := (writeRegion_iff m a).mp wr hw
  rw [if_pos hpl] at hf
  obtain ⟨hf1, _⟩ := hf
  unfold Ssz.Layout.Fits at hf1
  rw [hip] at hf1
  refine ⟨by omega, fun j hj => ?_⟩
  unfold valueRegion
  rw [if_pos hpl, hip]
  left
  unfold Ssz.Layout.Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The cursor after `cursor.pos := x` (no store added). -/
theorem cur_pos {u v : State} {st : DState} {x : BitVec 64} (he : entry m a) (cur : CurAt m a u st)
    (hs : st.writes = []) (hm : v.mem = u.mem.write64 (BitVec.ofNat 64 a.cursor + 0#64) x) {n : Nat}
    (hx : x.toNat = n) : CurAt m a v { st with pos := n } := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  refine ⟨?_, ?_, fun _ p y h => by simp [hs, lastStore] at h⟩
  · rw [u64At_read64 _ v.mem (fun _ => rfl), ← BitVec.add_zero (BitVec.ofNat 64 a.cursor), hm,
      read64_write64_same, hx]
  · rw [← cur.next]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    rw [hm]
    apply read8_write64_out
    unfold Within Ssz.Layout.addr; bv_omega

/-- `CurAt` over a stretch that keeps the cursor bytes, for a state without stores. -/
theorem cur_keep {u v : State} {st : DState} (cur : CurAt m a u st) (hs : st.writes = [])
    (h : ∀ i, i < 16 → v.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u.mem.read8 (Ssz.Layout.addr (a.cursor + i))) :
    CurAt m a v st := by
  refine ⟨?_, ?_, fun _ p y hp => by simp [hs, lastStore] at hp⟩
  · rw [← cur.pos]; apply Ssz.ARM64.Contract.u64At_congr; intro i hi; exact h i (by omega)
  · rw [← cur.next]; apply Ssz.ARM64.Contract.u64At_congr; intro i hi
    have := h (8 + i) (by omega); rwa [show a.cursor + (8 + i) = a.cursor + 8 + i by omega] at this

/-- The walk state of an accepted leaf. -/
def leafSt (m : Bytes) (a : Args) : DState :=
  { st0 m a with pos := pos m a + (nd m a).sszSize }.store
    ((slotRef m a).p, Ssz.Layout.bytesAt m (pos m a) (nd m a).sszSize)

theorem good_one (A : Adm e m a) (o : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) [pev e.base o (T0 e).sp] :=
  good_pev1 A o

/-- Finish the accepted leaf copy and keep each byte outside its stores. -/
theorem leaf_ready (hB : ∀ m a, 2 ^ 70 ≤ stB m a) (he : entry m a) (A : Adm e m a)
    {u : State} {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 160)
    (pc : u.pc = e.base + BitVec.ofNat 64 5424)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a))
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize))
    (cur : CurAt m a u (st0 m a)) :
    ∃ v L, Core e m a v L ∧ L.length + 32 ≤ stB m a ∧ v.pc = e.base + BitVec.ofNat 64 7052 ∧
      CurAt m a v (leafSt m a) ∧ (KeepsUnstored m a u (st0 m a) → KeepsUnstored m a v (leafSt m a)) := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have sslt := ssz_lt he
  have hB' := hB m a
  -- 5424: cursor.pos := pos + ssz
  obtain ⟨u1, s1, c1, pc1, m1, g1, _⟩ := step_str (ret := ret e) core.ctx pc (by decide) i5424
    (by rw [core.x21]; exact canWrite_range _ _ 16 0 8 (by omega) (fun k hk => cur_wr_u A hc core.ctx hk))
    (by rw [core.x21]; intro p hp; refine Or.inl (Or.inl ?_)
        rw [ofNat_add, within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega)
  rw [core.x21, x12] at m1
  rw [core.x21] at s1
  have cur1 : CurAt m a u1 { st0 m a with pos := pos m a + (nd m a).sszSize } :=
    cur_pos he cur rfl m1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have core1 := core.ext s1 c1 (good_cur he A (c := 0) (by omega) 5424 true)
    (fun j _ => g1 j)
    (fun p hp => by
      rw [m1]
      apply read8_write64_out
      intro hw
      apply cur_not_fr A (p := p) _ (by rw [sp_T0]; exact hp)
      rw [ofNat_add, within_nat_iff (by omega)] at hw; unfold Ssz.Layout.Within at hw ⊢; omega)
  -- 5428: COPY_IN
  obtain ⟨u2, evs2, core2, hl2, pc2, cop, oth, regs2⟩ := copy_dec he A copyIn5428 (by decide) (by decide) core1 pc1
    (src := pos m a) (dst := (slotRef m a).p) (k := (nd m a).sszSize)
    (by rw [g1]; exact x11) (by rw [g1]; exact x22) (by rw [g1]; exact x10) (Nat.le_refl _) hfit
    (fun hw => leaf_vr he hw hpl hz hk9 hk7)
  -- 5468: b 288
  obtain ⟨u3, s3, c3, j3⟩ := step_b (ret := ret e) (d := 7052) core2.ctx pc2 (by decide) i5468 (by decide)
  have core3 := core2.ext s3 c3 (good_pev1 A 5468) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
  -- the cursor and the store
  have curb : ∀ i, i < 16 → u3.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u1.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    rw [j3.mem]
    apply oth
    intro hw j hj h
    have hv := (leaf_vr he hw hpl hz hk9 hk7).2 j hj
    rw [← h] at hv
    exact (vr_facts he A hw hv).2.2.2.2.1 (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have cur3 := cur_keep cur1 rfl curb
  have cur' : CurAt m a u3 (leafSt m a) := by
    refine ⟨cur3.pos, cur3.next, fun hw q x h => ?_⟩
    simp only [leafSt, st0, Ssz.Reference.DState.store, List.nil_append, lastStore] at h
    split at h
    · rename_i hq
      simp only [Option.some.injEq] at h
      subst h
      rw [Ssz.Layout.bytesAt_size] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hj : q - (slotRef m a).p < (nd m a).sszSize := by omega
      rw [Ssz.Proofs.Reference.DecodeStores.bytesAt_get! _ _ _ hj]
      have cp := cop hw _ hj
      rw [show (slotRef m a).p + (q - (slotRef m a).p) = q by omega, ← j3.mem] at cp
      unfold Ssz.Layout.byteAt
      exact congrArg (fun b => (⟨b⟩ : UInt8)) cp
    · exact absurd h (by simp)
  refine ⟨u3, _, core3, ?_, j3.pc, cur', ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro kept
    have kept1 := kept.outside he A (v := u1) (fun p _ hc' => by
      rw [m1]
      apply read8_write64_out
      exact fun h => hc' (cur_within hc (Or.inl h)))
    have moved : KeepsUnstored m a u1 { st0 m a with pos := pos m a + (nd m a).sszSize } :=
      kept1.stores_eq rfl
    unfold leafSt
    have copied := moved.snoc (v := u2) (base := (slotRef m a).p)
      (bytes := Ssz.Layout.bytesAt m (pos m a) (nd m a).sszSize)
      (fun hw => by rw [Ssz.Layout.bytesAt_size]; exact (leaf_vr he hw hpl hz hk9 hk7).1)
      (fun p h => oth p (fun hw j hj => h hw j (by rwa [Ssz.Layout.bytesAt_size])))
    exact copied.mem_eq j3.mem

/-- From 5424 with every check of the leaf passed: `Done` by `J288`. -/
theorem leaf_ok (hB : ∀ m a, 2 ^ 70 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a)
    {u : State} {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 160)
    (pc : u.pc = e.base + BitVec.ofNat 64 5424)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a))
    (x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize))
    (cur : CurAt m a u (st0 m a))
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (leafSt m a))) : Done e m a stB := by
  obtain ⟨v, L, core', len, pc', cur', _⟩ :=
    leaf_ready hB he A core hl pc hpl hz hk9 hk7 hfit x22 x10 x11 x12 cur
  exact j288 v L _ core' len pc' hst cur'

end

end Ssz.ARM64.ssz_decode_value
