import SszProofs.ARM64.ssz_encode_value.Cur
import SszProofs.Reference.MerkleBase

/-!
`done_copy`: a call whose walk is `k` bytes of the value at `x` (`bytesAt m x k`) and
whose body ends in `COPY_OUT` of those bytes to `cursor.out` reaches `Done` at
label 90.

Also the output lemmas used by every path: `holdsU64_of` (the cursor) and the read
of a value byte at a later state (`val8`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 HoldsBytes byteAt bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The cursor holds `v` when its load is `v`. -/
theorem holdsU64_of {u : State} {v : Nat} (hv : v < 2 ^ 64)
    (h : u.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 v) : HoldsU64 (fun p => u.mem.read8 p) a.cursor v := by
  refine ⟨hv, ?_⟩
  rw [k0] at h
  rw [u64At_read64 _ u.mem (fun _ => rfl), h, toNat_ofNat_lt hv]

/-- A byte of `RdV` at a later state of the call keeps its entry value. -/
theorem val8 (he : entry m a) (A : Adm e m a) {t : State} (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) t)
    {p : Address} (h : RdV m a p) : t.mem.read8 p = m p := by
  rw [c.same p (rdv_not_w he A h), read8_T0' he A (rdv_not_stack A h)]

theorem done_copy (he : EntryK m a) (A : Adm e m a) {t u : State} {evs evs' : List Event} {x k : Nat}
    (h : At e m a t evs) (sg : Seg e.base e.sha (ret e) t u evs') (cu : Ctx e.base e.sha (T0 e) F18 (WS e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 5808) (g : GoodE e m a evs')
    (hlen : (evs ++ evs').length + 16 ≤ stepBound m a)
    (post : CopyPost t u (Kc a) (Oc m a) (wrc m a) (BitVec.ofNat 64 x) (BitVec.ofNat 64 k))
    (hw : wb m a = bytesAt m x k) (hx : x + k ≤ 2 ^ 64) (hr : ∀ q, Ssz.Layout.Within x k q → RdV m a q) :
    Done e m a u (evs ++ evs') := by
  have hk : encodedLength m a = k := by rw [len_eq he, hw, Ssz.Layout.bytesAt_size]
  have ho := out_fits he.entry
  obtain ⟨p1, p2, _⟩ := post
  refine ⟨h.seg.trans sg, cu, pc, h.good.append g, ?_, ?_, hlen⟩
  · rw [hw, Ssz.Layout.bytesAt_size]
    apply holdsU64_of (by omega)
    rw [p1, ofNat_add]
  · intro hwr
    rw [hw]
    intro i
    have hi : i.val < k := Nat.lt_of_lt_of_le i.isLt (by rw [Ssz.Layout.bytesAt_size])
    show _ = (bytesAt m x k)[i.val]'i.isLt
    rw [Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]
    unfold byteAt
    congr 1
    show u.mem.read8 (BitVec.ofNat 64 (out m a + i.val)) = m (BitVec.ofNat 64 (x + i.val))
    have hk64 : k < 2 ^ 64 + 1 := by omega
    rw [← ofNat_add, p2 ((wr_ne he.entry).mpr hwr) i.val (by rw [toNat_ofNat_lt (by omega)]; exact hi), ofNat_add]
    exact val8 he.entry A h.ctx (hr _ (by unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))

theorem cur_w (he : entry m a) : ∀ p, Within (Kc a + 0#64) 8 p → writable m a p := fun p hp => by
  have hf := cur_fits he
  rw [k0, within_nat_iff (by omega)] at hp; exact cur_writable hp

theorem ctxw_fp (he : entry m a) : ∀ p, Within (Xc a + 16#64) 8 p → readable m a p ∨ writable m a p := by
  have hf := ctx_fits he
  rw [x16]; exact rd_fp (by omega) ctxw_rdv

/-- The footprint of a copy of `k` `RdV` bytes from `x` to the start of the encoding. -/
theorem copy_fp (he : entry m a) {x k : Nat} (hx : x + k ≤ 2 ^ 64)
    (hr : ∀ q, Ssz.Layout.Within x k q → RdV m a q) (hk : k ≤ encodedLength m a) :
    wrc m a ≠ 0#64 → ∀ j, j < k → (readable m a (BitVec.ofNat 64 x + BitVec.ofNat 64 j) ∨
      writable m a (BitVec.ofNat 64 x + BitVec.ofNat 64 j)) ∧ writable m a (Oc m a + BitVec.ofNat 64 j) := by
  intro hwr j hj
  rw [wr_ne he] at hwr
  have ho := out_fits he
  refine ⟨Or.inl (rdv_readable (hr _ (within_offset_nat hx hj))), Or.inr ⟨hwr, ?_⟩⟩
  have := within_offset_nat (a := out m a) (n := k) (k := j) (by omega) hj
  dsimp only [Oc]; unfold Ssz.Layout.Within at this ⊢; omega

end

end Ssz.ARM64.ssz_encode_value
