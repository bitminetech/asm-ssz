import SszProofs.RISCV64.ssz_decode_value.PathE6

/-! Group E, stores: one 8-byte store of the walk in write mode (`wordStore`, the size store
of label 288 for any word), and `WRITE_PARTREF` as two of them (`prStore`: the walk's one
16-byte store `partRefWrite`). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C : Call}

/-- `Cur` depends on the stores only through their last bytes. -/
theorem Cur.congr {st st' : DState} {mem : Memory} (cu : Cur C st mem) (hp : st'.pos = st.pos)
    (hn : st'.next = st.next) (hl : ∀ x, lastStore st'.writes x = lastStore st.writes x) : Cur C st' mem :=
  ⟨by rw [hp]; exact cu.pos, by rw [hn]; exact cu.next,
    fun hw x b h => cu.holds hw x b (by rw [← hl]; exact h), fun hw x hx => by rw [hl]; exact cu.fit hw x hx,
    fun hw p hs hc hn => cu.keep hw p hs hc (by rw [← hl]; exact hn)⟩

/-- In measure mode a store keeps `Cur`. -/
theorem Cur.measure {st : DState} {mem : Memory} (cu : Cur C st mem) (hw : writes C.m C.a = false)
    (w : Nat × ByteArray) : Cur C (st.store w) mem :=
  ⟨cu.pos, cu.next, fun h => absurd h (by rw [hw]; decide), fun h => absurd h (by rw [hw]; decide), fun h => absurd h (by rw [hw]; decide)⟩

theorem lastStore_pr (ws : List (Nat × ByteArray)) (r o n x : Nat) :
    lastStore ((ws ++ [(r, u64Bytes o)]) ++ [(r + 8, u64Bytes n)]) x = lastStore (ws ++ [(r, partRefBytes o n)]) x := by
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_append,
    Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeStores.lastStore_single, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size]
  unfold partRefBytes
  rw [Ssz.Proofs.Reference.DecodeStores.ba_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
  by_cases h1 : r ≤ x ∧ x < r + 8
  · rw [if_neg (show ¬(r + 8 ≤ x ∧ x < r + 8 + 8) by omega), if_pos h1, if_pos (show r ≤ x ∧ x < r + 16 by omega),
      if_pos (show x - r < 8 by omega)]; rfl
  · by_cases h2 : r + 8 ≤ x ∧ x < r + 8 + 8
    · rw [if_pos h2, if_pos (show r ≤ x ∧ x < r + 16 by omega), if_neg (show ¬x - r < 8 by omega),
        show x - r - 8 = x - (r + 8) by omega]; rfl
    · rw [if_neg h2, if_neg h1, if_neg (show ¬(r ≤ x ∧ x < r + 16) by omega)]; rfl

end

section
variable {C : Call} (g : Good C)
include g

/-- One 8-byte store of the walk, in write mode: `v` at `q`. -/
theorem wordStore {st : DState} {mem : Memory} (F : Frm C mem) (cu : Cur C st mem) (hw : writes C.m C.a = true)
    {q v : Nat} (hq : q + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hreg : ∀ k < 8, VR C (ofN (q + k))) :
    Frm C (mem.write64 (ofN q) (ofN v)) ∧ Cur C (st.store (q, u64Bytes v)) (mem.write64 (ofN q) (ofN v)) := by
  have hX : ∀ i < 8, writable C.m C.a (ofN q + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]; exact wOf (C := C) (q := ofN (q + i)) hw (hreg i hi)
  have hC : ∀ i < 8, ¬Within C.a.cursor 16 (ofN q + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]
    have := Good.regionCursor (p := ofN (q + i)) g hw
    exact this (hreg i hi)
  have curKeep : ∀ {k : Nat}, k + 8 ≤ 16 → (mem.write64 (ofN q) (ofN v)).read64 (cur C + ofN k) =
      mem.read64 (cur C + ofN k) := fun hk =>
    read64_away (X := fun q => ¬Within C.a.cursor 16 q) mem hC fun i hi hn' => hn' (g.curByte hk hi)
  refine ⟨F.wStore g hX _, ?_, ?_, fun _ => ?_, fun _ x hx => ?_, ?_⟩
  · have := curKeep (k := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; exact cu.pos
  · rw [curKeep (by decide)]; exact cu.next
  · intro x b h
    simp only [DState.store] at h
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at h
    by_cases hin : q ≤ x ∧ x < q + 8
    · rw [if_pos hin] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      apply UInt8.toBitVec_inj.mp
      show (mem.write64 (ofN q) (ofN v)).read8 (ofN x) = _
      have ex : ofN x = ofN q + ofN (x - q) := by rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
      rw [ex, Ssz.RISCV64.Bytes.read8_write64, sub_add_cancel', toNat_ofN_small (by omega), if_pos (by omega),
        extract_ofN _ _ hv, u64Bytes_get _ _ (by omega)]
    · rw [if_neg hin] at h
      simp only [Option.none_or] at h
      have hx64 : x < 2 ^ 64 := by
        by_contra hc
        rw [cu.fit hw x (by omega)] at h; exact absurd h (by simp)
      have old := cu.holds hw x b h
      rw [← old]
      have e : (mem.write64 (ofN q) (ofN v)).read8 (ofN x) = mem.read8 (ofN x) := by
        apply Ssz.RISCV64.Bytes.read8_write64_outside
        rw [BitVec.toNat_sub, toNat_ofN_small hx64, toNat_ofN_small (by omega)]
        omega
      simp only [byteAt, addr]
      rw [e]
  · simp only [DState.store]
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, if_neg (by omega), cu.fit hw x hx]
    rfl
  · intro hwrite b hstack hcursor hlast
    simp only [DState.store] at hlast
    rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
      Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at hlast
    have hout : ¬(q ≤ b.toNat ∧ b.toNat < q + 8) := by
      intro h
      simp [h] at hlast
    simp only [ite_eq_right hout, Option.none_or] at hlast
    rw [Ssz.RISCV64.Bytes.read8_write64_outside]
    · exact cu.keep hwrite b hstack hcursor hlast
    · rw [BitVec.toNat_sub, toNat_ofN_small (by omega : q < 2 ^ 64)]
      have := b.isLt
      omega

/-- `WRITE_PARTREF` in write mode: the two words at `r` and `r + 8` are the walk's
`partRefWrite r c b n`. -/
theorem prStore {st : DState} {mem : Memory} (F : Frm C mem) (cu : Cur C st mem) (hw : writes C.m C.a = true)
    {r c b n : Nat} (hr : r + 16 ≤ 2 ^ 64) (hreg : ∀ k < 16, VR C (ofN (r + k))) (hbc : b ≤ c) (hc : c < 2 ^ 64)
    (hn : n < 2 ^ 64) :
    Frm C ((mem.write64 (ofN r + 0x0) (ofN c - ofN b)).write64 (ofN r + 0x8) (ofN n)) ∧
      Cur C (st.store (partRefWrite r c b n)) ((mem.write64 (ofN r + 0x0) (ofN c - ofN b)).write64 (ofN r + 0x8) (ofN n)) := by
  rw [MerkleRec.addZ, sub_ofN hbc hc, show ofN r + 0x8 = ofN (r + 8) from (BitVec.ofNat_add _ _).symm]
  obtain ⟨F1, c1⟩ := wordStore g F cu hw (q := r) (v := c - b) (by omega) (by omega) fun k hk => hreg k (by omega)
  obtain ⟨F2, c2⟩ := wordStore g F1 c1 hw (q := r + 8) (v := n) (by omega) hn fun k hk => by
    rw [Nat.add_assoc]; exact hreg (8 + k) (by omega)
  refine ⟨F2, Cur.congr c2 rfl rfl fun x => ?_⟩
  simp only [DState.store, partRefWrite]
  exact (lastStore_pr st.writes r (c - b) n x).symm

end

end Ssz.RISCV64.ssz_decode_value.PathE
