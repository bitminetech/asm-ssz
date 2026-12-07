import SszProofs.RISCV64.ssz_decode_value.SelfCall

/-! Memory lemmas of the paths with child calls (groups C and D):
- `Cur.congr`: `Cur` depends on the stores only through `lastStore`;
- `Good.slotStore`: a store to the child slot words `[sp1, sp1 + 32)` keeps `Frm` and `Cur`
  (the walk's stores lie in writable bytes, so off the stack);
- `Good.store8`: an 8-byte store of the walk to writable bytes apart from the cursor keeps
  `Frm` and gives `Cur` of the state with the store;
- `split16`, `Good.partStore`: the 16-byte `PartRef` store as two 8-byte stores. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem Cur.congr {C : Call} {st st2 : DState} {mem : Memory} (cu : Cur C st mem) (hp : st2.pos = st.pos)
    (hn : st2.next = st.next) (hl : ∀ x, lastStore st2.writes x = lastStore st.writes x) : Cur C st2 mem :=
  ⟨by rw [hp]; exact cu.pos, by rw [hn]; exact cu.next,
    fun hw p x h => cu.holds hw p x (by rw [← hl]; exact h), fun hw x hx => by rw [hl]; exact cu.fit hw x hx,
    fun hw p hs hc hn => cu.keep hw p hs hc (by rw [← hl]; exact hn)⟩

/-- The stores of a walk state lie in writable bytes (write mode). -/
def StoresW (C : Call) (st : DState) : Prop :=
  writes C.m C.a = true → ∀ x, lastStore st.writes x ≠ none → writable C.m C.a (addr x)

theorem split16 (ws : List (Nat × ByteArray)) (p : Nat) (A B : ByteArray) (hA : A.size = 8) (hB : B.size = 8)
    (x : Nat) : lastStore ((ws ++ [(p, A)]) ++ [(p + 8, B)]) x = lastStore (ws ++ [(p, A ++ B)]) x := by
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_append,
    Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeStores.lastStore_single, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    ByteArray.size_append, hA, hB]
  by_cases h1 : p ≤ x ∧ x < p + 8
  · rw [if_neg (show ¬(p + 8 ≤ x ∧ x < p + 8 + 8) by omega), if_pos h1, if_pos (show p ≤ x ∧ x < p + (8 + 8) by omega),
      Ssz.Proofs.Reference.DecodeStores.ba_append, hA, if_pos (show x - p < 8 by omega)]
    rfl
  · by_cases h2 : p + 8 ≤ x ∧ x < p + 8 + 8
    · rw [if_pos h2, if_pos (show p ≤ x ∧ x < p + (8 + 8) by omega), Ssz.Proofs.Reference.DecodeStores.ba_append, hA,
        if_neg (show ¬(x - p < 8) by omega), show x - p - 8 = x - (p + 8) by omega]
      rfl
    · rw [if_neg h2, if_neg h1, if_neg (show ¬(p ≤ x ∧ x < p + (8 + 8)) by omega)]
      rfl

/-- The bytes of the child slot words: stack bytes below `sp1 + 32`. -/
def SlotX (C : Call) (p : Addr) : Prop := Machine.stack C.B C.e p ∧ p.toNat < (sp1 C).toNat + 32

section
variable {C : Call} (g : Good C)
include g

theorem Good.topNat {k i : Nat} (hk : k < 11) (hi : i < 8) :
    (FrameMacros.slot (sp0 C) k + ofN i).toNat = (sp0 C).toNat - (96 - 8 * k) + i := by
  have h2 := g.spBig
  unfold FrameMacros.slot
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A store to a child slot word keeps `Frm` and `Cur`. -/
theorem Good.slotStore {mem : Memory} {st : DState} {k : Nat} (hk : k + 8 ≤ 32) (v : Addr) (F : Frm C mem)
    (cu : Cur C st mem) (sw : StoresW C st) :
    Frm C (mem.write64 (sp1 C + ofN k) v) ∧ Cur C st (mem.write64 (sp1 C + ofN k) v) := by
  have h1 := g.sp1_toNat; have h2 := g.spBig
  have hX : ∀ i < 8, SlotX C (sp1 C + ofN k + ofN i) :=
    fun i hi => ⟨g.slotStack (by omega) hi, by
      show (sp1 C + ofN k + ofN i).toNat < _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_small _ (by omega)]; omega⟩
  have k64 : ∀ j, 32 ≤ j → j + 8 ≤ 192 →
      (mem.write64 (sp1 C + ofN k) v).read64 (sp1 C + ofN j) = mem.read64 (sp1 C + ofN j) := fun j hj hj2 =>
    read64_away (X := SlotX C) mem hX fun i hi hx => by
      have := hx.2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_small _ (by omega)] at this; omega
  have cur64 : ∀ j, j + 8 ≤ 16 → (mem.write64 (sp1 C + ofN k) v).read64 (cur C + ofN j) = mem.read64 (cur C + ofN j) :=
    fun j hj => read64_away (X := SlotX C) mem hX fun i hi hx => g.curNS hj i hi hx.1
  refine ⟨⟨fun p hp => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun hw p x h => ?_, cu.fit, ?_⟩
  · by_cases hx : Machine.stack C.B C.e p ∧ p.toNat < (sp1 C).toNat + 32
    · exact Or.inl hx.1
    · rw [read8_away (X := SlotX C) mem hX hx] at hp; exact F.chg p hp
  · rw [read64_away (X := SlotX C) mem hX fun i hi hx => by have := hx.2; rw [g.topNat hj hi] at this; omega]
    exact F.saved j hj
  · rw [k64 32 (by decide) (by decide)]; exact F.pos0
  · rw [k64 40 (by decide) (by decide)]; exact F.next0
  · rw [k64 48 (by decide) (by decide)]; exact F.p0
  · rw [k64 56 (by decide) (by decide)]; exact F.form0
  · have := cur64 0 (by decide); rw [BitVec.add_zero] at this; rw [this]; exact cu.pos
  · rw [cur64 8 (by decide)]; exact cu.next
  · have old := cu.holds hw p x h
    rw [← old]
    have hn : ¬SlotX C (addr p) :=
      fun hx => g.notW_stack hx.1 (sw hw p (by rw [h]; simp))
    simp only [byteAt]
    rw [read8_away (X := SlotX C) mem hX hn]

  · intro hw p hs hc hn
    rw [read8_away (X := SlotX C) mem hX (fun h => hs h.1)]
    exact cu.keep hw p hs hc hn

/-- An 8-byte store of the walk at `q` (writable, apart from the cursor, below 2^64). -/
theorem Good.store8 {mem : Memory} {st : DState} {q v : Nat} (hw : writes C.m C.a = true)
    (hq : q + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hX : ∀ i < 8, writable C.m C.a (ofN q + ofN i))
    (hC : ∀ i < 8, ¬Within C.a.cursor 16 (ofN q + ofN i)) (F : Frm C mem) (cu : Cur C st mem) :
    Frm C (mem.write64 (ofN q) (ofN v)) ∧ Cur C (st.store (q, u64Bytes v)) (mem.write64 (ofN q) (ofN v)) := by
  have curKeep : ∀ {k : Nat}, k + 8 ≤ 16 → (mem.write64 (ofN q) (ofN v)).read64 (cur C + ofN k) =
      mem.read64 (cur C + ofN k) := fun hk =>
    read64_away (X := fun r => ¬Within C.a.cursor 16 r) mem hC fun i hi hn' => hn' (g.curByte hk hi)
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

/-- The `PartRef` store: 16 bytes at `p` as two 8-byte stores. -/
theorem Good.partStore {mem : Memory} {st : DState} {p v c : Nat} (hw : writes C.m C.a = true)
    (hq : p + 16 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hc : c < 2 ^ 64) (hX : ∀ i < 16, writable C.m C.a (ofN (p + i)))
    (hC : ∀ i < 16, ¬Within C.a.cursor 16 (ofN (p + i))) (F : Frm C mem) (cu : Cur C st mem) :
    Frm C ((mem.write64 (ofN p) (ofN v)).write64 (ofN p + ofN 8) (ofN c)) ∧
      Cur C (st.store (p, u64Bytes v ++ u64Bytes c)) ((mem.write64 (ofN p) (ofN v)).write64 (ofN p + ofN 8) (ofN c)) := by
  obtain ⟨F1, C1⟩ := g.store8 (q := p) hw (by omega) hv (fun i hi => by rw [← BitVec.ofNat_add]; exact hX i (by omega))
    (fun i hi => by rw [← BitVec.ofNat_add]; exact hC i (by omega)) F cu
  have e8 : ofN p + ofN 8 = ofN (p + 8) := by rw [BitVec.ofNat_add]
  rw [e8]
  obtain ⟨F2, C2⟩ := g.store8 (q := p + 8) hw (by omega) hc
    (fun i hi => by rw [← BitVec.ofNat_add, Nat.add_assoc]; exact hX (8 + i) (by omega))
    (fun i hi => by rw [← BitVec.ofNat_add, Nat.add_assoc]; exact hC (8 + i) (by omega)) F1 C1
  refine ⟨F2, C2.congr rfl rfl fun x => ?_⟩
  simp only [DState.store]
  exact (split16 st.writes p _ _ (Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size _)
    (Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size _) x).symm

end

end Ssz.RISCV64.ssz_decode_value
