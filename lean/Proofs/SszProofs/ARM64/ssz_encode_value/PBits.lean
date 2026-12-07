import SszProofs.ARM64.ssz_encode_value.Part30
import SszProofs.Reference.EncodeComposesBits
import SszProofs.Reference.MerkleWalkBits

/-!
The `BitList` path (280 to label 90): `bits_done` proves `JBits`. The data bytes are
copied, then the delimiter bit is set at bit position `count`: a new byte 1 when
`count % 8 = 0`, else bit `count % 8` of the last byte (`markDelimiter`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes TypeNode kindContainer kindByteList kindBitList formPlace
  partOffset partCount)
open Ssz.Reference (nodeRec markDelimiter)
open Ssz.Proofs.Reference.CallSite.EncodeChild (InSpan PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem shl1 (k : Nat) (hk : k < 8) : (1 : UInt8) <<< UInt8.ofNat k = ⟨1#8 <<< k⟩ := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem md_size (o : ByteArray) (cnt : Nat) :
    (markDelimiter o cnt).size = if cnt % 8 = 0 then o.size + 1 else o.size := by
  unfold markDelimiter
  split
  · simp [ByteArray.size_push]
  · rw [Ssz.Proofs.Reference.EncodeComposes.set!_size]

theorem bytesAt_get! (m : Bytes) (x n j : Nat) (hj : j < n) : (bytesAt m x n)[j]! = byteAt m (x + j) := by
  rw [getElem!_pos _ j (by rw [Ssz.Layout.bytesAt_size]; exact hj)]
  exact Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem m x n j _

theorem holds_push {M : Bytes} {x : Nat} (o : ByteArray) (v : UInt8)
    (h : ∀ i (hi : i < o.size), byteAt M (x + i) = o[i]) (hv : byteAt M (x + o.size) = v) :
    HoldsBytes M x (o.push v) := by
  intro i
  show byteAt M (x + i.val) = (o.push v)[i.val]'i.isLt
  rw [Ssz.Proofs.Reference.EncodeComposes.push_getElem]
  split
  · rename_i hi; exact h i.val hi
  · rename_i hi
    have : i.val = o.size := by
      have := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (ByteArray.size_push ..)); omega
    rw [this]; exact hv

theorem holds_set {M : Bytes} {x : Nat} (o : ByteArray) (k : Nat) (v : UInt8)
    (h : ∀ i (hi : i < o.size), i ≠ k → byteAt M (x + i) = o[i]) (hv : k < o.size → byteAt M (x + k) = v) :
    HoldsBytes M x (o.set! k v) := by
  intro i
  have hi : i.val < o.size :=
    Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (Ssz.Proofs.Reference.EncodeComposes.set!_size o k v))
  show byteAt M (x + i.val) = (o.set! k v)[i.val]'i.isLt
  rw [Ssz.Proofs.Reference.EncodeComposes.set!_get]
  split
  · rename_i hk; rw [← hk]; exact hv (hk ▸ hi)
  · rename_i hk; exact h i.val hi (fun h' => hk h'.symm)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem bit_fit (he : EntryK m a) {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b)
    (hk : (nd m a).kind = kindBitList) : partCount m r + 7 < 2 ^ 64 := by
  have hn := node_some he.entry
  have hle := Ssz.Proofs.Reference.MerkleWalkBounds.bitList_level_le (D m a) (allValid he.entry) m _ _ (slotValid he.entry) _ hn hk
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.part_level hn hrb,
    Ssz.Proofs.Reference.MerkleWalkBounds.partLevel_bitList_length _ _ _ _ _ _ hn hk] at hle
  exact (Ssz.Proofs.Reference.MerkleWalkBounds.bits_nowrap _
    (Ssz.Proofs.Reference.MerkleWalkBounds.bitLengthFits_of_valid m a.desc he.1.1.1) _ _ hn (Or.inr hk) _ hle).1

theorem wb_bits {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (hk : (nd m a).kind = kindBitList) :
    wb m a = markDelimiter (bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) (partCount m r) := by
  rw [wb_part hrb]
  unfold Ssz.Reference.encPart
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk,
    Ssz.Proofs.Reference.EncodeComposes.empty_append]

theorem not_k (he : EntryK m a) {p : Address} (hp : ¬Ssz.Layout.Within a.cursor 16 p) :
    ¬Within (Kc a + 0#64) 8 p := fun hin => by
  have hf := cur_fits he.entry
  rw [k0, within_nat_iff (by omega)] at hin; exact hp (by unfold Ssz.Layout.Within at hin ⊢; omega)

theorem out_pos (he : EntryK m a) {j : Nat} (hj : j < encodedLength m a) :
    Ssz.Layout.Within (out m a) (encodedLength m a) (Oc m a + BitVec.ofNat 64 j) := by
  have ho := out_fits he.entry
  have := within_offset_nat (a := out m a) (n := encodedLength m a) (k := j) (by omega) hj
  exact this

/-- The events of 332 to 396. -/
theorem bitsTr_ok {S K X A wr r : BitVec 64} {B : Nat} (hl : (e.state.sp - S).toNat ≤ B)
    (hK : ∀ p, Within (K + 0#64) 8 p → writable m a p) (hX : ∀ p, Within (X + 16#64) 8 p → readable m a p ∨ writable m a p)
    (h0 : wr ≠ 0#64 → r = 0#64 → writable m a (A + 0#64))
    (h1 : wr ≠ 0#64 → r ≠ 0#64 → writable m a (A + mone)) :
    ∀ ev ∈ bitsTr e.base S K X A wr r, OwnOk e (readable m a) (writable m a) B ev := by
  intro ev hev
  unfold bitsTr at hev
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with (rfl | rfl | rfl | rfl) | hev
  · exact ok_rd hl hX
  · exact ok_rd hl fun p h => Or.inr (hK p h)
  · exact ok_pev hl
  · exact ok_pev hl
  split at hev
  · rename_i hr
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with (rfl | rfl | rfl) | hev
    · exact ok_pev hl
    · exact ok_wr hl hK
    · exact ok_pev hl
    split at hev
    · simp at hev
    · rename_i hw
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact ok_pev hl
      · exact ok_bev hl fun i hi => ⟨fun _ => by
          rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0 hw hr,
          fun c => absurd c (by decide)⟩
      · exact ok_pev hl
  · rename_i hr
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | hev
    · exact ok_pev hl
    split at hev
    · simp at hev
    · rename_i hw
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      have hA : ∀ i, i < 1 → writable m a (A + mone + BitVec.ofNat 64 i) := fun i hi => by
        rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1 hw hr
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok_bev hl fun i hi => ⟨fun c => absurd c (by decide), fun _ => Or.inr (hA i hi)⟩
      · exact ok_pev hl
      · exact ok_pev hl
      · exact ok_pev hl
      · exact ok_bev hl fun i hi => ⟨fun _ => hA i hi, fun c => absurd c (by decide)⟩
      · exact ok_pev hl

theorem bitsTr_length (base S K X A wr r : BitVec 64) : (bitsTr base S K X A wr r).length ≤ 14 := by
  unfold bitsTr; split <;> split <;> simp

theorem bits_done (he : EntryK m a) (A : Adm e m a) : JBits e m a := by
  intro r b u evs h pc x26 x27 hrb hk hm hlen
  have fit := bit_fit he hrb hk
  obtain ⟨sf, sr⟩ := span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.part_bitList (allValid he.entry) (slotValid he.entry)
    hrb hk)
  have hw := wb_bits hrb hk
  generalize hc : partCount m r = cnt at fit sf sr hw x26
  generalize hs : b + partOffset m r = src at sf sr hw x27
  generalize hn : (cnt + 7) / 8 = nb at sf sr hw
  have hsz : (wb m a).size = if cnt % 8 = 0 then nb + 1 else nb := by rw [hw, md_size, Ssz.Layout.bytesAt_size]
  have hL : encodedLength m a = (wb m a).size := len_eq he
  have ho := out_fits he.entry
  have c64 : cnt < 2 ^ 64 := by omega
  have nbv : (BitVec.ofNat 64 cnt + 7#64) >>> 3 = BitVec.ofNat 64 nb := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_ofNat_lt c64, Nat.shiftRight_eq_div_pow]
    show (cnt + 7) % 2 ^ 64 / 2 ^ 3 = (BitVec.ofNat 64 nb).toNat
    rw [Nat.mod_eq_of_lt fit, toNat_ofNat_lt (by omega)]; omega
  have rv : BitVec.ofNat 64 cnt &&& 7#64 = BitVec.ofNat 64 (cnt % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat_ofNat_lt c64]
    show cnt &&& (2 ^ 3 - 1) = (BitVec.ofNat 64 (cnt % 8)).toNat
    rw [toNat_ofNat_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have nbT : (BitVec.ofNat 64 nb).toNat = nb := toNat_ofNat_lt (by omega)
  have r8 : BitVec.ofNat 64 (cnt % 8) = 0#64 ↔ cnt % 8 = 0 := by
    constructor
    · intro h0; have := congrArg BitVec.toNat h0; rwa [toNat_ofNat_lt (by omega)] at this
    · intro h0; rw [h0]
  have pos : ∀ j, j < (wb m a).size → Ssz.Layout.Within (out m a) (encodedLength m a) (Oc m a + BitVec.ofNat 64 j) :=
    fun j hj => out_pos he (by omega)
  have nbLe : nb ≤ encodedLength m a := by rw [hL, hsz]; split <;> omega
  have so := srcOk he.entry A (x := src) (k := nb) sf sr nbLe
  have m0 : u.mem.read64 (Kc a + 0#64) = Oc m a := by rw [hm]; exact out_M1 he.entry A
  have a0 : Oc m a + BitVec.ofNat 64 nb + 0#64 = Oc m a + BitVec.ofNat 64 nb := BitVec.add_zero _
  have am : ∀ j, j + 1 = nb → Oc m a + BitVec.ofNat 64 nb + mone = Oc m a + BitVec.ofNat 64 j := fun j hj => by
    subst hj; rw [mone_last]
  have last_pos : cnt % 8 ≠ 0 → nb - 1 + 1 = nb := fun h8 => by omega
  obtain ⟨u1, s1, c1, pc1, k1, b1, d0o, d1o, o1, _⟩ := bitlist_out (ret := ret e) (O := Oc m a) (wr := wrc m a)
    h.ctx pc rfl rfl rfl rfl rfl rfl rfl h.x21 h.x19 (curS he.entry A) (wr_T0 he.entry A) m0
    (by rw [x26, toNat_ofNat_lt c64]; exact fit)
    (by rw [x27, x26, nbv, nbT]; exact so)
    (by
      rw [x26, nbv, rv, a0]; intro hwr h0
      have hwr' := (wr_ne he.entry).mp hwr
      have h8 := r8.mp h0
      obtain ⟨w1, w2, _, w4, _⟩ := out_bytes he.entry A hwr' (pos nb (by rw [hsz, if_pos h8]; omega))
      exact ⟨w4, Or.inl w1, not_k he w2⟩)
    (by
      rw [x26, nbv, rv]; intro hwr h0
      have hwr' := (wr_ne he.entry).mp hwr
      have h8 : cnt % 8 ≠ 0 := fun h' => h0 (r8.mpr h')
      rw [am (nb - 1) (by omega)]
      obtain ⟨w1, w2, _, w4, w5⟩ := out_bytes he.entry A hwr' (pos (nb - 1) (by rw [hsz, if_neg h8]; omega))
      exact ⟨w5, w4, Or.inl w1, not_k he w2⟩)
  simp only [x26, x27, nbv, rv, nbT] at s1 k1 b1 d0o d1o o1
  have l := low0' he A
  have g1 : GoodE e m a ([pev e.base 3920 (T0 e).sp, pev e.base 3924 (T0 e).sp, pev e.base 3928 (T0 e).sp] ++
      copyTr e.base 3932 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 src) (Oc m a) nb (wrc m a) ++
      bitsTr e.base (T0 e).sp (Kc a) (Xc a) (Oc m a + BitVec.ofNat 64 nb) (wrc m a) (BitVec.ofNat 64 (cnt % 8))) := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
    rcases hev with rfl | rfl | rfl | hev | hev
    · exact ok_pev l
    · exact ok_pev l
    · exact ok_pev l
    · exact copyTr_ok l (cur_w he.entry) (ctxw_fp he.entry) (copy_fp he.entry sf sr nbLe) ev hev
    · refine bitsTr_ok l (cur_w he.entry) (ctxw_fp he.entry) (fun hwr h0 => ?_) (fun hwr h0 => ?_) ev hev
      · have h8 := r8.mp h0
        rw [a0]; exact Or.inr ⟨(wr_ne he.entry).mp hwr, pos nb (by rw [hsz, if_pos h8]; omega)⟩
      · have h8 : cnt % 8 ≠ 0 := fun h' => h0 (r8.mpr h')
        rw [am (nb - 1) (by omega)]
        exact Or.inr ⟨(wr_ne he.entry).mp hwr, pos (nb - 1) (by rw [hsz, if_neg h8]; omega)⟩
  refine ⟨u1, _, ⟨h.seg.trans s1, c1, pc1, h.good.append g1, ?_, ?_, ?_⟩⟩
  · apply holdsU64_of (by rw [← hL]; omega)
    rw [k1, hsz]
    by_cases h8 : cnt % 8 = 0
    · rw [if_pos (r8.mpr h8), if_pos h8, ofNat_add, ofNat_add, Nat.add_assoc]
    · rw [if_neg (fun h' => h8 (r8.mp h')), if_neg h8, ofNat_add]
  · intro hwr
    have hwr' : wrc m a ≠ 0#64 := (wr_ne he.entry).mpr hwr
    have bval : ∀ j, j < nb → byteAt (fun p => u.mem.read8 p) (src + j) = byteAt m (src + j) := fun j hj => by
      unfold byteAt; congr 1
      exact val8 he.entry A h.ctx (sr _ (by have := within_offset_nat sf hj; rwa [ofNat_add] at this))
    have bdat : ∀ i, i < nb → (cnt % 8 ≠ 0 → i + 1 ≠ nb) →
        byteAt (fun p => u1.mem.read8 p) (out m a + i) = byteAt m (src + i) := by
      intro i hi hl
      rw [← bval i hi]
      unfold byteAt; congr 1
      have := b1 hwr' i hi (fun h0 => hl (fun h' => h0 (r8.mpr h')))
      simp only [Oc, ofNat_add] at this
      exact this
    rw [hw]
    by_cases h8 : cnt % 8 = 0
    · unfold markDelimiter; rw [if_pos h8]
      apply holds_push
      · intro i hi
        have hi' : i < nb := by rw [Ssz.Layout.bytesAt_size] at hi; exact hi
        rw [Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]
        exact bdat i hi' (fun h => absurd h8 h)
      · rw [Ssz.Layout.bytesAt_size]
        unfold byteAt
        have := d0o hwr' (r8.mpr h8)
        rw [a0] at this
        simp only [Oc, ofNat_add] at this
        show (⟨u1.mem.read8 (BitVec.ofNat 64 (out m a + nb))⟩ : UInt8) = 1
        rw [this]; rfl
    · unfold markDelimiter; rw [if_neg h8]
      apply holds_set
      · intro i hi hne
        have hi' : i < nb := by rw [Ssz.Layout.bytesAt_size] at hi; exact hi
        have hne' : i ≠ nb - 1 := by rw [Ssz.Layout.bytesAt_size] at hne; exact hne
        rw [Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]
        exact bdat i hi' (fun _ h' => hne' (by omega))
      · intro hk
        rw [Ssz.Layout.bytesAt_size] at hk ⊢
        rw [bytesAt_get! m src nb _ hk, shl1 _ (Nat.mod_lt _ (by decide)), ← bval _ hk]
        have := d1o hwr' (fun h0 => h8 (r8.mp h0)) (nb - 1) (by omega)
        rw [toNat_ofNat_lt (by omega)] at this
        simp only [Oc, ofNat_add] at this
        show (⟨u1.mem.read8 (BitVec.ofNat 64 (out m a + (nb - 1)))⟩ : UInt8) =
          ⟨u.mem.read8 (BitVec.ofNat 64 (src + (nb - 1)))⟩ ||| ⟨1#8 <<< (cnt % 8)⟩
        rw [this]; rfl
  · have h2 := steps_ge he.entry
    have h3 := copyTr_length e.base 3932 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 src) (Oc m a) nb (wrc m a)
    have h4 := bitsTr_length e.base (T0 e).sp (Kc a) (Xc a) (Oc m a + BitVec.ofNat 64 nb) (wrc m a)
      (BitVec.ofNat 64 (cnt % 8))
    have h4' := bitsTr_length e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx)
      (Oc m a + BitVec.ofNat 64 nb) (wrc m a) (BitVec.ofNat 64 (cnt % 8))
    have h3' := copyTr_length e.base 3932 (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx)
      (BitVec.ofNat 64 src) (Oc m a) nb (wrc m a)
    have h5 : nb ≤ encodedLength m a := nbLe
    simp only [List.length_append, List.length_cons, List.length_nil] at h3 h4 h3' h4' ⊢
    split at h3 <;> split at h3' <;> omega

end

end Ssz.ARM64.ssz_encode_value
