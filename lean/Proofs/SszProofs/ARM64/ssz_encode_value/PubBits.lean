import SszProofs.ARM64.ssz_encode_value.PubPart
import SszProofs.ARM64.ssz_encode_value.PBits
import SszProofs.ARM64.ssz_encode_value.PElems

/-!
The `BitList` path from 280 with exact events (`bits_x`): the copy of the bit bytes and
the delimiter (280 to 396, label 90). The events depend on the bit count, the source
address, `cursor.out` and `ctx.write` only.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindBitList partOffset partCount)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of the `BitList` path from 280. -/
def bitsPTr (base sp : BitVec 64) (a : Args) (src cnt O wr : BitVec 64) : List Event :=
  [pev base 3920 sp, pev base 3924 sp, pev base 3928 sp] ++
    copyTr base 3932 sp (Kc a) (Xc a) src O ((cnt + 7#64) >>> 3).toNat wr ++
    bitsTr base sp (Kc a) (Xc a) (O + (cnt + 7#64) >>> 3) wr (cnt &&& 7#64)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem bits_x (he : EntryK m a) (A : Adm e m a) {r b : Nat} {u : State} {evs : List Event} (h : AtW e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 3920)
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r))
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r))
    (hrb : PartAt (slotRef m a) (nd m a) r b) (hk : (nd m a).kind = kindBitList) (hm : u.mem = M1 e m a) :
    ∃ u', DoneW e m a u' (evs ++ bitsPTr e.base (T0 e).sp a (BitVec.ofNat 64 (b + partOffset m r))
      (BitVec.ofNat 64 (partCount m r)) (Oc m a) (wrc m a)) := by
  have fit := bit_fit he hrb hk
  obtain ⟨sf, sr⟩ := span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.part_bitList (allValid he.entry) (slotValid he.entry)
    hrb hk)
  have hw := wb_bits hrb hk
  generalize hc : partCount m r = cnt at fit sf sr hw x26 ⊢
  generalize hs : b + partOffset m r = src at sf sr hw x27 ⊢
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
  obtain ⟨u1, s1, c1, pc1, _⟩ := bitlist_out (ret := ret e) (O := Oc m a) (wr := wrc m a)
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
  rw [x26, x27] at s1
  exact ⟨u1, h.seg.trans s1, c1, pc1⟩

end

end Ssz.ARM64.ssz_encode_value
