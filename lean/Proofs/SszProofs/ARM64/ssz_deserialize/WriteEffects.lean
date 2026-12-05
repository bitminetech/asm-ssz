import SszProofs.ARM64.ssz_deserialize.WriteTop
import SszProofs.ARM64.ssz_deserialize.WriteBytes
import SszProofs.ARM64.ssz_deserialize.WriteResult

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.DecodePadding (resultKeep toNat_addr_lt)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The byte-preserving decoder result over its value region under the bounded stack grant. -/
def DecoderKeep : Prop :=
  ∀ (e : Env) (m : Bytes) (a : DecodeValue.Args), DecodeValue.entry m a →
    Ssz.ARM64.ssz_decode_value.bmachine.admissible e m a →
    ∀ f L, DWalk e.base e.sha 0 e.state f L →
      resultKeep m a (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p)

section
variable {e : Env} {m : Bytes} {a : Args} {u t s f : State} {size : Nat}

theorem outputApart (he : entry m a) {p : Address} (h : Ssz.Layout.Within a.value (valueExtent m a) p) :
    ¬scratchBytes m a.scratch p := by
  have sep := he.2.2.2.2.2.2.1
  unfold Ssz.Layout.Apart at sep
  unfold Ssz.Layout.Within at h
  intro hs
  unfold scratchBytes Ssz.Layout.Within at hs
  omega

private theorem output_of_decoded (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size)
    (written : writtenExtent m a = size) (extent : size ≤ valueExtent m a)
    {stMeasure st : DState}
    (measure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (stMeasure, size))
    (run : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    {mc : Bytes}
    (frame : ∀ p, ¬stack e p → ¬Ssz.Layout.Within (a.scratch + 112) 16 p → mc p = t.mem.read8 p)
    (decoded : ∀ k, k < 2 ^ 64 → a.value ≤ k → k < a.value + size →
      byteAt (fun p => f.mem.read8 p) k = (lastStore st.writes k).getD (byteAt mc k)) :
    (∀ k, (if (rootNode m a.type).sszSize ≠ 0 then a.value else a.value + 8) ≤ k →
      k < a.value + size → byteAt (fun p => f.mem.read8 p) k = (lastStore st.writes k).getD 0) ∧
    ((rootNode m a.type).sszSize = 0 → u64At (fun p => f.mem.read8 p) a.value = u64At m a.value) := by
  have b := bl_facts he
  have outCap := he.2.2.2.2.2.1
  have endFit : a.value + size < 2 ^ 64 := by omega
  have data (k : Nat) (lo : a.value ≤ k) (hi : k < a.value + size) :
      k < 2 ^ 64 ∧ Ssz.Layout.Within a.value (valueExtent m a) (addr k) ∧ ¬stack e (addr k) ∧
      ¬Ssz.Layout.Within (a.scratch + 112) 16 (addr k) := by
    have kFit : k < 2 ^ 64 := by omega
    have inValue : Ssz.Layout.Within a.value (valueExtent m a) (addr k) := by
      unfold Ssz.Layout.Within; rw [toNat_addr_lt kFit]; omega
    have wr : writable m a (addr k) := Or.inl (by
      unfold Ssz.Layout.Within
      rw [written, toNat_addr_lt kFit]
      exact ⟨lo, hi⟩)
    refine ⟨kFit, inValue, notStack A (Or.inr wr), ?_⟩
    intro hp
    apply outputApart he inValue
    have need := big_size he big
    unfold scratchBytes
    unfold Ssz.Layout.Within at hp ⊢
    omega
  constructor
  · intro k lo hi
    have lz : zeroFrom m a ≤ k := by
      by_cases var : (rootNode m a.type).sszSize = 0
      · rw [if_neg (not_not_intro var)] at lo
        unfold zeroFrom
        rwa [if_pos var]
      · unfold zeroFrom
        rw [if_neg var]
        rwa [if_pos var] at lo
    have ll : a.value ≤ zeroFrom m a := by unfold zeroFrom; split <;> omega
    obtain ⟨hkn, hv, hs, hc⟩ := data k (ll.trans lz) hi
    have hzero : byteAt mc k = 0 := by
      show (⟨mc (addr k)⟩ : UInt8) = 0
      rw [frame _ hs hc, z.cleared (addr k)]
      have inside : Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) (addr k) := by
        unfold Ssz.Layout.Within
        rw [toNat_addr_lt hkn]
        omega
      rw [if_pos inside]
      rfl
    rw [decoded k hkn (ll.trans lz) hi, hzero]
  · intro var
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    have min : 8 ≤ size := measuredSize_min he var measure
    obtain ⟨hkn, hv, hs, hc⟩ := data (a.value + i) (by omega) (by omega)
    have lo : a.value ≤ a.value + i := Nat.le_add_right _ _
    have hi' : a.value + i < a.value + size := by omega
    have noStore := topHeaderNoStore he.1 (cnt_lt he) b.2 (by rw [rootNode_rec he]; exact var) run
      (by omega : a.value ≤ a.value + i) (by omega : a.value + i < a.value + 8)
    have post := decoded (a.value + i) hkn lo hi'
    rw [noStore] at post
    have rp := congrArg UInt8.toBitVec post
    have keptGold : mc (addr (a.value + i)) = m (addr (a.value + i)) := by
      have miss : ¬Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) (addr (a.value + i)) := by
        unfold zeroFrom Ssz.Layout.Within
        rw [if_pos var, toNat_addr_lt hkn]
        omega
      rw [frame _ hs hc, z.cleared (addr (a.value + i)), if_neg miss]
      exact g.kept _ (outputApart he hv) hs
    exact rp.trans keptGold

private theorem decode_output_byte {m mc after : Bytes}
    {d ctx sl c start count v nx size : Nat} {st : DState}
    (setup : TopSetup m mc d ctx sl c start count v nx)
    (accepted : deTopWalk (descriptorAt m d) m v start count = .ok (st, size))
    (ent : DecodeValue.entry mc (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)))
    (mode : DecodeValue.writes mc (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) = true)
    (res : resultKeep mc (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) 0 after)
    (encoding : start + count ≤ 2 ^ 56) (fit : v + size < 2 ^ 64) :
    ∀ k, k < 2 ^ 64 → v ≤ k → k < v + size →
      byteAt after k = (lastStore st.writes k).getD (byteAt mc k) := by
  intro k hkn lo hi
  have hw := topWalk_ok accepted
  have hfit : ∀ k b, lastStore st.writes k = some b → k < 2 ^ 64 :=
    fun _ _ => topStores_fit setup.valid setup.count64 encoding accepted fit
  have hsz := Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m d v start count
  have region := top_vr setup rfl (fun fixed => hsz fixed st size accepted) (addr k)
  have natEq : (addr k).toNat = k := toNat_addr_lt hkn
  have lo' : v ≤ (addr k).toNat := natEq.symm ▸ lo
  have hi' : (addr k).toNat < v + size := natEq.symm ▸ hi
  exact topByteAfter setup ent mode hw hfit res hkn (region.mpr ⟨lo', hi'⟩)

/-- Convert the write call's exact byte result to the original output and the caller-owned capacity. -/
theorem write_output (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size)
    (written : writtenExtent m a = size) (extent : size ≤ valueExtent m a)
    {stMeasure st : DState}
    (measure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (stMeasure, size))
    (run : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (memory : s.mem = writeCallMem e.state t.mem (writeRoot m a))
    (entryC : DecodeValue.entry (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size)))
    (res : resultKeep (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size)) 0 (fun p => f.mem.read8 p)) :
    (∀ k, (if (rootNode m a.type).sszSize ≠ 0 then a.value else a.value + 8) ≤ k →
      k < a.value + size → byteAt (fun p => f.mem.read8 p) k = (lastStore st.writes k).getD 0) ∧
    ((rootNode m a.type).sszSize = 0 → u64At (fun p => f.mem.read8 p) a.value = u64At m a.value) := by
  let mc := writeBytes e m a t
  let after : Bytes := fun p => f.mem.read8 p
  have hm : (fun p => s.mem.read8 p) = mc := by funext p; rw [memory]
  have ctx := write_ctx he A big g z written extent
  have ts := write_top_setup he A big g z written extent
  have mode : DecodeValue.writes mc (dArgsFor m a e.state (topRoom (DD m a) size)) = true :=
    decide_eq_true ctx.2.1
  have b := bl_facts he
  have outCap := he.2.2.2.2.2.1
  have endFit : a.value + size < 2 ^ 64 := by omega
  have ent' : DecodeValue.entry mc (dArgsFor m a e.state (topRoom (DD m a) size)) := hm ▸ entryC
  have res' : resultKeep mc (dArgsFor m a e.state (topRoom (DD m a) size)) 0 after := hm ▸ res
  have outside : ∀ p, ¬stack e p → ¬Ssz.Layout.Within (a.scratch + 112) 16 p → mc p = t.mem.read8 p :=
    callMem_outside he A big t.mem (writeRoot m a)
  exact output_of_decoded (f := f) he A big g z written extent measure run (mc := mc) outside
    (decode_output_byte ts run ent' mode res' b.2 endFit)

end
end Ssz.ARM64.ssz_deserialize
