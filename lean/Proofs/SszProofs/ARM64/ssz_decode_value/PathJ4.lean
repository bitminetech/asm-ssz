import SszProofs.ARM64.ssz_decode_value.PathJ3

/-!
Group (b), label 35, the delimiter clear (5968 to 6000) and the hand over to `bits_fin`.

- `clr_tab`, `clr_eq`: the cleared byte as a bit vector.
- `hold_clr`: the stores of a walk state after one more single byte store.
- `good_bev1`, `vr_read`: one byte access of the value region.
- `bits_mid`: from the state at 5968 (after `COPY_IN`), `Done`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt bytesAt roundUp8 ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem clr_tab : ∀ n : Fin 256, ∀ d : Fin 8,
    ((⟨BitVec.ofNat 8 n.val⟩ : UInt8) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d.val)).toBitVec =
      BitVec.ofNat 8 n.val &&& ~~~(1#8 <<< d.val) := by
  decide +kernel

theorem clr_eq (b : BitVec 8) {d : Nat} (hd : d < 8) :
    ((⟨b⟩ : UInt8) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)).toBitVec = b &&& ~~~(1#8 <<< d) := by
  obtain ⟨n, rfl⟩ : ∃ n : Fin 256, b = BitVec.ofNat 8 n.val := ⟨⟨b.toNat, b.isLt⟩, by simp⟩
  exact clr_tab n ⟨d, hd⟩

theorem hold_clr {M M' : Crypto.Baseline.Memory} {ws : List (Nat × ByteArray)} {x : Nat} {y : UInt8}
    (hx : x < 2 ^ 64) (h1 : M' (BitVec.ofNat 64 x) = y.toBitVec)
    (h2 : ∀ p, p ≠ BitVec.ofNat 64 x → M' p = M p)
    (hq : ∀ q z, lastStore ws q = some z → q < 2 ^ 64) (hold : HoldsStores M ws) :
    HoldsStores M' (ws ++ [(x, ⟨#[y]⟩)]) := by
  apply holds_snoc
  · intro j hj
    have hj0 : j = 0 := by
      have : (⟨#[y]⟩ : ByteArray).size = 1 := rfl
      omega
    subst hj0
    show (⟨M' (BitVec.ofNat 64 (x + 0))⟩ : UInt8) = _
    rw [Nat.add_zero, h1]
    rfl
  · intro q z hz hn
    have hq64 := hq q z hz
    have hne : BitVec.ofNat 64 q ≠ BitVec.ofNat 64 x := fun h => by
      have := ofNat_inj hq64 hx h
      apply hn
      have h1 : (⟨#[y]⟩ : ByteArray).size = 1 := rfl
      omega
    rw [← hold q z hz]
    show (⟨M' (BitVec.ofNat 64 q)⟩ : UInt8) = ⟨M (BitVec.ofNat 64 q)⟩
    rw [h2 _ hne]

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem good_bev1 (A : Adm e m a) (o : Nat) (w : Bool) {X : BitVec 64}
    (hw : w = true → writable m a X) (hr : w = false → readable m a X ∨ writable m a X) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [bev e.base o (T0 e).sp w X 1] := by
  apply good_of_own
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => by
    have : i = 0 := by omega
    subst this
    exact ⟨fun h => by simpa using hw h, fun h => by simpa using hr h⟩

theorem vr_read (he : entry m a) (A : Adm e m a) (hw : writes m a = true) {u : State} {F : Nat → Bool}
    (c : Ctx e.base e.sha (T0 e) F (WS e m a) u) {q : Address} (hv : valueRegion m a q) :
    u.mem.canRead q 1 = true := by
  have wq : writable m a q := Or.inr ⟨hw, hv⟩
  refine (c.keep _).1 ?_
  rw [(enter_regs e.state 192).2.2.2.2.2]
  exact enter_canRead _ _ _ _ 1 (A.writePerm _ wq).1

end

end Ssz.ARM64.ssz_decode_value
