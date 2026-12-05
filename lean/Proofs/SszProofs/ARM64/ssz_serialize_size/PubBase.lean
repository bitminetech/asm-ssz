import SszProofs.ARM64.ssz_serialize_size.Call1
import SszProofs.ARM64.MerkleRecPubCall

/-!
The two-run frame of the public trace of `ssz_serialize_size` and `ssz_serialize`.

- `EncRdN m a`: the bytes of a call of `ssz_encode_value` that two runs must agree on: the
  descriptor, the first 48 bytes of the `Ctx`, the 24 byte header of the `sha` ByteList, the
  zero roots, the first 24 bytes of the slot, the first 8 bytes of the cursor and the slot's
  value. The bytes outside it (`Ctx` bytes 48 to 63, the `sha` data, the slot's `scope` word,
  the second cursor word) are bytes of the caller's scratch and frame that its code never
  writes and the callee never reads; two runs of the caller may differ there.
- `EncPubN`: the callee's public trace at the narrow set, with equal events: two entries with
  the same placement and stack pointer, whose memories agree on `EncRdN`, have equal events.
- `Agr G M M'`: two memories agree on the bytes `G`; it survives equal `write64`s.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes two runs of `ssz_encode_value` must agree on (see the module doc). -/
def EncRdN (m : Bytes) (a : EncodeValue.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Ssz.Layout.Within a.ctx 48 p ∨ Ssz.Layout.Within (ctxSha m a.ctx) 24 p ∨
    Ssz.Layout.Within (ctxZero m a.ctx) (65 * 32) p ∨ Ssz.Layout.Within a.slot 24 p ∨
    Ssz.Layout.Within a.cursor 8 p ∨
    Ssz.Contract.L0.slotSpan (EncodeValue.D m a) m (EncodeValue.nodeIndex m a) (EncodeValue.slotRef m a) p

/-- The public trace of `ssz_encode_value` at the narrow set, with equal events. -/
def EncPubN : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : EncodeValue.Args) (f₁ f₂ : State) (evs₁ evs₂ : List Event),
    EncodeValue.entry m₁ a → EncodeValue.entry m₂ a →
    ssz_encode_value.machine.admissible e₁ m₁ a → ssz_encode_value.machine.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, EncRdN m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ → evs₁ = evs₂

/-- Two memories agree on the bytes `G`. -/
def Agr (G : BitVec 64 → Prop) (M M' : Arm64.Memory) : Prop := ∀ p, G p → M.read8 p = M'.read8 p

theorem Agr.write64 {G : BitVec 64 → Prop} {M M' : Arm64.Memory} (h : Agr G M M') (a v : BitVec 64) :
    Agr (fun p => G p ∨ Ssz.ARM64.Within a 8 p) (M.write64 a v) (M'.write64 a v) := by
  intro p hp
  by_cases hw : Ssz.ARM64.Within a 8 p
  · have hk : (p - a).toNat < 8 := hw
    have hp' : p = a + BitVec.ofNat 64 (p - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hp', read8_write64_at _ _ _ _ hk, read8_write64_at _ _ _ _ hk]
  · rw [read8_write64_out _ _ _ _ hw, read8_write64_out _ _ _ _ hw]
    exact h p (hp.resolve_right hw)

theorem Agr.mono {G H : BitVec 64 → Prop} {M M' : Arm64.Memory} (h : Agr G M M') (hH : ∀ p, H p → G p) :
    Agr H M M' := fun p hp => h p (hH p hp)

/-- The loaded text is the same in two memories that hold it. -/
theorem linked_text_same {b s : BitVec 64} {M M' : Arm64.Memory} (l : Linked b s M) (l' : Linked b s M')
    {p : BitVec 64} (hp : Ssz.Layout.Within b.toNat textBytes p) (fits : b.toNat + textBytes ≤ 2 ^ 64) :
    M.read8 p = M'.read8 p := by
  have hlen : (p - b).toNat < (program b s).code.length := by
    rw [lib_length]; unfold Ssz.Layout.Within at hp; bv_omega
  have hp' : p = b + BitVec.ofNat 64 (p - b).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have h1 := ((codeLoaded_iff.mp l.library).2.2 _ hlen).1
  have h2 := ((codeLoaded_iff.mp l'.library).2.2 _ hlen).1
  have hb : (program b s).base = b := rfl
  rw [hb] at h1 h2
  rw [hp', h1, h2]

end Ssz.ARM64.ssz_serialize_size
