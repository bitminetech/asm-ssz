import SszProofs.ARM64.ssz_deserialize_size.Equal
import SszProofs.ARM64.ssz_decode_value.PubFootprint
import SszProofs.ARM64.MerkleRecPubCall

/-!
The two-run frame of the public trace of `ssz_deserialize_size` (ARM64).

- `DecRdN m a`: the bytes of a call of `ssz_decode_value` that two runs must agree on: the
  descriptor, the first 48 bytes of the `Ctx` (the words the code reads are `nodes`, `fields`,
  `write`, `end`), the 32 bytes of the slot, the first 8 bytes of the cursor (`pos`), the second
  cursor word `next` when the slot form is `SSZ_FORM_PLACE`, and the encoding
  `[cursor.pos, ctx.end)`. For another form the callee saves the original `next` for error
  restoration and replaces it before using the cursor to decode. These saved bits can differ
  between runs, as can the unused `Ctx` bytes 48 to 63, the `sha` ByteList and its data, and
  the zero table.
- `DecPubN`: the callee's public trace at the narrow set, with equal events: two entries with the
  same placement and stack pointer, admissible under the stack grant by frames (`bmachine`), whose
  memories agree on `DecRdN`, have equal events.
- `Agr G M M'`: two memories agree on the bytes `G`; it survives equal `write64`s.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev DecRdN := ssz_decode_value.DecRdN

abbrev DecPubN := ssz_decode_value.DecPubN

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

/-- With public placement and descriptor agreement, the measure call receives equal arguments. -/
theorem callArgs_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (entry₁ : entry m₁ a) (pub : SamePublic e₁ e₂)
    (agree : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂) :
    dArgs m₁ a e₁.state = dArgs m₂ a e₂.state := by
  have d := Ssz.Proofs.Reference.Frame.descSame_of_agree entry₁.1 agree
  have sp : S0 e₁.state = S0 e₂.state :=
    (S0_eq e₁.state).trans ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm)
  simp only [dArgs, Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs, slotN, curN, sp,
    d.root, Ssz.Proofs.Reference.Frame.nodeAddr_same d]

/-- Two completed calls have the same callee events when the narrow input bytes agree. -/
theorem callEvents_same (trace : DecPubN) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {t₁ t₂ f₁ f₂ : State} {o₁ o₂ : Nat} {b₁ b₂ : Event} {L₁ L₂ : List Event}
    (pub : SamePublic e₁ e₂) (sp : t₁.sp = t₂.sp)
    (args : dArgs m₁ a e₁.state = dArgs m₂ a e₂.state)
    (agree : ∀ p, DecRdN (fun q => t₁.mem.read8 q) (dArgs m₁ a e₁.state) p →
      t₁.mem.read8 p = t₂.mem.read8 p)
    (call₁ : DOut e₁ m₁ a t₁ f₁ o₁ b₁ L₁) (call₂ : DOut e₂ m₂ a t₂ f₂ o₂ b₂ L₂) :
    L₁ = L₂ := by
  obtain ⟨ec₁, base₁, sha₁, sp₁, entry₁, adm₁, walk₁⟩ := call₁.callee
  obtain ⟨ec₂, base₂, sha₂, sp₂, entry₂, adm₂, walk₂⟩ := call₂.callee
  rw [← args] at entry₂ adm₂
  exact trace ec₁ ec₂ _ _ _ f₁ f₂ L₁ L₂ entry₁ entry₂ adm₁ adm₂
    (base₁.trans (pub.1.trans base₂.symm)) (sha₁.trans (pub.2.1.trans sha₂.symm))
    (sp₁.trans (sp.trans sp₂.symm)) agree walk₁ walk₂

/-- The narrow input bytes in the concrete layout prepared by the top-level caller. -/
theorem decRdN_top {m mc : Bytes} {d ctx sl c start count v nx room : Nat}
    (setup : Ssz.Proofs.Reference.CallSite.DecodeTop.TopSetup m mc d ctx sl c start count v nx)
    (p : Address) :
    DecRdN mc (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m d ctx sl c room) p ↔
      descriptorBytes m d p ∨ Ssz.Layout.Within ctx 48 p ∨ Ssz.Layout.Within sl 32 p ∨
        Ssz.Layout.Within c 8 p ∨
        ((Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m d) v).form = formPlace ∧
          Ssz.Layout.Within (c + 8) 8 p) ∨ Ssz.Layout.Within start count p := by
  obtain ⟨_, _, slot, _, pos, _, endA⟩ :=
    Ssz.Proofs.Reference.CallSite.DecodeTop.top_nums (room := room) setup
  unfold DecRdN ssz_decode_value.DecRdN
  rw [slot, pos, endA, Nat.add_sub_cancel_left]
  exact Iff.of_eq (congrArg (fun P => P p ∨ Ssz.Layout.Within ctx 48 p ∨ Ssz.Layout.Within sl 32 p ∨
    Ssz.Layout.Within c 8 p ∨
    ((Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m d) v).form = formPlace ∧
      Ssz.Layout.Within (c + 8) 8 p) ∨ Ssz.Layout.Within start count p)
    (Ssz.Proofs.Reference.Frame.descriptorBytes_frame setup.valid setup.desc))

end Ssz.ARM64.ssz_deserialize_size
