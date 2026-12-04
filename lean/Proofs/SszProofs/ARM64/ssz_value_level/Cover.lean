import SszProofs.ARM64.ssz_value_level.Reader
import SszProofs.RISCV64.ssz_value_level.Cover

/-!
The packed bytes of the level of a valid slot lie inside the bytes of the value
(`packed_cover`, the statement of `MerkleWalkBounds.packed_cover`), and the sums the
machine forms for a packed level do not wrap (`packed_nowrap`).
-/

namespace Ssz.ARM64.ssz_value_level.Cover

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.ValueLevel

theorem packed_cover (D : Descriptor) (hN : Reader.AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).count = ((valueLevel D m i s).b + 31) / 32 ∧
      ∃ x n, x + n ≤ 2 ^ 64 ∧ x ≤ (valueLevel D m i s).a ∧
        (valueLevel D m i s).a + (valueLevel D m i s).b ≤ x + n ∧ ∀ q, Within x n q → slotSpan D m i s q :=
  Ssz.Proofs.ValueCover.packed_cover D hN m i s hs hp

/-- `ssz_value_level` on a packed level: the data fits, the 96 bytes of `level` lie apart from it, so
`length + 31` is below 2^64; the count is `ceil(length / 32)`. -/
theorem packed_nowrap (m : Memory) (a : Args) (he : spec.entry m a) (W : Level)
    (hW : valueLevel (D m a) m (nodeIndex m a) (slotRef m a) = W) (hp : W.mode = modePacked) :
    W.a + W.b ≤ 2 ^ 64 ∧ W.b + 96 ≤ 2 ^ 64 ∧ W.b + 31 < 2 ^ 64 ∧ W.count = (W.b + 31) / 32 := by
  obtain ⟨⟨hv, _⟩, _, _, _, hsv, _, hfl, _, _, hap⟩ := he
  have hN : Reader.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  have hfl' : a.level + 96 ≤ 2 ^ 64 := hfl
  generalize D m a = DD at hN hsv hap hW
  generalize nodeIndex m a = ii at hsv hap hW
  generalize slotRef m a = ss at hsv hap hW
  generalize a.level = lv at hfl' hap
  rw [← hW] at hp
  obtain ⟨hcnt, x, n, hx, hxa, hab, hsp⟩ := packed_cover DD hN m ii ss hsv hp
  rw [hW] at hcnt hxa hab
  have hb := Reader.apart_bound x n lv 96 hx hfl' (by decide) (fun q hq => hap q (hsp q hq))
  exact ⟨by omega, by omega, by omega, hcnt⟩

end Ssz.ARM64.ssz_value_level.Cover
