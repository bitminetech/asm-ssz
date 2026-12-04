import SszProofs.ARM64.ssz_decode_value.PathB7

/-!
Group (b): `BaseLe` from the entry (its parts `slot.p + 16 ≤ cursor.next` and
`slot.b ≤ slot.p` for a variable-size value in place), and `path_b_delim`: `PathBN stB`
given the `BitList` continuation at 5860 (label 35).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue

set_option maxHeartbeats 4000000

theorem baseLe : BaseLe := by
  intro m a he _ hpl hs
  have hn := Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1
  have hn' := Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq m a (node_of he).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h16, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := he
  simp only [hn] at h16
  rw [hn'] at hb
  have h1 := h16 hpl hs
  have h2 := hb hpl hs
  omega

/-- **Group (b)** given the `BitList` part from label 35 (5860). -/
theorem path_b_delim
    (jd : ∀ e m a, entry m a → bmachine.admissible e m a → J288 stB e m a → JDelim stB e m a) : PathBN stB := by
  apply path_b_of baseLe
  intro e m a he adm j288
  have A : Adm e m a := adm
  exact bits_head he A baseLe (stB_ge70 m a) (jd e m a he adm j288)

end Ssz.ARM64.ssz_decode_value
