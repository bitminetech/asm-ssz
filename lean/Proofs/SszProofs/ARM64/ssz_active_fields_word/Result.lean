import SszProofs.ARM64.ssz_active_fields_word.Footprint

/-!
The result of `ssz_active_fields_word`: the machine's `flags >> 8` words are the contract's
`positions`, and the memory the call leaves holds `Reference.activeWordOf positions` at `out`.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem pos_lt (he : entry m a) : ∀ p ∈ positions m a, p < 256 := by
  have cr := core he
  rw [positions_eq he]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact cr.pos k (List.mem_range.mp hk)

/-- The loaded `flags >> 8` words are the positions. -/
theorem flags_pos (he : entry m a) (adm : Adm e m a) :
    (flagsList e.state.mem (len m a) (BitVec.ofNat 64 (F0 m a))).map (fun f : BitVec 64 => (f >>> 8).toNat) =
      positions m a := by
  have h0 := flagsList_eq e.state.mem m adm.memory (F0 m a) (len m a) 0
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, positions_eq he, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, gF, Nat.zero_add]
  rw [ofNat_shr8 _ (u64_lt m _)]

theorem result_of (he : entry m a) (adm : Adm e m a) {f : State}
    (hmem : f.mem = orAll (BitVec.ofNat 64 a.out) (clearOut e.state.mem (BitVec.ofNat 64 a.out))
      (flagsList e.state.mem (len m a) (BitVec.ofNat 64 (F0 m a)))) :
    Ssz.Layout.rootAt (fun p => f.mem.read8 p) a.out = Ssz.Reference.activeWordOf (positions m a) := by
  have hfl := flags_pos he adm
  have hfl256 : ∀ g ∈ flagsList e.state.mem (len m a) (BitVec.ofNat 64 (F0 m a)), (g >>> 8).toNat < 256 :=
    fun g hg => pos_lt he _ (by rw [← hfl]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)
  apply root_of_bits _ _ _ (pos_lt he)
  intro b j hb hj
  have eb : Ssz.Layout.addr (a.out + b) = BitVec.ofNat 64 a.out + BitVec.ofNat 64 b := (off_ofNat _ _).symm
  show (f.mem.read8 (Ssz.Layout.addr (a.out + b))).getLsbD j = _
  rw [eb, hmem, word_read e.state.mem _ _ hfl256 b j hb hj, hfl]

end

end Ssz.ARM64.ssz_active_fields_word
