import SszProofs.X86_64.ssz_decode_value.PathA7

/-! **Group (a) on x86-64 (`ssz_decode_value`), proved**: `path_a : PathA stepBound`.

The dispatch at 74 to 141 (`pa_dispatch`), the head of the fixed size leaf with the hardened
label 10 compare, 143 to 175 (`pa_leaf_head`), its type checks, 176 to 223 (`pa_leaf_types`) and
its end, 223 to 245: the cursor store, the `ctx.write` test and the `rep movsb` copy
(`pa_leaf`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec

theorem path_a : PathA stepBound := by
  intro e m a h j244 j381 j824 j1967
  exact h.pa_dispatch j244 j381 j824
    (h.pa_leaf_head (fun m a => stepBound_big m a)
      (h.pa_leaf_types (fun m a => stepBound_big m a) (h.pa_leaf (fun m a => stepBound_big m a) j1967)))

end Ssz.X86_64.ssz_decode_value
