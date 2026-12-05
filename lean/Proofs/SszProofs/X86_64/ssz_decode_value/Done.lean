import SszProofs.X86_64.ssz_decode_value.PathC5
import SszProofs.X86_64.ssz_decode_value.PathD
import SszProofs.X86_64.ssz_decode_value.Pro

/-! The groups proved so far on x86-64, for the step bound `stepBound`, and `equal` from the
groups still open.

- `path_pro`: ENTER and the head (Pro.lean).
- group (c) (fixed size vector): `c_head`, `c_setup`, `c_next`, `c_iter` build (PathC0 to PathC5); the loop `c_loop` and `path_cv` (cut: PathC.lean timed out) are open, so `equal_of_open` takes `PathC stepBound`.
- `path_d`: the container part with its self call (PathD.lean).
- `path_g`: label 288 (PathG.lean).
- `equal_of_open`: `spec.Equal .x86_64 stepBound machine` from the groups (a), (b), (e), (f). -/
namespace Ssz.X86_64.ssz_decode_value
open Ssz.Contract.DecodeValue

theorem path_d : PathD stepBound :=
  fun e m a h ih j486 j1967 => path_dv e m a h h.regionOffStack ih j486 j1967

theorem equal_of_open (c : PathC stepBound) (a : PathA stepBound) (b : PathB stepBound) (e : PathE stepBound) (f : PathF stepBound) :
    spec.Equal .x86_64 stepBound machine :=
  equal_of_paths ⟨path_pro, a, b, c, path_d, e, f, path_g⟩

end Ssz.X86_64.ssz_decode_value
