import SszProofs.ARM64.ssz_decode_value.PathE14

/-!
Group (e) closed for the `stB` of `Paths`: `path_e : PathE stB` from the two reference facts
every self call carries (`ErrNZ`, `CallStores`, see `SelfCall.lean`). `PartBase` is proved
from the entry (`partBase`), the bound `2^72 ≤ stB` is `stB_big`, `PE6568` is `pe6568`,
`PE6916` is `pe6916`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue

theorem path_e (en' : ErrNZ) (cs : CallStores) : PathE stB :=
  path_e_of partBase (fun m a => stB_big m a)
    (fun _ _ _ he adm ih j288 => pe6568 en' cs he adm ih j288)
    (fun _ _ _ he adm ih j288 => pe6916 en' cs he adm ih j288)

end Ssz.ARM64.ssz_decode_value
