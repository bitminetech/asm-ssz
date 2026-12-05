import SszProofs.ARM64.ssz_decode_value.PathE7

/-!
Group (e) assembled: `path_e_of` gives `PathE stB` from

- `PartBase` (Reference request, label 55 and the two `WRITE_PARTREF` of the group),
- a bound `2^72 ≤ stB` (the `stB` of `Paths` meets it: `stB_big`),
- `PE6568` (6568 to 6680: the `PartRef`, `cursor.next` past the entries, the loop of
  label 52 with its self calls) and `PE6916` (6916 to 7048: the `PartRef`, `cursor.pos`
  past the table, the nested loop of label 68 with its self calls), each from the
  induction hypothesis and `J288`.

Everything else of labels 50 to 69 is proved: label 50 (`pe_head`), label 55 (`pe55`),
label 60 for a `Vector` (`pe_vec`) and a `List` (`pe_list`), labels 64 to 66 (`pe_chk`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue

theorem path_e_of {stB : Bytes → Args → Nat} (pb : PartBase) (hB : ∀ m a, 2 ^ 72 ≤ stB m a)
    (h6568 : ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → PE6568 stB e m a)
    (h6916 : ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J288 stB e m a → PE6916 stB e m a) :
    PathE stB := by
  intro e m a he adm ih j288
  have A : Adm e m a := adm
  have j55 := pe55 pb hB he A j288
  exact pe_head hB he A j55 (h6568 e m a he adm ih j288)
    (pe_var hB he A j55 (pe_chk hB he A (h6916 e m a he adm ih j288)))

end Ssz.ARM64.ssz_decode_value
