import SszProofs.RISCV64.ssz_subtree_root.PubCloseT

/-! `ssz_subtree_root` blocks with their exact access lists and step counts (`extract_lists`):
the access list of each is a definition `<name>_A…` of the base, `sp`, the arguments and the
public numbers of the run. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Ssz.Contract.SubtreeRoot
open Ssz.RISCV64.Machine (Env Bytes)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- `pathEnd` with the pending flag set. -/
theorem pathEndT (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {F1 : Ssz.Reference.Frontier}
    {c0 : Bool × ByteArray} {u : Crypto.RISCV64.CPU} (h : AtC b e m a F1 c0 (dp m a) true u) :
    ∃ v A n, Ssz.RISCV64.Seg.Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 14 ∧
      AtE b e m a v ∧ Ssz.Layout.rootAt (fun q => v.mem.read8 q) a.out = (if true then Hm m a u.mem else F1 (dp m a)) ∧
      ∀ i < 80, v.mem.read8 (Ssz.Layout.addr (a.level + i)) = u.mem.read8 (Ssz.Layout.addr (a.level + i)) :=
  pathEnd ent adm hb h

/-- `pathEnd` with the pending flag clear. -/
theorem pathEndF (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {F1 : Ssz.Reference.Frontier}
    {c0 : Bool × ByteArray} {u : Crypto.RISCV64.CPU} (h : AtC b e m a F1 c0 (dp m a) false u) :
    ∃ v A n, Ssz.RISCV64.Seg.Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 14 ∧
      AtE b e m a v ∧ Ssz.Layout.rootAt (fun q => v.mem.read8 q) a.out = (if false then Hm m a u.mem else F1 (dp m a)) ∧
      ∀ i < 80, v.mem.read8 (Ssz.Layout.addr (a.level + i)) = u.mem.read8 (Ssz.Layout.addr (a.level + i)) :=
  pathEnd ent adm hb h

end

extract_lists pre as pre_x
extract_lists pathZero as pathZero_x
extract_lists pathSetupT as pathSetupT_x
extract_lists turnLeafT as turnLeafT_x
extract_lists mergeHashT as mergeHashT_x
extract_lists mergeEndT as mergeEndT_x
extract_lists exitLoop as exitLoop_x
extract_lists closeAT as closeAT_x
extract_lists closeBT as closeBT_x
extract_lists closeCT as closeCT_x
extract_lists closeD as closeD_x
extract_lists pathEndT as pathEndT_x
extract_lists pathEndF as pathEndF_x







end Ssz.RISCV64.ssz_subtree_root
