import SszProofs.X86_64.ssz_hash_tree_root.Final
import SszProofs.X86_64.ssz_value_level.Level

/-! Word reads through 8-byte stores at natural-number addresses, and the words that
SETUP_CTX and TOP_SLOT leave: `CtxWords` (the `Ctx` at `scratch + 96` and the `sha`
header at `scratch + 8`) and `SlotWords` (the top slot at `SP`). -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- A word read past a store that does not overlap it. -/
theorem rd_over (M : Mem) (A B : Nat) (v : Val) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (h : A + 8 ≤ B ∨ B + 8 ≤ A) : (M.writeSize .q (nv B) v).readSize .q (nv A) = M.readSize .q (nv A) := by
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  apply store_nat_outside _ _ hB
  rw [toNat_ofNat_lt (by omega)]; omega

/-- A word read back as the `u64At` of the memory. -/
theorem u64_of_read (M : Mem) (x v : Nat) (hx : x + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64)
    (h : M.readSize .q (nv x) = nv v) : u64At M.read x = v := by
  have := ssz_value_level.holds_read M x 0 v (by simpa using hx) hv (by simpa using h)
  simpa using this.2

/-- The words two memories agree on, read the same. -/
theorem read_same {M M' : Mem} (x : Nat) (hx : x + 8 ≤ 2 ^ 64)
    (s : ∀ j < 8, M'.read (nv (x + j)) = M.read (nv (x + j))) : M'.readSize .q (nv x) = M.readSize .q (nv x) := by
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]; exact s j hj

/-- The form TOP_SLOT stores for the root type. -/
def topForm (m : Bytes) (a : Args) : Nat :=
  if (rootNode m a.type).sszSize ≠ 0 then formPlace else formTop

/-- The words of the `Ctx` and of the `sha` header. -/
structure CtxWords (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  nodes : M.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset)
  fields : M.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset)
  write : M.readSize .q (nv (a.scratch + 112)) = nv 0
  sha : M.readSize .q (nv (a.scratch + 128)) = nv (a.scratch + 8)
  zero : M.readSize .q (nv (a.scratch + 136)) = nv (e.link.base.toNat + zeroHashesOffset)
  s0 : M.readSize .q (nv (a.scratch + 8)) = nv 88
  s8 : M.readSize .q (nv (a.scratch + 16)) = nv 24
  s16 : M.readSize .q (nv (a.scratch + 24)) = nv 64

/-- The words of the top slot. -/
structure SlotWords (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  p : M.readSize .q (SP e) = nv a.value
  b : M.readSize .q (SP e + 8) = nv a.value
  form : M.readSize .q (SP e + 0x10) = nv (topForm m a)

/-- The bytes of the `sha` header and of the `Ctx`. -/
def CtxBytes (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 24 p ∨ Within (a.scratch + 96) 48 p

theorem CtxWords.transfer {e : Env} {m : Bytes} {a : Args} {M M' : Mem} (h : CtxWords e m a M)
    (fit : a.scratch + 144 ≤ 2 ^ 64) (s : ∀ p, CtxBytes a p → M'.read p = M.read p) : CtxWords e m a M' := by
  have w (x : Nat) (lo : a.scratch + 8 ≤ x ∧ x + 8 ≤ a.scratch + 32 ∨ a.scratch + 96 ≤ x ∧ x + 8 ≤ a.scratch + 144) :
      M'.readSize .q (nv x) = M.readSize .q (nv x) :=
    read_same x (by omega) (fun j hj => s _ (by
      unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega))
  exact ⟨(w _ (by omega)).trans h.nodes, (w _ (by omega)).trans h.fields, (w _ (by omega)).trans h.write,
    (w _ (by omega)).trans h.sha, (w _ (by omega)).trans h.zero, (w _ (by omega)).trans h.s0,
    (w _ (by omega)).trans h.s8, (w _ (by omega)).trans h.s16⟩

end Ssz.X86_64.ssz_hash_tree_root
