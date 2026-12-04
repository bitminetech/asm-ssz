import SszProofs.X86_64.ssz_level_leaf.Final
import SszProofs.X86_64.ssz_level_root.MixBytes
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.SubtreeContract

/-! Memory facts of the packed path of `ssz_level_leaf`: the zeroed `out` (`mixMem` with
length 0), the byte copy between two ranges that do not overlap (`copyMem_nat`), and the
source bytes of the copy (`copy_src`: inside the value's bytes, below 2^64). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved mixMem mixMem_byte)

theorem byte_copy (M src : Mem) (a b : Val) : (M.writeSize .b a (src.readSize .b b)).read a = src.read b := by
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  have h1 := writeN_read_inside M a (src.readN b 1) 1 0 (by omega) (by omega)
  have h2 := readN_byte src b 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1 h2
  rw [h1, ← h2]

theorem copyMem_nat (n : Nat) : ∀ (M : Mem) (S T : Nat), S + n ≤ 2 ^ 64 → T + n ≤ 2 ^ 64 → (S + n ≤ T ∨ T + n ≤ S) →
    ∀ P, P < 2 ^ 64 → (copyMem M (nv S) (nv T) n).read (nv P) =
      if T ≤ P ∧ P < T + n then M.read (nv (S + (P - T))) else M.read (nv P) := by
  induction n with
  | zero => intro M S T _ _ _ P _; simp only [copyMem]; rw [if_neg (by omega)]
  | succ n ih =>
    intro M S T hS hT ap P hP
    show (copyMem (M.writeSize .b (nv T) (M.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) n).read (nv P) = _
    rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl,
      ih _ (S + 1) (T + 1) (by omega) (by omega) (by omega) P hP]
    by_cases c1 : T + 1 ≤ P ∧ P < T + 1 + n
    · rw [if_pos c1, if_pos (by omega), byte_outside _ _ _ _ (by
        intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
        omega),
        show S + 1 + (P - (T + 1)) = S + (P - T) by omega]
    · rw [if_neg c1]
      by_cases c2 : P = T
      · subst c2
        rw [if_pos (by omega), byte_copy, Nat.sub_self, Nat.add_zero]
      · rw [byte_outside _ _ _ _ (by
          intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
          omega)]
        rw [if_neg (by omega)]

theorem mixMem_outside (M : Mem) (A len : Nat) (hA : A + 32 ≤ 2 ^ 64) (p : Val)
    (hp : p.toNat < A ∨ A + 32 ≤ p.toNat) : (mixMem M A len).read p = M.read p := by
  unfold mixMem
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

theorem mixMem_zero (M : Mem) (A : Nat) (hA : A + 32 ≤ 2 ^ 64) (t : Nat) (ht : t < 32) :
    (⟨(mixMem M A 0).read (addr (A + t))⟩ : UInt8) = 0 := by
  rw [mixMem_byte M A 0 hA (by decide) t ht]
  split <;> simp

/-- The source bytes of the copy of a packed leaf: inside the value's bytes, below 2^64;
and `32 × index` is below the data length. -/
theorem copy_src (m : Bytes) (a : Args) (he : entry m a) (hp : (L m a).mode = modePacked) :
    32 * idx m a < (L m a).b ∧ ∀ t < packedCopyCount (L m a) (idx m a),
      (L m a).a + 32 * idx m a + t < 2 ^ 64 ∧
      slotSpan (D m a) m a.node a.slot (addr ((L m a).a + 32 * idx m a + t)) := by
  have nw := Ssz.Proofs.Reference.MerkleWalkBounds.LevelLeaf.copy_nowrap m a he hp
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := he
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨hmo, hco, ha, hb, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ hL.2
  rw [hmo] at hp
  obtain ⟨hcnt, x, n, hx, hxa, hab, hsp⟩ :=
    Ssz.Proofs.Reference.MerkleWalkBounds.packed_cover (D m a) hN m _ _ hL.1 hp
  have hk' : idx m a < ((L m a).b + 31) / 32 := by rw [hb, ← hcnt, ← hco]; exact hk
  refine ⟨by omega, fun t ht => ⟨(nw t ht).2, hsp _ ?_⟩⟩
  have := (nw t ht).2
  have := (nw t ht).1
  rw [← ha] at hxa; rw [← ha, ← hb] at hab
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

end Ssz.X86_64.ssz_level_leaf
