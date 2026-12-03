import SszProofs.RISCV64.ssz_level_leaf.PackedB

/-! `ssz_level_leaf` on a packed level: the copy loop and the state at 0x136a. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount packedLeafWalk leafWalk leafWalkFields)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

theorem chg_cpy {b : Nat} {e : Env} {Wr : Address → Prop} {m : Bytes} {M : Memory} (h : Chg b e Wr m M)
    (src dst : Addr) : ∀ n, (∀ i, i < n → Wr (dst + ofN i)) → Chg b e Wr m (cpy M src dst n)
  | 0, _ => h
  | n + 1, hw => by
    intro p hp
    show _ ∨ _
    change ((cpy M src dst n).write8 (dst + ofN n) _).read8 p ≠ m p at hp
    rw [Crypto.ARM64.Imported.read8_write8] at hp
    split at hp
    · next he => rw [he]; exact Or.inr (hw n (by omega))
    · exact chg_cpy h src dst n (fun i hi => hw i (by omega)) p hp

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem src_add (ent : entry m a) (hp : (L m a).mode = Ssz.Layout.modePacked) {t : Nat}
    (ht : t < packedCopyCount (L m a) (idx m a)) : srcOf m a + ofN t = ofN ((L m a).a + 32 * idx m a + t) := by
  obtain ⟨p1, _, _, hd⟩ := packedFacts ent hp
  have lt := (hd t ht).1
  have iL : idx m a < 2 ^ 64 := u64_lt m _
  have aL : (L m a).a < 2 ^ 64 := u64_lt m _
  have h32 : idx m a * 2 ^ 5 % 2 ^ 64 = 32 * idx m a := by
    rw [Nat.mod_eq_of_lt (by have := (show (L m a).b < 2 ^ 64 from u64_lt m _); omega)]; omega
  apply BitVec.eq_of_toNat_eq
  unfold srcOf
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_of iL, Nat.shiftLeft_eq,
    toNat_of aL, toNat_of (show t < 2 ^ 64 by omega), toNat_of lt]
  show (((L m a).a + idx m a * 2 ^ 5 % 2 ^ 64) % 2 ^ 64 + t) % 2 ^ 64 = (L m a).a + 32 * idx m a + t
  rw [h32, Nat.mod_eq_of_lt (show (L m a).a + 32 * idx m a < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt lt]

end

end Ssz.RISCV64.ssz_level_leaf
