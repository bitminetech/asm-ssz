import SszProofs.X86_64.ssz_active_fields_word.Loop

/-! What the byte `or` of the loop does to memory, byte by byte. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64

theorem write_b_read (M : Mem) (a v q : Val) :
    (M.writeSize .b a v).read q = if q = a then v.setWidth 8 else M.read q := by
  have e : M.writeSize .b a v = M.write a (v.setWidth 8) := rfl
  rw [e]
  by_cases h : q = a
  · subst h; simp
  · rw [Mem.read_write_ne _ _ _ _ h]; simp [h]

theorem read_b (M : Mem) (a : Val) : M.readSize .b a = (M.read a).setWidth 64 := by
  have e : M.readSize .b a = ((M.readN (a + 1) 0) <<< 8) ||| (M.read a).setWidth 64 := rfl
  rw [e]
  simp [Mem.readN]

theorem or_byte (c : Nat) (hc : c < 8) :
    ∀ x : BitVec 8, ((x.setWidth 64 ||| (((1 : Val) <<< c) &&& Size.b.mask)) &&& Size.b.mask).setWidth 8 =
      x ||| (1 : BitVec 8) <<< c := by
  intro x
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 256 ∧ x = BitVec.ofNat 8 n := ⟨x.toNat, x.isLt, by simp⟩
  revert hn
  revert n
  interval_cases c <;> decide +kernel

/-- The byte `or` of position `p` sets bit `p mod 8` of byte `p / 8` of the word and changes no other byte. -/
theorem orBit_read (M : Mem) (out p q : Val) :
    (orBit M out p).read q =
      if q = out + (p >>> 3) then M.read q ||| (1 : BitVec 8) <<< (p.toNat % 8) else M.read q := by
  unfold orBit
  rw [write_b_read]
  by_cases h : q = out + (p >>> 3)
  · rw [if_pos h, if_pos h, h, read_b, or_byte _ (Nat.mod_lt _ (by decide))]
  · rw [if_neg h, if_neg h]

end Ssz.X86_64.ssz_active_fields_word
