import SszProofs.X86_64.ssz_active_fields_word.Facts

/-! The link of the written bytes to the reference: the four zero stores zero `out`, and a word
whose bytes have the bits of a position list is `activeWordOf` of that list. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference

theorem store_zero_inside (M : Mem) (A k : Nat) (hk : k < 8) : (M.writeSize .q (nv A) 0).read (nv (A + k)) = 0 := by
  have e : nv (A + k) = nv A + nv k := BitVec.ofNat_add A k
  rw [e]
  have := writeN_read_inside M (nv A) 0 8 k hk (by decide)
  simpa [Mem.writeSize, Size.bytes] using this

/-- After the four zero stores, byte `b` of `out` is zero. -/
theorem MZ_zero (R : Regs) (M : Mem) (out : Nat) (hr : R.get .rdx = nv out) (hout : out + 32 ≤ 2 ^ 64)
    (b : Nat) (hb : b < 32) : (MZ R M).read (nv (out + b)) = 0 := by
  unfold MZ
  rw [hr]
  simp only [ofNat_add_lit]
  have v : (nv (out + b)).toNat = out + b := toNat_ofNat_lt (by omega)
  rcases (by omega : b < 8 ∨ (8 ≤ b ∧ b < 16) ∨ (16 ≤ b ∧ b < 24) ∨ (24 ≤ b ∧ b < 32)) with c | c | c | c
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
    have := store_zero_inside M (out + 0) b (by omega)
    simpa using this
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
    have := store_zero_inside (M.writeSize .q (nv (out + 0)) 0) (out + 8) (b - 8) (by omega)
    rwa [show out + 8 + (b - 8) = out + b by omega] at this
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    have := store_zero_inside ((M.writeSize .q (nv (out + 0)) 0).writeSize .q (nv (out + 8)) 0) (out + 0x10)
      (b - 16) (by omega)
    rwa [show out + 0x10 + (b - 16) = out + b by omega] at this
  · have := store_zero_inside (((M.writeSize .q (nv (out + 0)) 0).writeSize .q (nv (out + 8)) 0).writeSize .q
      (nv (out + 0x10)) 0) (out + 0x18) (b - 24) (by omega)
    rwa [show out + 0x18 + (b - 24) = out + b by omega] at this

theorem bytes_ext (w v : ByteArray) (hw : w.size = 32) (hv : v.size = 32) (h : ∀ b < 32, w.get! b = v.get! b) :
    w = v := by
  obtain ⟨wd⟩ := w
  obtain ⟨vd⟩ := v
  have hw' : wd.size = 32 := hw
  have hv' : vd.size = 32 := hv
  congr 1
  apply Array.ext
  · rw [hw', hv']
  · intro i h1 h2
    have := h i (by omega)
    simpa [ByteArray.get!, h1, h2] using this

theorem rootAt_get (M : Bytes) (out b : Nat) (hb : b < 32) : (rootAt M out).get! b = byteAt M (out + b) := by
  simp [rootAt, bytesAt, ByteArray.get!, hb]

/-- A word whose bit `8 b + i` is a member test of `ps` is `activeWordOf ps`. -/
theorem root_eq (Mr : Mem) (out : Nat) (ps : List Nat) (h256 : ∀ p ∈ ps, p < 256)
    (hb : ∀ b i, b < 32 → i < 8 → (Mr.read (nv (out + b))).getLsbD i = decide (b * 8 + i ∈ ps)) :
    rootAt Mr.read out = activeWordOf ps := by
  have z : zeroNode.size = 32 := by decide
  obtain ⟨fsz, fb⟩ := foldl_bits ps h256 zeroNode z
  unfold activeWordOf
  apply bytes_ext _ _ (by simp [rootAt, bytesAt, ByteArray.size]) fsz
  intro b hb32
  apply uint8_ext_bits
  intro i hi
  rw [rootAt_get _ _ _ hb32, fb b i hb32 hi]
  have zb : ubit (zeroNode.get! b) i = false := by
    have : zeroNode.get! b = 0 := by simp [zeroNode, ByteArray.get!, hb32]
    rw [this]; exact ubit_zero i
  rw [zb, Bool.false_or]
  exact hb b i hb32 hi

end Ssz.X86_64.ssz_active_fields_word
