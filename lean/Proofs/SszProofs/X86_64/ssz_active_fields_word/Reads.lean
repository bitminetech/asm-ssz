import SszProofs.X86_64.ssz_active_fields_word.Facts

/-! The loop of `ssz_active_fields_word` over the descriptor: for `n` turns from a record, the byte
indices are below 32, memory changes only inside `out`, the data accesses are a function of the
descriptor bytes, and bit `i` of byte `b` of `out` is set when `8 b + i` is a layout position. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem readLE_lt (m : Bytes) : ∀ (a n : Nat), readLE m a n < 256 ^ n
  | _, 0 => by simp [readLE]
  | a, n + 1 => by
    have := readLE_lt m (a + 1) n
    have b : (byteAt m a).toNat < 256 := (byteAt m a).toNat_lt
    rw [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Bytes) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m a 8

theorem shl1_bit : ∀ c < 8, ∀ i < 8, ((1 : BitVec 8) <<< c).getLsbD i = decide (i = c) := by decide

/-- The byte `or` of position `u / 256` sets exactly that bit of `out`. -/
theorem orBit_bit (M : Mem) (out : Nat) (hout : out + 32 ≤ 2 ^ 64) (u : Nat) (hu : u < 2 ^ 64)
    (hP : u / 256 < 256) (b i : Nat) (hb : b < 32) (hi : i < 8) :
    ((orBit M (nv out) (nv u >>> 8)).read (nv (out + b))).getLsbD i =
      ((M.read (nv (out + b))).getLsbD i || decide (b * 8 + i = u / 256)) := by
  have p1 : (nv u >>> 8).toNat = u / 256 := by
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hu, Nat.shiftRight_eq_div_pow]
  have p2 : (nv u >>> 8 >>> 3).toNat = u / 256 / 8 := by
    rw [BitVec.toNat_ushiftRight, p1, Nat.shiftRight_eq_div_pow]
  rw [orBit_read]
  have cond : (nv (out + b) = nv out + (nv u >>> 8 >>> 3)) ↔ b = u / 256 / 8 := by
    rw [ofNat_add_val, p2]
    constructor
    · intro hh
      have := congrArg BitVec.toNat hh
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
      omega
    · intro hh; rw [hh]
  by_cases hc : b = u / 256 / 8
  · rw [if_pos (cond.2 hc), BitVec.getLsbD_or, p1, shl1_bit _ (Nat.mod_lt _ (by decide)) i hi]
    congr 1
    apply decide_eq_decide.2
    omega
  · rw [if_neg (mt cond.1 hc)]
    have : ¬ (b * 8 + i = u / 256) := by omega
    simp [this]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem loop_facts : ∀ (n : Nat) (M : Mem) (x : Nat), Keep e a M → a.desc ≤ x →
    x + 32 * n ≤ a.desc + (descriptorAt m a.desc).size →
    (∀ k < n, u64At m (x + 32 * k + 24) / 256 < 256) →
    Good (nv a.out) (nv x) M n ∧ Keep e a (loopMem M (nv a.out) (nv x) n) ∧
    accLoop (nv a.out) (nv x) M n = accP m a.out x n ∧
    ∀ b i, b < 32 → i < 8 →
      ((loopMem M (nv a.out) (nv x) n).read (nv (a.out + b))).getLsbD i =
        ((M.read (nv (a.out + b))).getLsbD i || decide (b * 8 + i ∈ pos m x n)) := by
  intro n
  induction n with
  | zero =>
    intro M x hk _ _ _
    exact ⟨trivial, hk, rfl, fun b i _ _ => by simp [loopMem, pos]⟩
  | succ n ih =>
    intro M x hk lo hi hP
    have l := h.layout.1
    have of := h.outFits
    have f0 : M.readSize .q (nv x + 0x18) = nv (u64At m (x + 24)) := by
      rw [ofNat_add_lit]; exact h.rd_desc hk (x + 0x18) (by omega) (by omega)
    have hu := u64At_lt m (x + 24)
    have hP0 := hP 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hP0
    have p1 : (nv (u64At m (x + 24)) >>> 8).toNat = u64At m (x + 24) / 256 := by
      rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hu, Nat.shiftRight_eq_div_pow]
    have p2 : (nv (u64At m (x + 24)) >>> 8 >>> 3).toNat = u64At m (x + 24) / 256 / 8 := by
      rw [BitVec.toNat_ushiftRight, p1, Nat.shiftRight_eq_div_pow]
    have hp3 : (nv (u64At m (x + 24)) >>> 8 >>> 3).toNat < 32 := by rw [p2]; omega
    have hk' : Keep e a (orBit M (nv a.out) (nv (u64At m (x + 24)) >>> 8)) := h.keep_orBit hk _ hp3
    have e1 : nv x + 0x20 = nv (x + 32) := ofNat_add_lit x 32
    have ih' := ih (orBit M (nv a.out) (nv (u64At m (x + 24)) >>> 8)) (x + 32) hk' (by omega) (by omega)
      (fun k hk2 => by
        have := hP (k + 1) (by omega)
        rwa [show x + 32 * (k + 1) + 24 = x + 32 + 32 * k + 24 by omega] at this)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (M.readSize .q (nv x + 0x18) >>> 8 >>> 3).toNat < 32 ∧
        Good (nv a.out) (nv x + 0x20) (orBit M (nv a.out) (M.readSize .q (nv x + 0x18) >>> 8)) n
      rw [f0, e1]
      exact ⟨hp3, ih'.1⟩
    · show Keep e a (loopMem (orBit M (nv a.out) (M.readSize .q (nv x + 0x18) >>> 8)) (nv a.out) (nv x + 0x20) n)
      rw [f0, e1]
      exact ih'.2.1
    · show accLoop (nv a.out) (nv x) M (n + 1) = accP m a.out x (n + 1)
      simp only [accLoop, accP]
      rw [f0, e1, ih'.2.2.1]
    · intro b i hb hi'
      show ((loopMem (orBit M (nv a.out) (M.readSize .q (nv x + 0x18) >>> 8)) (nv a.out) (nv x + 0x20) n).read
          (nv (a.out + b))).getLsbD i = _
      rw [f0, e1, ih'.2.2.2 b i hb hi', orBit_bit M a.out of _ hu hP0 b i hb hi']
      simp only [pos, List.mem_cons]
      by_cases h1 : b * 8 + i = u64At m (x + 24) / 256 <;>
        by_cases h2 : b * 8 + i ∈ pos m (x + 32) n <;> simp [h1, h2]

end Setup

end Ssz.X86_64.ssz_active_fields_word
