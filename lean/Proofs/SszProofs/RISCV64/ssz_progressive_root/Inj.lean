import SszProofs.RISCV64.ssz_progressive_root.Zero

/-! `ssz_progressive_root`: a u64 word that keeps its value keeps its bytes. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Ssz.Layout
open Crypto.Baseline (Memory)

theorem readLE_inj {m m' : Memory} : ∀ (w a : Nat), readLE m' a w = readLE m a w → SameBytes m m' a w
  | 0, _, _ => fun i hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, a, h => by
    intro i hi
    simp only [readLE] at h
    have b1 : (byteAt m' a).toNat < 256 := (m' (addr a)).isLt
    have b2 : (byteAt m a).toNat < 256 := (m (addr a)).isLt
    have hb : (byteAt m' a).toNat = (byteAt m a).toNat := by omega
    have hr : readLE m' (a + 1) w = readLE m (a + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact BitVec.eq_of_toNat_eq hb
    | succ i =>
      have := readLE_inj w (a + 1) hr i (by omega)
      rwa [show a + 1 + i = a + (i + 1) by omega] at this

theorem sameBytes_of_u64At_eq {m m' : Memory} {a : Nat} (h : u64At m' a = u64At m a) : SameBytes m m' a 8 :=
  readLE_inj 8 a h

end Ssz.RISCV64.ssz_progressive_root
