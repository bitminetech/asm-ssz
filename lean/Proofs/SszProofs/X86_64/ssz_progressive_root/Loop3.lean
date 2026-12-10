import SszProofs.X86_64.ssz_progressive_root.Loop2

/-! The second loop of `ssz_progressive_root` (0x7a to 0xc6) against `spineFold`: from the last level with
data `mm` down to the first level `k`, one turn (two calls and the depth test) and one step down each. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem fold_loop (T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat) (hS : ProgSubOk m a N T bS sbS)
    {k : Nat} (hk : d0 m a = 2 * k) :
    ∀ n mm lo' d' acc u, mm - k = n → k ≤ mm → mm ≤ 32 → d' = 2 * mm → lo' = spineLo mm → lo' < cnt m a →
      LS e m a u 0x7a lo' d' acc →
      ∃ tr f n', n' ≤ (n + 1) * (24 + T + (38 + Crypto.X86_64.callSteps 64)) ∧ SPiece e m a N u f tr n' ∧
        LS e m a f 0xc6 (spineLo k) (2 * k) (spineFold (leafF m a) (cnt m a) (d0 m a) lo' d' acc) := by
  intro n
  induction n with
  | zero =>
    intro mm lo' d' acc u hn hkm hm32 hd hlo hlt c
    have hmk : mm = k := by omega
    subst hmk
    obtain ⟨tr1, g, n1, hn1, p1, c1⟩ := h.turn c ⟨mm, hm32, hd, hlo⟩ hlt T bS sbS hS
    obtain ⟨tr2, w, p2, e2, _, _⟩ := h.test c1 (by omega)
    have cw := e2 (by omega)
    refine ⟨_, w, n1 + 3, by omega, p1.append p2.piece, ?_⟩
    have : spineFold (leafF m a) (cnt m a) (d0 m a) lo' d' acc =
        hashPair (subtreeWith (leafF m a) (cnt m a) lo' d') acc := by
      rw [spineFold, if_pos (by omega)]
    rw [this, ← hlo, ← hd]; exact cw
  | succ n ihn =>
    intro mm lo' d' acc u hn hkm hm32 hd hlo hlt c
    obtain ⟨j, rfl⟩ : ∃ j, mm = j + 1 := ⟨mm - 1, by omega⟩
    subst hd hlo
    have hsl := spineLo_succ j
    have h4 : 0 < 4 ^ j := Nat.pow_pos (by omega)
    have hp2 : 2 ^ (2 * (j + 1) - 2) = 4 ^ j := by
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, two_pow_two_mul]
    have hlo'' : spineLo (j + 1) - 2 ^ (2 * (j + 1) - 2) = spineLo j := by rw [hp2]; omega
    have hlt'' : spineLo j < cnt m a := by omega
    have hdgt : ¬(2 * (j + 1) ≤ d0 m a) := by omega
    have hc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    obtain ⟨tr1, g, n1, hn1, p1, c1⟩ := h.turn c ⟨j + 1, hm32, rfl, rfl⟩ hlt T bS sbS hS
    obtain ⟨tr2, w, p2, _, e3, rcx, -⟩ := h.test c1 (by omega)
    have cw := e3 (by omega)
    obtain ⟨tr3, x, p3, cx, -⟩ := h.up cw rcx (by omega) (by omega) (by rw [hp2]; omega) (by omega)
    rw [hlo'', show 2 * (j + 1) - 2 = 2 * j by omega] at cx
    obtain ⟨tr4, f, n4, hn4, p4, c4⟩ := ihn j (spineLo j) (2 * j) _ x (by omega) (by omega) (by omega) rfl rfl hlt'' cx
    refine ⟨_, f, n1 + 3 + 6 + n4, ?_, ((p1.append p2.piece).append p3.piece).append p4, ?_⟩
    · have : (n + 1 + 1) * (24 + T + (38 + Crypto.X86_64.callSteps 64)) =
          (n + 1) * (24 + T + (38 + Crypto.X86_64.callSteps 64)) + (24 + T + (38 + Crypto.X86_64.callSteps 64)) := by ring
      omega
    · have e1 : spineFold (leafF m a) (cnt m a) (d0 m a) (spineLo (j + 1)) (2 * (j + 1)) acc =
          spineFold (leafF m a) (cnt m a) (d0 m a) (spineLo j) (2 * j)
            (hashPair (subtreeWith (leafF m a) (cnt m a) (spineLo (j + 1)) (2 * (j + 1))) acc) := by
        rw [spineFold, if_neg hdgt, hlo'', show 2 * (j + 1) - 2 = 2 * j by omega]
      rw [e1]; exact c4

end Setup

end Ssz.X86_64.ssz_progressive_root
