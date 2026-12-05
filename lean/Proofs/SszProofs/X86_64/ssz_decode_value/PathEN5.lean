import SszProofs.X86_64.ssz_decode_value.PathEN4
import SszProofs.X86_64.ssz_decode_value.PathEV8

/-! Group (e) on x86-64: label 67 with its nested element loop, `j67 : PathE67 stepBound`.

`Setup.j67`: from the state at 1842 (`J67`): the prologue (`n67`), then the loop (`n_loop`) with
`2^(72 * rank)` as the step bound of every child. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)

set_option maxRecDepth 100000

theorem Setup.j67 {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) (rs : RegionOffStack e m a)
    (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a) : J67 stepBound e m a := by
  intro u n r b stp count R hc hn co rip hP k1 k2 k3 hes hne htab hchk r14 r15 rbp rsi r8 l48 l50 cur
  have hpp : stp.pos = pos m a := pe_pos hP
  have hs := pe_seq h.entry hP k1 k2 k3
  have htab' : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count := by rw [← hpp]; exact htab
  have hchk' : checkOffsets m (pos m a) (scope m a) count = .ok () := by rw [← hpp]; exact hchk
  obtain ⟨hfit, hfsc⟩ := en_tab_fit htab'
  have F : NestF m a r b stp count :=
    ⟨hP, pe_walk hP k1 k2 k3, hs, hes, hne, htab', hchk', hfit, hfsc⟩
  have g : Gd e m a u n 1842 stp := ⟨R, co, cur, rip⟩
  obtain ⟨v, k, hk, I⟩ := h.n67 rs g F hc r14 r15 rbp rsi r8 l48 l50
  exact h.n_loop (2 ^ (72 * rank m a)) (fun m' a' hlt => stepBound_child hlt) rs ih j1967 F count v (n + k) 0 _
    (by omega) I (nest_budget m a hc (Nat.le_refl _) (by omega))

theorem j67 : PathE67 stepBound := fun e m a h rs ih j1967 => h.j67 rs ih j1967

end Ssz.X86_64.ssz_decode_value
