import SszProofs.X86_64.ssz_progressive_root.PubTwo

/-! The three local parts before the second loop (head, first loop, store into the frame) with their
exact access lists, and the numbers they depend on (`pre_ap`), and the same for the case with no data
(`pre_none`). The level bytes at 0x7a are the entry bytes. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem atC_level {u : Cpu} (c : AtC e m a u) (i : Nat) (hi : i < 80) :
    u.mem.read (addr (a.level + i)) = m (addr (a.level + i)) := by
  have w := h.within_lvl i hi
  have of : a.level + 96 ≤ 2 ^ 64 := h.levelFits
  have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine c.off _ (h.level_not_stack _ w) ?_
  intro wo
  unfold Apart levelSize at ol
  unfold Within at wo
  rw [toNat_ofNat_lt (by omega)] at wo
  omega

/-- Head, first loop and store, for the case with data (`lo < count`). -/
theorem pre_ap (hlt : lo0 m a < cnt m a) :
    ∃ tr₀ u tr₁ f tr₂ g k m' k0, AP e m a N e.cpu u tr₀ 21 (headAcc e a) ∧ AP e m a N u f tr₁ k [] ∧
      AP e m a N f g tr₂ 2 (slotAcc e) ∧
      k = sLen (cnt m a) (cnt m a - lo0 m a) (lo0 m a) (d0 m a) ∧
      spineLast (cnt m a) (lo0 m a) (d0 m a) = (spineLo m', 2 * m') ∧
      d0 m a = 2 * k0 ∧ k0 ≤ m' ∧ m' ≤ 32 ∧ spineLo m' < cnt m a ∧
      LS e m a g 0x7a (spineLo m') (2 * m') zeroNode ∧
      (∀ i, i < 80 → g.mem.read (addr (a.level + i)) = m (addr (a.level + i))) := by
  have hcn : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨tr0, u, p0, c, br⟩ := h.head
  rcases br with ⟨hlt0, rip⟩ | ⟨hle, rip⟩
  · obtain ⟨k0, hk32, hdk, hlok⟩ := (h.entry.2.2.2.2.2.2.2.1 : SpineStart (lo0 m a) (d0 m a))
    obtain ⟨tr1, f, k1, hk1, hsl1, p1, b1, mem1, hax, hcx, rip1⟩ := h.search_loop (cnt m a - lo0 m a) (lo0 m a) (d0 m a) k0 u
      (Nat.le_refl _) ⟨hdk, hlok, hlt0⟩ c.base rip c.rax c.rcx
    obtain ⟨m', hkm, hm32, hsl, hlt', hle'⟩ := spineLast_spec (cnt m a) hcn (cnt m a - lo0 m a) (lo0 m a) (d0 m a) k0
      (Nat.le_refl _) ⟨hdk, hlok, hlt0⟩
    rw [hsl] at hax hcx
    obtain ⟨tr2, g, p2, cg, lvk⟩ := h.slot71 b1 rip1 hax hcx
    exact ⟨tr0, u, tr1, f, tr2, g, k1, m', k0, p0, p1, p2, hsl1, hsl, hdk, hkm, hm32, hlt', cg,
      fun i hi => by rw [lvk i hi, mem1]; exact h.atC_level c i hi⟩
  · omega

end Setup

end Ssz.X86_64.ssz_progressive_root
