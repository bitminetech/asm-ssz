import SszProofs.X86_64.ssz_decode_value.PathE14

/-! Group (e) on x86-64: label 50 with a fixed size element, assembled (`Setup.e_fixed`): from
the state at 1390 to `Fin`: scope 0 (label 55), the two refusals, or the entries (loop 52). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)

/-- The step budget of a loop of fewer than `2^64` entries of at most `X + 21` steps each. -/
theorem loop_budget (m : Bytes) (a : Args) {c n : Nat} (hc : c < 2 ^ 64) (hn : n ≤ 1024) :
    n + c * (2 ^ (72 * rank m a) + 21) + 2 + 32 + 14 ≤ stepBound m a := by
  have hSB := stepBound_ge m a
  have hK1 : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have h1 : c * (2 ^ (72 * rank m a) + 21) ≤ 2 ^ 64 * (2 ^ (72 * rank m a) + 21) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hc)
  rw [Nat.mul_add] at h1 ⊢
  generalize 2 ^ (72 * rank m a) = X at *
  have e62 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by decide
  rw [e62] at h1
  rw [e72] at hSB
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem e_fixed (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a)
    {s0 : Cpu} {n r b : Nat} {stp : DState} (g : Gd e m a s0 n 1390 stp) (hn : n ≤ 128)
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) (hel : (nd m a).element < (D m a).nodesCount)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b) (rbp : s0.regs.get .rbp = nv (scope m a))
    (rcx : s0.regs.get .rcx = nv (el m a).sszSize) (hne : (el m a).sszSize ≠ 0)
    (l48 : lw e s0 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (hpw : peWalk m a r b stp) :
    Fin stepBound e m a := by
  obtain ⟨c0, c1, c2, c3⟩ := h.e_chk g rbp rcx hne
  have hSB := stepBound_big m a
  by_cases h0 : scope m a = 0
  · obtain ⟨s, g', rg, mm⟩ := c0 h0
    exact h.e55 (SB := stepBound) hSB rs j1967 g' (by omega) hP (by rw [rg]; exact r14) (by rw [rg]; exact r15)
      (el_55 hne h0) hpw
  by_cases hdv : scope m a % (el m a).sszSize = 0
  swap
  · obtain ⟨s, g'⟩ := c1 h0 hdv
    exact h.refuse_at (SB := stepBound) g' (c := Ssz.Status.SCOPE_UNDIVIDED) (by decide) (by decide) i2084_l i2089_l
      (by rw [offset_eq]; rfl) (by omega) (walk_err_of_el hpw (el_209 hne h0 hdv))
  by_cases hl : (nd m a).length < cnt m a
  · obtain ⟨s, g'⟩ := c2 h0 hdv hl
    exact h.refuse_at (SB := stepBound) g' (c := Ssz.Status.LIMIT) (by decide) (by decide) i2056_l i2061_l
      (by rw [offset_eq]; rfl) (by omega) (walk_err_of_el hpw (el_205 hne h0 hdv hl))
  have hlen : cnt m a ≤ (nd m a).length := Nat.le_of_not_lt hl
  obtain ⟨s1, g1, rax, rcx1, regs1, mem1⟩ := c3 h0 hdv hl
  have hcnt : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  have l48' : lw e s1 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    show s1.mem.readSize .q _ = _; rw [mem1]; exact l48
  obtain ⟨s2, k, hk, g2, r15', w48, w50, w58, regs2⟩ := h.e_fixC g1 rs hP hel
    (by rw [regs1 _ (by decide) (by decide) (by decide)]; exact r14)
    (by rw [regs1 _ (by decide) (by decide) (by decide)]; exact r15) rax l48' hcnt
    (fun hw => hW_fixed h.entry hw hs hne h0 hdv hlen hpw)
  have L : L52 e m a s2 (n + 9 + k) r b stp 0 (stF m a r b stp) :=
    ⟨g2.cast (by omega) rfl, r15', w48, by rw [Nat.sub_zero]; exact w50, by rw [Nat.zero_mul, Nat.add_zero]; exact w58,
      Nat.zero_le _, rfl⟩
  exact h.loop52 (2 ^ (72 * rank m a)) (fun m' a' hlt => stepBound_child hlt) rs ih j1967 hP hs hel hne h0 hdv hlen hpw (cnt m a) s2 (n + 9 + k) 0 (stF m a r b stp)
    (by omega) L (loop_budget m a hcnt (by omega))

end Setup

end Ssz.X86_64.ssz_decode_value
