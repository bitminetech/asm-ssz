import SszProofs.X86_64.ssz_decode_value.PathEV7

/-! Group (e) on x86-64, assembled: the dispatch `J1342` (label 50, offset 1360).

- `PathEV SB`: `PathE SB` with `RegionOffStack` next to `Setup` (as `PathCV`, `PathDV` of PathsP.lean).
- `path_ev`: `e_head`, then `e_fixed` (the element has a fixed size) or `ev_var` (vector and list branches,
  ending in `J67`). The dispatch uses `J67` (label 67 with the nested
  element loop, group `PathEN`), which may use `RegionOffStack`, `IH` and `J1967`.
- `path_e`: `PathE stepBound` from `path_ev` and the fact that every `Setup` meets `RegionOffStack`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/- `e_fixed` of PathE15 with the budget `n ≤ 135` (the 128 of `J1342` plus the 7 steps of `e_head`): the
same proof. -/
set_option maxHeartbeats 8000000 in
theorem e_fixed7 (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a)
    {s0 : Cpu} {n r b : Nat} {stp : DState} (g : Gd e m a s0 n 1390 stp) (hn : n ≤ 135)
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

/-- (e) with `RegionOffStack`. -/
def PathEV (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → RegionOffStack e m a → IH SB m a → J1967 SB e m a → J1342 SB e m a

/-- Label 67 with its nested element loop, as a hypothesis of `path_ev`. -/
def PathE67 (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → RegionOffStack e m a → IH SB m a → J1967 SB e m a → J67 SB e m a

set_option maxHeartbeats 16000000 in
theorem path_ev (h67 : PathE67 stepBound) : PathEV stepBound := by
  intro e m a h rs ih j1967 u n r b stp hr hn hc pc hP hk1 hk2 hk3 r14 r15 rbp cur
  have g : Gd e m a u n 1360 stp := ⟨hr, hc, cur, pc⟩
  have hs := pe_seq h.entry hP hk1 hk2 hk3
  have hel := pe_elem h.entry hs
  have hpw := pe_walk hP hk1 hk2 hk3
  have hSB := stepBound_big m a
  obtain ⟨c1, c2⟩ := h.e_head g rs hel
  by_cases hz : (el m a).sszSize = 0
  · obtain ⟨s, g', H⟩ := c1 hz
    exact h.ev_var hSB rs j1967 (h67 e m a h rs ih j1967) g' (by omega) hP hs hz
      (by rw [H.regs _ (by decide) (by decide)]; exact r14)
      (by rw [H.regs _ (by decide) (by decide)]; exact r15)
      (by rw [H.regs _ (by decide) (by decide)]; exact rbp) H.l48 hpw
  · obtain ⟨s, g', H⟩ := c2 hz
    exact h.e_fixed7 rs ih j1967 g' (by omega) hP hs hel
      (by rw [H.regs _ (by decide) (by decide)]; exact r14)
      (by rw [H.regs _ (by decide) (by decide)]; exact r15)
      (by rw [H.regs _ (by decide) (by decide)]; exact rbp) H.rcx hz H.l48 hpw

/-- **Group (e)**: `PathE stepBound`, from label 67 (`PathE67`) and `RegionOffStack` for every
`Setup`. -/
theorem path_e (h67 : PathE67 stepBound)
    (hV : ∀ e m a, Setup e m a → RegionOffStack e m a) : PathE stepBound :=
  fun e m a h ih j1967 => path_ev h67 e m a h (hV e m a h) ih j1967

end Ssz.X86_64.ssz_decode_value
