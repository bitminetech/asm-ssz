import SszProofs.X86_64.ssz_decode_value.PathEV6

/-! Group (e) on x86-64, the vector and list branches assembled (`J1619`): from the state at
1619 (the element has variable size) to `Fin`.

`Setup.ev_var`: a vector (`e_vecF`) or a list (`ev_kind`, `e_list`): each refusal block with the
walk's refusal (`varTable`, `checkOffsets`), the scope 0 list (label 55), or the offset check loop
(`ev_loop65`, which ends in `J67`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

theorem ev_el_0 {m : Bytes} {a : Args} {r b : Nat} {stp : DState} (hes : (el m a).sszSize = 0)
    (hl : (nd m a).kind ≠ kindVector) (h0 : scope m a = 0) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)) := by
  unfold decElems; dsimp only
  rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes), if_pos ⟨hl, h0⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
theorem ev_var {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (rs : RegionOffStack e m a)
    (j1967 : J1967 SB e m a) (h67 : J67 SB e m a) {s0 : Cpu} {n r b : Nat} {stp : DState}
    (g : Gd e m a s0 n 1619 stp) (hn : n ≤ 135)
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) (hes : (el m a).sszSize = 0)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b) (rbp : s0.regs.get .rbp = nv (scope m a))
    (w48 : lw e s0 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (hpw : peWalk m a r b stp) :
    Fin SB e m a := by
  obtain ⟨hk1, hk2, hk3⟩ := pe_kinds hs
  have hsp : stp.pos = pos m a := pe_pos hP
  have hsc := sc_lt m a
  have hlen := nd_length_lt m a
  have hend : endAddr m a ≤ 2 ^ 56 := (enc_fit h.entry).2
  have hpe : pos m a ≤ endAddr m a := (enc_fit h.entry).1
  by_cases hv : (nd m a).kind = kindVector
  · have hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0) := fun hh => hh.1 hv
    obtain ⟨c1, c2, c3, c4⟩ := h.e_vecF g rs hv rbp hsp
    by_cases hA : scope m a / 4 < (nd m a).length
    · obtain ⟨s', g'⟩ := c1 hA
      have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.SCOPE_TOO_SMALL := by
        unfold varTable; rw [if_pos hv, if_pos (by omega)]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.SCOPE_TOO_SMALL) (by decide) (by decide) i2091_l i2096_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes hne vt)
    by_cases hB : endAddr m a - stp.pos < 4 * (nd m a).length
    · obtain ⟨s', g'⟩ := c2 hA hB
      have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.TRUNCATED := by
        unfold varTable; rw [if_pos hv, if_neg (by omega), if_pos (by omega)]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.TRUNCATED) (by decide) (by decide) i2035_l i2040_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes hne vt)
    by_cases hC : u32At m stp.pos = 4 * (nd m a).length
    · obtain ⟨s', g', V⟩ := c4 hA hB hC
      obtain ⟨s'', L⟩ := h.ev_e64 g' V r14 r15 rbp w48
      have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .ok (nd m a).length := by
        unfold varTable; rw [if_pos hv, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact h.ev_loop65 hSB h67 hP hk1 hk2 hk3 hes hne vt (by omega) hpw (n0 := n + 21) (by omega)
        (nd m a).length s'' (n + 19 + 2) 0 (by omega) L (by omega) rfl
    · obtain ⟨s', g'⟩ := c3 hA hB hC
      have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.FIRST_OFFSET := by
        unfold varTable; rw [if_pos hv, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.FIRST_OFFSET) (by decide) (by decide) i2098_l i2103_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes hne vt)
  · -- a list
    obtain ⟨sk, gk, hreg, hmem⟩ := h.ev_kind g hv
    have r14k : sk.regs.get .r14 = nv r := by rw [hreg _ (by decide)]; exact r14
    have r15k : sk.regs.get .r15 = nv b := by rw [hreg _ (by decide)]; exact r15
    have rbpk : sk.regs.get .rbp = nv (scope m a) := by rw [hreg _ (by decide)]; exact rbp
    have w48k : lw e sk 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by unfold lw; rw [hmem]; exact w48
    have hnz : ∀ k, 4 ≤ k → k ≤ scope m a → ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0) :=
      fun k h4 hks hh => by have := hh.2; omega
    rcases h.e_list gk rs rbpk hsp with ⟨hz, s', g', hr⟩ | ⟨hz, hl4, s', g'⟩ | ⟨h4, hle, s', g'⟩ |
      ⟨h4, hle, hlt, s', g'⟩ | ⟨h4, hle, h4o, hm, s', g'⟩ | ⟨h4, hle, h4o, hm, hsco, s', g'⟩ |
      ⟨h4, hle, h4o, hm, hos, hlim, s', g'⟩ | ⟨h4, hle, h4o, hm, hos, hol, hle2, s', g'⟩ |
      ⟨h4, hle, h4o, hm, hos, hol, hle2, s', g', V⟩
    · exact h.e55 (SB := SB) hSB rs j1967 g' (by omega) hP (by rw [hr]; exact r14k) (by rw [hr]; exact r15k)
        (ev_el_0 hes hv hz) hpw
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.SCOPE_TOO_SMALL := by
        unfold varTable; rw [if_neg hv, if_pos hl4]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.SCOPE_TOO_SMALL) (by decide) (by decide) i2091_l i2096_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (fun hh => hz hh.2) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.TRUNCATED := by
        unfold varTable; rw [if_neg hv, if_neg (by omega), if_pos (by omega)]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.TRUNCATED) (by decide) (by decide) i2035_l i2040_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.OFFSET_BELOW_TABLE := by
        unfold varTable; simp only; rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_pos hlt]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.OFFSET_BELOW_TABLE) (by decide) (by decide) i2105_l i2110_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.OFFSET_UNALIGNED := by
        unfold varTable; simp only; rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hm]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.OFFSET_UNALIGNED) (by decide) (by decide) i2112_l i2117_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.OFFSET_PAST_SCOPE := by
        unfold varTable; simp only
        rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hsco]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.OFFSET_PAST_SCOPE) (by decide) (by decide) i2119_l i2124_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.LIMIT := by
        unfold varTable; simp only
        rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos hlim]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.LIMIT) (by decide) (by decide) i2056_l i2061_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error Ssz.Status.TRUNCATED := by
        unfold varTable; simp only
        rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos hle2]
      exact h.refuse_at (SB := SB) g' (c := Ssz.Status.TRUNCATED) (by decide) (by decide) i2035_l i2040_l
        (by rw [offset_eq]; rfl) (by omega) (ev_walk_tab hpw hes (hnz 4 (by omega) (by omega)) vt)
    · have vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .ok (u32At m stp.pos / 4) := by
        unfold varTable; simp only
        rw [if_neg hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
      obtain ⟨s'', L⟩ := h.ev_e64 g' V r14k r15k rbpk w48k
      exact h.ev_loop65 hSB h67 hP hk1 hk2 hk3 hes (hnz 4 (by omega) (by omega)) vt (by omega) hpw (n0 := n + 28)
        (by omega) (u32At m stp.pos / 4) s'' (n + 3 + 23 + 2) 0 (by omega) L (by omega) rfl

end Setup

end Ssz.X86_64.ssz_decode_value
