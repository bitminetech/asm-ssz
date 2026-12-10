import SszProofs.RISCV64.ssz_progressive_root.Mem

/-! `ssz_progressive_root`: the first loop (offsets 0x6c4 to 0x6de) tied to `spineLast`:
`searchLoop` runs from the loop head `AtS` to the exit `AtE` at 0x6e0, with the final range
`spineLast count lo d`. Also the entry into the loop from the `lo < count` test. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (SearchInv SearchGo spineLast spineLo)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

theorem add_ofN {x y : Nat} (h : x + y < 2 ^ 64) : (ofN x + ofN y : Addr) = ofN (x + y) := by
  rw [BitVec.ofNat_add]

theorem sub_ofN {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : (ofN x - ofN y : Addr) = ofN (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_of hx, toNat_of (by omega), toNat_of (by omega)]
  omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The view of the first loop. -/
def vS (e : Env) (m : Bytes) (a : Args) (lo d : Nat) : Regs :=
  regsOf (cv e m a ++ [(5, ofN (cnt m a)), (19, ofN lo), (20, ofN d)])

theorem vS_holds {u : CPU} (h : Regs8 e m a u) {x y : Nat} (h5 : u.reg 5 = ofN (cnt m a)) (hx : u.reg 19 = ofN x)
    (hy : u.reg 20 = ofN y) :
    ∀ p ∈ cv e m a ++ [(5, ofN (cnt m a)), (19, ofN x), (20, ofN y)], p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact cv_holds h p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, h5⟩
    · exact ⟨by dsimp only; omega, hx⟩
    · exact ⟨by dsimp only; omega, hy⟩

/-- The first loop head (offset 0x6c4): range `(lo, d)` of spine level `k`. -/
structure AtS (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d k : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x6c4
  regs : Regs8 e m a u
  s3 : u.reg 19 = ofN lo
  s4 : u.reg 20 = ofN d
  t0 : u.reg 5 = ofN (cnt m a)
  mem : MemOk b e m a u.mem
  inv : SearchInv (cnt m a) lo d k

/-- The first loop exit (offset 0x6e0): the last spine level with data. -/
structure AtE (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d k : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x6e0
  regs : Regs8 e m a u
  s3 : u.reg 19 = ofN lo
  s4 : u.reg 20 = ofN d
  mem : MemOk b e m a u.mem
  inv : SearchInv (cnt m a) lo d k
  last : ¬ SearchGo (cnt m a) lo d

theorem hf' : ∀ {b : Nat} {e : Env} {m : Bytes} {a : Args} (ad : Addr) (k : Nat), Q b e m a (.fetch ad k) :=
  fun ad k => Footprint.ok_fetch ad k

theorem e64 : (0x40 : Addr) = ofN 64 := rfl

theorem cnt_lt (ent : entry m a) (adm : Adm b e m a) : cnt m a < 2 ^ 64 := (facts ent adm).cntLt

set_option maxHeartbeats 1600000 in
/-- One turn of the loop. -/
theorem searchIter (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU}
    (hi : SearchInv (cnt m a) lo d k) (hg : SearchGo (cnt m a) lo d) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6c4 [] (vS e m a (lo + 2 ^ d) (d + 2)) A 9 := by
  have cl := cnt_lt ent adm
  obtain ⟨hd, hc2⟩ := hg
  have hd2 : d % 2 = 0 := by obtain ⟨h1, -, -⟩ := hi; omega
  have hp := Nat.two_pow_pos d
  have hp64 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hd
  have hlo : lo < cnt m a := hi.2.2
  have hsub : (ofN (cnt m a) - ofN lo : Addr) = ofN (cnt m a - lo) := sub_ofN (by omega) cl
  have B0 : RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6c4 [] (vS e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (liR at_44 (by imgP) (by decide) (by decide) (by decide)))
  have B2 := B1.trans (q1 hf' (brF at_48 (by imgP) (by decide) rfl rfl (c := .geu) (vx := ofN d) (vy := ofN 64)
    (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega))))
  have B3 := B2.trans (q1 hf' (subR at_4c (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have B4 := B3.trans (q1 hf' (liR at_50 (by imgP) (by decide) (by decide) (by decide)))
  have B5 := B4.trans (q1 hf' (aluR at_52 (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have s1 : Alu.eval .sll (1 : Addr) (ofN d) = ofN (2 ^ d) := sll_one hd
  have B6 := B5.trans (q1 hf' (brF at_56 (by imgP) (by decide) rfl rfl (c := .geu) (vx := Alu.eval .sll (1 : Addr) (ofN d))
    (vy := ofN (cnt m a) - ofN lo)
    (by rw [s1, hsub, tk_geu hp64 (by omega)]; exact decide_eq_false (by omega))))
  have B7 := B6.trans (q1 hf' (addR at_5a (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have B8 := B7.trans (q1 hf' (addiR at_5c (by imgP) (by decide) (by decide) (by decide) rfl))
  have B9 := B8.trans (q1 hf' (jumpR (T := 0x6c4) at_5e (by imgP) (by decide) (by decide)))
  refine ⟨_, RQ.weaken B9 ?_⟩
  have e19 : (ofN lo + Alu.eval .sll (1 : Addr) (ofN d) : Addr) = ofN (lo + 2 ^ d) := by
    rw [s1, add_ofN (by omega)]
  have e20 : (ofN d + 2 : Addr) = ofN (d + 2) := by
    rw [show (2 : Addr) = ofN 2 from rfl, add_ofN (by omega)]
  unfold vS cv
  rw [e19, e20]
  wkr



theorem d_le (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} (hi : SearchInv (cnt m a) lo d k) : d ≤ 64 := by
  have := Ssz.Reference.level_le_32 (cnt_lt ent adm) (show spineLo k < cnt m a by rw [← hi.2.1]; exact hi.2.2)
  have := hi.1; omega

set_option maxHeartbeats 1600000 in
/-- The two exits of the loop, as one run to 0x6e0. -/
theorem searchStopRun (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU}
    (hi : SearchInv (cnt m a) lo d k) (hng : ¬ SearchGo (cnt m a) lo d) :
    ∃ A n, n ≤ 6 ∧ RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6e0 [] (vS e m a lo d) A n := by
  have cl := cnt_lt ent adm
  have hd64 := d_le ent adm hi
  have hlo : lo < cnt m a := hi.2.2
  have B0 : RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) 0x6c4 [] (vS e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (liR at_44 (by imgP) (by decide) (by decide) (by decide)))
  by_cases h64 : d < 64
  · have hc2 : cnt m a - lo ≤ 2 ^ d := by
      unfold SearchGo at hng; omega
    have hsub : (ofN (cnt m a) - ofN lo : Addr) = ofN (cnt m a - lo) := sub_ofN (by omega) cl
    have hp64 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h64
    have B2 := B1.trans (q1 hf' (brF at_48 (by imgP) (by decide) rfl rfl (c := .geu) (vx := ofN d) (vy := ofN 64)
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega))))
    have B3 := B2.trans (q1 hf' (subR at_4c (by imgP) (by decide) (by decide) (by decide) rfl rfl))
    have B4 := B3.trans (q1 hf' (liR at_50 (by imgP) (by decide) (by decide) (by decide)))
    have B5 := B4.trans (q1 hf' (aluR at_52 (by imgP) (by decide) (by decide) (by decide) rfl rfl))
    have s1 : Alu.eval .sll (1 : Addr) (ofN d) = ofN (2 ^ d) := sll_one h64
    have B6 := B5.trans (q1 hf' (brT at_56 (by imgP) (by decide) rfl rfl (c := .geu)
      (vx := Alu.eval .sll (1 : Addr) (ofN d)) (vy := ofN (cnt m a) - ofN lo) (T := 0x6e0)
      (by rw [s1, hsub, tk_geu hp64 (by omega)]; exact decide_eq_true hc2) (by decide)))
    refine ⟨_, _, ?_, RQ.weaken B6 ?_⟩
    · omega
    · unfold vS cv; wkr
  · have B2 := B1.trans (q1 hf' (brT at_48 (by imgP) (by decide) rfl rfl (c := .geu) (vx := ofN d) (vy := ofN 64)
      (T := 0x6e0) (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true (by omega)) (by decide)))
    refine ⟨_, _, ?_, RQ.weaken B2 ?_⟩
    · omega
    · unfold vS cv; wkr

/-- A run of the loop from `AtS` to a pc with the same view. -/
theorem runS (adm : Adm b e m a) {lo d k lo' d' N' : Nat} {A : List Access} {n : Nat} {u : CPU}
    (h : AtS b e m a lo d k u)
    (R : RQ Tr e.base u (Q b e m a) 0x6c4 [] (vS e m a lo d) N' [] (vS e m a lo' d') A n) :
    ∃ v, Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ v.pc = e.base + ofN N' ∧ Regs8 e m a v ∧
      v.reg 5 = ofN (cnt m a) ∧ v.reg 19 = ofN lo' ∧ v.reg 20 = ofN d' ∧ v.mem = u.mem := by
  have st0 : St Tr e.base u 0x6c4 [] (vS e m a lo d) u := stOf h.pc (vS_holds h.regs h.t0 h.s3 h.s4)
  obtain ⟨v, g, stv⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  refine ⟨v, Seg.lift h.mem.auth g, stv.pc, Regs8.ofSt (l := [(5, ofN (cnt m a)), (19, ofN lo'), (20, ofN d')]) stv
    (by decide) (by decide) h.regs, stv.known 5 _ rfl, stv.known 19 _ rfl, stv.known 20 _ rfl, ?_⟩
  rw [stv.mem]; rfl

theorem searchStop (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU} (h : AtS b e m a lo d k u)
    (hng : ¬ SearchGo (cnt m a) lo d) :
    ∃ v A s, Seg e.base e.cpu.mem u 0 v 0 A s [] ∧ (∀ x ∈ A, Q b e m a x) ∧ s ≤ 6 ∧ AtE b e m a lo d k v := by
  obtain ⟨A, n, hn, R⟩ := searchStopRun (u := u) ent adm h.inv hng
  obtain ⟨v, g, pc, regs, -, s3, s4, hm⟩ := runS adm h R
  exact ⟨v, A, n, g, R.2, hn, ⟨pc, regs, s3, s4, by rw [hm]; exact h.mem, h.inv, hng⟩⟩

theorem searchGo (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {u : CPU} (h : AtS b e m a lo d k u)
    (hg : SearchGo (cnt m a) lo d) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 9 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtS b e m a (lo + 2 ^ d) (d + 2) (k + 1) v := by
  obtain ⟨A, R⟩ := searchIter (u := u) ent adm h.inv hg
  obtain ⟨v, g, pc, regs, r5, s3, s4, hm⟩ := runS adm h R
  exact ⟨v, A, g, R.2, ⟨pc, regs, s3, s4, r5, by rw [hm]; exact h.mem, Ssz.Reference.search_step_inv h.inv hg⟩⟩

/-- **The first loop**, by induction on the levels left. -/
theorem searchLoop (ent : entry m a) (adm : Adm b e m a) :
    ∀ n lo d k u, 32 - k ≤ n → AtS b e m a lo d k u →
      ∃ v k' A s, Seg e.base e.cpu.mem u 0 v 0 A s [] ∧ (∀ x ∈ A, Q b e m a x) ∧ s ≤ 9 * n + 6 ∧
        AtE b e m a (spineLast (cnt m a) lo d).1 (spineLast (cnt m a) lo d).2 k' v := by
  intro n
  induction n with
  | zero =>
    intro lo d k u hn h
    by_cases hg : SearchGo (cnt m a) lo d
    · exfalso
      have nw := Ssz.Reference.search_step_nowrap (cnt_lt ent adm) (by have := h.inv.1; omega) hg
      have hi' := Ssz.Reference.search_step_inv h.inv hg
      have := Ssz.Reference.level_le_32 (cnt_lt ent adm) (show spineLo (k + 1) < cnt m a by rw [← hi'.2.1]; exact hi'.2.2)
      omega
    · obtain ⟨v, A, s, g, q, hs, h'⟩ := searchStop ent adm h hg
      refine ⟨v, k, A, s, g, q, by omega, ?_⟩
      unfold SearchGo at hg
      rw [spineLast, dif_neg hg]
      exact h'
  | succ n ih =>
    intro lo d k u hn h
    by_cases hg : SearchGo (cnt m a) lo d
    · obtain ⟨v, A, g, q, h1⟩ := searchGo ent adm h hg
      obtain ⟨w, k', A2, s2, g2, q2, hs2, h2⟩ := ih (lo + 2 ^ d) (d + 2) (k + 1) v (by
        have hi' := Ssz.Reference.search_step_inv h.inv hg
        have := Ssz.Reference.level_le_32 (cnt_lt ent adm)
          (show spineLo (k + 1) < cnt m a by rw [← hi'.2.1]; exact hi'.2.2)
        omega) h1
      refine ⟨w, k', A ++ A2, 9 + s2, g.trans g2, ?_, by omega, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact q x hx
        · exact q2 x hx
      · have hg' := hg
        unfold SearchGo at hg'
        rw [spineLast, dif_pos hg']
        exact h2
    · obtain ⟨v, A, s, g, q, hs, h'⟩ := searchStop ent adm h hg
      refine ⟨v, k, A, s, g, q, by omega, ?_⟩
      unfold SearchGo at hg
      rw [spineLast, dif_neg hg]
      exact h'

end

end Ssz.RISCV64.ssz_progressive_root
