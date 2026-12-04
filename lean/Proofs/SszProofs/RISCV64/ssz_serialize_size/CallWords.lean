import SszProofs.RISCV64.ssz_serialize_size.CallMem

/-! The words of the call memory that the callee's entry names: the `Ctx`, the `sha`
header, the slot and the cursor. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Apart stores -/

theorem ap_ss {sc j1 j2 : Nat} (h : sc + 144 ≤ 2 ^ 64) (h1 : j1 ≤ 136) (h2 : j2 ≤ 136)
    (hj : j1 + 8 ≤ j2 ∨ j2 + 8 ≤ j1) : ∀ j < 8, 8 ≤ (ofN (sc + j1) + ofN j - ofN (sc + j2)).toNat := by
  intro j hj8
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
  omega

theorem ap_kk {sp : Addr} {k1 k2 : Nat} (big : 144 ≤ sp.toNat) (h1 : k1 ≤ 144) (h2 : k2 ≤ 144) (h1' : 8 ≤ k1)
    (h2' : 8 ≤ k2) (hk : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) : ∀ j < 8, 8 ≤ (sp - ofN k1 + ofN j - (sp - ofN k2)).toNat := by
  intro j hj; bv_omega

/-- A scratch byte is outside the stack region. -/
theorem ap_sk {sp : Addr} {sc j1 k : Nat} (big : 0x80000000 + 1872 ≤ sp.toNat) (hk : k ≤ 144) (hk8 : 8 ≤ k)
    (ns : ∀ j < 8, ¬(0 < (sp - ofN (sc + j1 + j)).toNat ∧ (sp - ofN (sc + j1 + j)).toNat ≤ 1872)) :
    ∀ j < 8, 8 ≤ (ofN (sc + j1) + ofN j - (sp - ofN k)).toNat := by
  intro j hj
  have := ns j hj
  rw [← BitVec.ofNat_add] at *
  generalize ofN (sc + j1 + j) = b at *
  bv_omega

/-! ## The words -/

/-- The facts the word reads need. -/
structure WordFacts (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  C : CallFacts e m a P
  ns : ∀ t, t < 144 → ¬(0 < (P.sp - ofN (a.scratch + t)).toNat ∧ (P.sp - ofN (a.scratch + t)).toNat ≤ 1872)

theorem wordFacts {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) : WordFacts e m a P := by
  have C := callFacts g hp
  refine ⟨C, fun t ht hs => ?_⟩
  have hw : writable m a (ofN (a.scratch + t)) := by
    right; unfold Ssz.Contract.L2.scratchBytes Within
    have := C.sF; have := C.big; unfold scr at *
    rw [toNat_of (by omega)]; unfold scratchSize; omega
  apply (g.adm.stackApart _ ?_).2.2 hw
  unfold Machine.stack bound; rw [← C.sp]; exact hs

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (W : WordFacts e m a P)
include W

theorem scF : a.scratch + 144 ≤ 2 ^ 64 := by have := W.C.sF; have := W.C.big; omega
theorem spBig : 0x80000000 + 1872 ≤ P.sp.toNat := by have := W.C.spR; unfold bound at this; omega

theorem nsj {j1 : Nat} (h : j1 + 8 ≤ 144) :
    ∀ j < 8, ¬(0 < (P.sp - ofN (a.scratch + j1 + j)).toNat ∧ (P.sp - ofN (a.scratch + j1 + j)).toNat ≤ 1872) := by
  intro j hj; rw [Nat.add_assoc]; exact W.ns _ (by omega)

/-- The four slot stores are apart from a scratch word. -/
theorem slots_ap {j1 : Nat} (h : j1 + 8 ≤ 144) :
    ∀ w ∈ slotN a P, ∀ j < 8, 8 ≤ (ofN (a.scratch + j1) + ofN j - w.1).toNat := by
  intro w hw
  simp only [slotN, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    exact ap_sk (spBig W) (by omega) (by omega) (nsj W h)

end

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (W : WordFacts e m a P)
include W

/-- Apart for a scratch word: later scratch entries and the slot entries. -/
theorem scr_ap (i j1 : Nat) (hi : i < 9) (hj1 : j1 + 8 ≤ 144)
    (hx : ∀ w ∈ (scrN base a P).drop (i + 1), ∃ j2, j2 ≤ 136 ∧ (j1 + 8 ≤ j2 ∨ j2 + 8 ≤ j1) ∧ w.1 = ofN (a.scratch + j2)) :
    ∀ w ∈ (scrN base a P ++ slotN a P).drop (i + 1), ∀ j < 8, 8 ≤ (ofN (a.scratch + j1) + ofN j - w.1).toNat := by
  intro w hw
  rw [List.drop_append_of_le_length (by simp [scrN]; omega)] at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j2, h2, hne, hw1⟩ := hx w h
    rw [hw1]; exact ap_ss (scF W) (by omega) h2 hne
  · exact slots_ap W hj1 w h

end

macro "scrx" : tactic => `(tactic| (simp only [scrN, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; try (and_intros <;> (refine ⟨_, ?_, ?_, rfl⟩ <;> decide))))

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (W : WordFacts e m a P)
include W

theorem w_nodes (h : a.type + P.nOff < 2 ^ 64) : u64At (mcOf base e a P) (a.scratch + 96) = a.type + P.nOff := by
  rw [mc_u64 base e a P 0 (by simp [scrN, slotN]) _ rfl (scr_ap W 0 96 (by omega) (by omega) (by scrx))]
  exact toNat_of h

theorem w_fields (h : a.type + P.fOff < 2 ^ 64) : u64At (mcOf base e a P) (a.scratch + 104) = a.type + P.fOff := by
  rw [mc_u64 base e a P 1 (by simp [scrN, slotN]) _ rfl (scr_ap W 1 104 (by omega) (by omega) (by scrx))]
  exact toNat_of h

theorem w_write : u64At (mcOf base e a P) (a.scratch + 112) = 0 := by
  rw [mc_u64 base e a P 2 (by simp [scrN, slotN]) _ rfl (scr_ap W 2 112 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha : u64At (mcOf base e a P) (a.scratch + 128) = a.scratch + 8 := by
  rw [mc_u64 base e a P 4 (by simp [scrN, slotN]) _ rfl (scr_ap W 4 128 (by omega) (by omega) (by scrx))]
  exact toNat_of (by have := scF W; omega)

theorem w_sha0 : u64At (mcOf base e a P) (a.scratch + 8) = 88 := by
  rw [mc_u64 base e a P 5 (by simp [scrN, slotN]) _ rfl (scr_ap W 5 8 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha1 : u64At (mcOf base e a P) (a.scratch + 16) = 24 := by
  rw [mc_u64 base e a P 6 (by simp [scrN, slotN]) _ rfl (scr_ap W 6 16 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha2 : u64At (mcOf base e a P) (a.scratch + 24) = 64 := by
  rw [mc_u64 base e a P 7 (by simp [scrN, slotN]) _ rfl (scr_ap W 7 24 (by omega) (by omega) (by scrx))]; rfl

theorem w_zero : u64At (mcOf base e a P) (a.scratch + 136) = (zv base).toNat := by
  rw [mc_u64 base e a P 8 (by simp [scrN, slotN]) _ rfl (scr_ap W 8 136 (by omega) (by omega) (by scrx))]; rfl

theorem stk_ap (i k : Nat) (hi : 9 ≤ i) (hk : k ≤ 144) (hk8 : 8 ≤ k)
    (hx : ∀ w ∈ (slotN a P).drop (i + 1 - 9), ∃ k2, k2 ≤ 144 ∧ 8 ≤ k2 ∧ (k + 8 ≤ k2 ∨ k2 + 8 ≤ k) ∧ w.1 = P.sp - ofN k2) :
    ∀ w ∈ (scrN base a P ++ slotN a P).drop (i + 1), ∀ j < 8, 8 ≤ (P.sp - ofN k + ofN j - w.1).toNat := by
  intro w hw
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [scrN]; omega), List.nil_append,
    show (scrN base a P).length = 9 by simp [scrN]] at hw
  obtain ⟨k2, h2, h28, hne, hw1⟩ := hx w hw
  rw [hw1]; exact ap_kk (by have := spBig W; omega) hk h2 hk8 h28 hne

end

macro "stkx" : tactic => `(tactic| (simp only [slotN, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; try (and_intros <;> (refine ⟨_, ?_, ?_, ?_, rfl⟩ <;> decide))))

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (W : WordFacts e m a P)
include W

theorem w_p : u64At (mcOf base e a P) (P.sp - ofN 144).toNat = a.value % 2 ^ 64 := by
  rw [mc_u64 base e a P 9 (by simp [scrN, slotN]) _ (by simp only [scrN, slotN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap W 9 144 (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, slotN]

theorem w_b : u64At (mcOf base e a P) (P.sp - ofN 136).toNat = a.value % 2 ^ 64 := by
  rw [mc_u64 base e a P 10 (by simp [scrN, slotN]) _ (by simp only [scrN, slotN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap W 10 136 (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, slotN]

theorem w_form : u64At (mcOf base e a P) (P.sp - ofN 128).toNat = (fv P).toNat := by
  rw [mc_u64 base e a P 11 (by simp [scrN, slotN]) _ (by simp only [scrN, slotN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap W 11 128 (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, slotN]

theorem w_cur : u64At (mcOf base e a P) (P.sp - ofN 112).toNat = 0 := by
  rw [mc_u64 base e a P 12 (by simp [scrN, slotN]) _ (by simp only [scrN, slotN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap W 12 112 (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, slotN]

end

end Ssz.RISCV64.ssz_serialize_size
