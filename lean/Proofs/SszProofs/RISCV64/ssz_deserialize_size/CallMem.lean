import SszProofs.RISCV64.ssz_deserialize_size.Top2

/-! The memory at the call of `ssz_decode_value` (`mcOf`): the entry memory after ENTER,
SETUP_CTX and the stores of `DE_TOP` (`x`: the form word and, for a fixed-size root,
`cursor.next`), with the stores in normal form and the words the callee reads. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The scratch stores (SETUP_CTX, then `ctx.end`) with addresses `scratch + j`. -/
def scrN (base : Addr) (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96), ofN (a.type + P.nOff)), (ofN (a.scratch + 104), ofN (a.type + P.fOff)),
   (ofN (a.scratch + 112), 0), (ofN (a.scratch + 120), 0), (ofN (a.scratch + 128), ofN (a.scratch + 8)),
   (ofN (a.scratch + 8), 0x58), (ofN (a.scratch + 16), 0x18), (ofN (a.scratch + 24), 0x40),
   (ofN (a.scratch + 136), zv base), (ofN (a.scratch + 120), ofN (stP a P + cntP P))]

/-- The cursor and slot stores with addresses `sp − k`. -/
def topN (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(P.sp - ofN 128, ofN (stP a P)), (P.sp - ofN 160, 0), (P.sp - ofN 152, 0), (P.sp - ofN 136, ofN (cntP P))]

def fixN (P : Pub) : List (Addr × Addr) := [(P.sp - ofN 144, 0), (P.sp - ofN 120, ofN P.nMem)]
def varN (P : Pub) : List (Addr × Addr) := [(P.sp - ofN 144, 2)]

/-- All stores before the call, in normal form. -/
def WN (base : Addr) (e : Env) (a : Args) (P : Pub) (x : List (Addr × Addr)) : List (Addr × Addr) :=
  enterWrites e.cpu ++ (scrN base a P ++ (topN a P ++ x))

/-- The contract memory at the call. -/
def mcOf (base : Addr) (e : Env) (a : Args) (P : Pub) (x : List (Addr × Addr)) : Bytes :=
  fun p => (writes e.cpu.mem (WN base e a P x)).read8 p

theorem scrW_eq (base : Addr) (a : Args) (P : Pub) : scrW base a P ++ ctxE a P = scrN base a P := by
  simp only [scrW, ctxE, scrN, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS,
    by addrEqS⟩

theorem topW_eq (a : Args) (P : Pub) : topW a P = topN a P := by
  simp only [topW, topN, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

theorem fixW_eq (P : Pub) : fixW P = fixN P := by
  simp only [fixW, fixN, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by bv_omega, by bv_omega⟩

theorem varW_eq (P : Pub) : varW P = varN P := by
  simp only [varW, varN, List.cons.injEq, Prod.mk.injEq, and_true]
  bv_omega

theorem Wx_eq (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) (x xn : List (Addr × Addr)) (hx : x = xn) :
    Wx base a P x e m = WN base e a P xn := by
  unfold Wx Wt WN; rw [hx, ← scrW_eq, topW_eq]; simp only [List.append_assoc]

theorem enter_length (c : CPU) : (enterWrites c).length = 11 := by simp [enterWrites]

/-- A read after a list of stores, at the address of entry `i`, when no later store
touches it. -/
theorem read64_entry (m : Memory) (L : List (Addr × Addr)) (i : Nat) (hi : i < L.length)
    (apart : ∀ w ∈ L.drop (i + 1), ∀ j < 8, 8 ≤ ((L[i]'hi).1 + BitVec.ofNat 64 j - w.1).toNat) :
    (writes m L).read64 (L[i]'hi).1 = (L[i]'hi).2 := by
  have e : L.take i ++ ((L[i]'hi).1, (L[i]'hi).2) :: L.drop (i + 1) = L := by
    rw [Prod.mk.eta, List.getElem_cons_drop hi, List.take_append_drop]
  have := Ssz.RISCV64.Mem.writes_read64_at m (L.take i) (L.drop (i + 1)) (L[i]'hi).1 (L[i]'hi).2 apart
  rw [e] at this
  exact this

/-- A word of the call memory read through its entry `i` (counted after ENTER). -/
theorem mc_u64 (base : Addr) (e : Env) (a : Args) (P : Pub) (x : List (Addr × Addr)) (i : Nat)
    (hi : i < (scrN base a P ++ (topN a P ++ x)).length) (y : Nat)
    (hy : ((scrN base a P ++ (topN a P ++ x))[i]'hi).1 = ofN y)
    (apart : ∀ w ∈ (scrN base a P ++ (topN a P ++ x)).drop (i + 1), ∀ j < 8,
      8 ≤ (((scrN base a P ++ (topN a P ++ x))[i]'hi).1 + ofN j - w.1).toNat) :
    u64At (mcOf base e a P x) y = ((scrN base a P ++ (topN a P ++ x))[i]'hi).2.toNat := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mcOf base e a P x) (writes e.cpu.mem (WN base e a P x)) (fun _ => rfl),
    ← hy]
  unfold WN
  have hi' : 11 + i < (enterWrites e.cpu ++ (scrN base a P ++ (topN a P ++ x))).length := by
    rw [List.length_append, enter_length]; omega
  have g : (enterWrites e.cpu ++ (scrN base a P ++ (topN a P ++ x)))[11 + i]'hi' =
      (scrN base a P ++ (topN a P ++ x))[i]'hi := by
    rw [List.getElem_append_right (by rw [enter_length]; omega)]
    congr 1; rw [enter_length]; omega
  rw [← g, read64_entry]
  intro w hw j hj
  rw [g]
  apply apart w _ j hj
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [enter_length]; omega), List.nil_append, enter_length] at hw
  rwa [show 11 + i + 1 - 11 = i + 1 by omega] at hw

/-! ## Apart stores -/

theorem ap_ss {sc j1 j2 : Nat} (h : sc + 144 ≤ 2 ^ 64) (h1 : j1 ≤ 136) (h2 : j2 ≤ 136)
    (hj : j1 + 8 ≤ j2 ∨ j2 + 8 ≤ j1) : ∀ j < 8, 8 ≤ (ofN (sc + j1) + ofN j - ofN (sc + j2)).toNat := by
  intro j hj8
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
  omega

theorem ap_kk {sp : Addr} {k1 k2 : Nat} (big : 160 ≤ sp.toNat) (h1 : k1 ≤ 160) (h2 : k2 ≤ 160) (h1' : 8 ≤ k1)
    (h2' : 8 ≤ k2) (hk : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) : ∀ j < 8, 8 ≤ (sp - ofN k1 + ofN j - (sp - ofN k2)).toNat := by
  intro j hj; bv_omega

/-- A scratch byte is outside the stack region. -/
theorem ap_sk {sp : Addr} {sc j1 k : Nat} (big : 0x80000000 + 4384 ≤ sp.toNat) (hk : k ≤ 160) (hk8 : 8 ≤ k)
    (ns : ∀ j < 8, ¬(0 < (sp - ofN (sc + j1 + j)).toNat ∧ (sp - ofN (sc + j1 + j)).toNat ≤ 4384)) :
    ∀ j < 8, 8 ≤ (ofN (sc + j1) + ofN j - (sp - ofN k)).toNat := by
  intro j hj
  have := ns j hj
  rw [← BitVec.ofNat_add] at *
  generalize ofN (sc + j1 + j) = b at *
  bv_omega

/-- The entry facts on the path to the call. -/
structure CallFacts (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  sp : P.sp = e.cpu.reg 2
  spR : 0x80000000 + bound ≤ P.sp.toNat ∧ P.sp.toNat ≤ 0x100000000
  spA : P.sp.toNat % 16 = 0
  sA : a.scratch % 8 = 0
  sF : a.scratch + scr m a ≤ 2 ^ 64
  big : 256 ≤ scr m a
  ns : ∀ t, t < 144 → ¬(0 < (P.sp - ofN (a.scratch + t)).toNat ∧ (P.sp - ofN (a.scratch + t)).toNat ≤ 4384)

theorem callFacts {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) : CallFacts e m a P := by
  have F := facts g.ent g.adm
  have V := pubv g
  have g256 := nscr_ge g.ent
  rw [V.2.2.2.2.2.1] at g256
  have big : 256 ≤ scr m a := by rw [V.2.2.2.2.1]; omega
  refine ⟨V.1, by rw [V.1]; exact F.sp, by rw [V.1]; exact F.spA, F.sA, F.sF, big, fun t ht hs => ?_⟩
  have hw : writable m a (ofN (a.scratch + t)) := by
    right; unfold Ssz.Contract.L2.scratchBytes Within
    have := F.sF; unfold scr at big
    rw [toNat_of (by unfold scratchSize at this; omega)]; unfold scratchSize at *; omega
  apply (g.adm.stackApart _ ?_).2.2 hw
  unfold Machine.stack bound; rw [← V.1]; exact hs

/-- The form and cursor stores lie at `sp − 144` and `sp − 120`. -/
def XN (P : Pub) (x : List (Addr × Addr)) : Prop := ∀ w ∈ x, w.1 = P.sp - ofN 144 ∨ w.1 = P.sp - ofN 120

theorem xn_fix (P : Pub) : XN P (fixN P) := by
  intro w hw; simp only [fixN, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem xn_var (P : Pub) : XN P (varN P) := by
  intro w hw; simp only [varN, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact Or.inl rfl

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
include C

theorem scF : a.scratch + 144 ≤ 2 ^ 64 := by have := C.sF; have := C.big; omega
theorem spBig : 0x80000000 + 4384 ≤ P.sp.toNat := by have := C.spR; unfold bound at this; omega

theorem nsj {j1 : Nat} (h : j1 + 8 ≤ 144) :
    ∀ j < 8, ¬(0 < (P.sp - ofN (a.scratch + j1 + j)).toNat ∧ (P.sp - ofN (a.scratch + j1 + j)).toNat ≤ 4384) := by
  intro j hj; rw [Nat.add_assoc]; exact C.ns _ (by omega)

/-- Apart for a scratch word: later scratch entries and every frame entry. -/
theorem scr_ap {x : List (Addr × Addr)} (hx : XN P x) (i j1 : Nat) (hi : i < 10) (hj1 : j1 + 8 ≤ 144)
    (hS : ∀ w ∈ (scrN base a P).drop (i + 1), ∃ j2, j2 ≤ 136 ∧ (j1 + 8 ≤ j2 ∨ j2 + 8 ≤ j1) ∧ w.1 = ofN (a.scratch + j2)) :
    ∀ w ∈ (scrN base a P ++ (topN a P ++ x)).drop (i + 1), ∀ j < 8, 8 ≤ (ofN (a.scratch + j1) + ofN j - w.1).toNat := by
  intro w hw
  rw [List.drop_append_of_le_length (by simp [scrN]; omega)] at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j2, h2, hne, hw1⟩ := hS w h
    rw [hw1]; exact ap_ss (scF C) (by omega) h2 hne
  · have hk : ∃ k, 8 ≤ k ∧ k ≤ 160 ∧ w.1 = P.sp - ofN k := by
      rcases List.mem_append.mp h with h | h
      · simp only [topN, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨128, by omega, by omega, rfl⟩
        · exact ⟨160, by omega, by omega, rfl⟩
        · exact ⟨152, by omega, by omega, rfl⟩
        · exact ⟨136, by omega, by omega, rfl⟩
      · rcases hx w h with h | h
        · exact ⟨144, by omega, by omega, h⟩
        · exact ⟨120, by omega, by omega, h⟩
    obtain ⟨k, hk8, hk, hw1⟩ := hk
    rw [hw1]; exact ap_sk (spBig C) hk hk8 (nsj C hj1)

/-- Apart for a word of `topN`: later entries of `topN` and the form and cursor stores. -/
theorem stk_ap {x : List (Addr × Addr)} (hx : XN P x) (t k : Nat) (ht : t < 4) (hk : k ≤ 160) (hk8 : 8 ≤ k)
    (hkx : k + 8 ≤ 120 ∨ (128 ≤ k ∧ k + 8 ≤ 144) ∨ 152 ≤ k)
    (hT : ∀ w ∈ (topN a P).drop (t + 1), ∃ k2, k2 ≤ 160 ∧ 8 ≤ k2 ∧ (k + 8 ≤ k2 ∨ k2 + 8 ≤ k) ∧ w.1 = P.sp - ofN k2) :
    ∀ w ∈ (scrN base a P ++ (topN a P ++ x)).drop (10 + t + 1), ∀ j < 8, 8 ≤ (P.sp - ofN k + ofN j - w.1).toNat := by
  intro w hw
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [scrN]; omega), List.nil_append,
    show (scrN base a P).length = 10 by simp [scrN], show 10 + t + 1 - 10 = t + 1 by omega,
    List.drop_append_of_le_length (by simp [topN]; omega)] at hw
  have big := spBig C
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨k2, h2, h28, hne, hw1⟩ := hT w h
    rw [hw1]; exact ap_kk (by omega) hk h2 hk8 h28 hne
  · rcases hx w h with h1 | h1 <;> rw [h1] <;> exact ap_kk (by omega) hk (by omega) hk8 (by omega) (by omega)

end

macro "scrx" : tactic => `(tactic| (simp only [scrN, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; try (and_intros <;> (refine ⟨_, ?_, ?_, rfl⟩ <;> decide))))

macro "stkx" : tactic => `(tactic| (simp only [topN, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; try (and_intros <;> (refine ⟨_, ?_, ?_, ?_, rfl⟩ <;> decide))))

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
  {x : List (Addr × Addr)} (hx : XN P x)
include C hx

theorem w_nodes (h : a.type + P.nOff < 2 ^ 64) : u64At (mcOf base e a P x) (a.scratch + 96) = a.type + P.nOff := by
  rw [mc_u64 base e a P x 0 (by simp [scrN]) _ rfl (scr_ap C hx 0 96 (by omega) (by omega) (by scrx))]
  exact toNat_of h

theorem w_fields (h : a.type + P.fOff < 2 ^ 64) : u64At (mcOf base e a P x) (a.scratch + 104) = a.type + P.fOff := by
  rw [mc_u64 base e a P x 1 (by simp [scrN]) _ rfl (scr_ap C hx 1 104 (by omega) (by omega) (by scrx))]
  exact toNat_of h

theorem w_write : u64At (mcOf base e a P x) (a.scratch + 112) = 0 := by
  rw [mc_u64 base e a P x 2 (by simp [scrN]) _ rfl (scr_ap C hx 2 112 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha : u64At (mcOf base e a P x) (a.scratch + 128) = a.scratch + 8 := by
  rw [mc_u64 base e a P x 4 (by simp [scrN]) _ rfl (scr_ap C hx 4 128 (by omega) (by omega) (by scrx))]
  exact toNat_of (by have := scF C; omega)

theorem w_sha0 : u64At (mcOf base e a P x) (a.scratch + 8) = 88 := by
  rw [mc_u64 base e a P x 5 (by simp [scrN]) _ rfl (scr_ap C hx 5 8 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha1 : u64At (mcOf base e a P x) (a.scratch + 16) = 24 := by
  rw [mc_u64 base e a P x 6 (by simp [scrN]) _ rfl (scr_ap C hx 6 16 (by omega) (by omega) (by scrx))]; rfl

theorem w_sha2 : u64At (mcOf base e a P x) (a.scratch + 24) = 64 := by
  rw [mc_u64 base e a P x 7 (by simp [scrN]) _ rfl (scr_ap C hx 7 24 (by omega) (by omega) (by scrx))]; rfl

theorem w_zero : u64At (mcOf base e a P x) (a.scratch + 136) = (zv base).toNat := by
  rw [mc_u64 base e a P x 8 (by simp [scrN]) _ rfl (scr_ap C hx 8 136 (by omega) (by omega) (by scrx))]; rfl

theorem w_end (h : stP a P + cntP P < 2 ^ 64) : u64At (mcOf base e a P x) (a.scratch + 120) = stP a P + cntP P := by
  rw [mc_u64 base e a P x 9 (by simp [scrN]) _ rfl (scr_ap C hx 9 120 (by omega) (by omega) (by scrx))]
  exact toNat_of h

theorem w_pos (h : stP a P < 2 ^ 64) : u64At (mcOf base e a P x) (P.sp - ofN 128).toNat = stP a P := by
  rw [mc_u64 base e a P x (10 + 0) (by simp [scrN, topN]) _
    (by simp only [scrN, topN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap C hx 0 128 (by omega) (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, topN]; exact h

theorem w_p : u64At (mcOf base e a P x) (P.sp - ofN 160).toNat = 0 := by
  rw [mc_u64 base e a P x (10 + 1) (by simp [scrN, topN]) _
    (by simp only [scrN, topN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap C hx 1 160 (by omega) (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, topN]

theorem w_b : u64At (mcOf base e a P x) (P.sp - ofN 152).toNat = 0 := by
  rw [mc_u64 base e a P x (10 + 2) (by simp [scrN, topN]) _
    (by simp only [scrN, topN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap C hx 2 152 (by omega) (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, topN]

theorem w_scope (h : cntP P < 2 ^ 64) : u64At (mcOf base e a P x) (P.sp - ofN 136).toNat = cntP P := by
  rw [mc_u64 base e a P x (10 + 3) (by simp [scrN, topN]) _
    (by simp only [scrN, topN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (stk_ap C hx 3 136 (by omega) (by omega) (by omega) (by omega) (by stkx))]
  simp [scrN, topN]; exact h

end

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
include C

theorem w_formF : u64At (mcOf base e a P (fixN P)) (P.sp - ofN 144).toNat = 0 := by
  have big := spBig C
  rw [mc_u64 base e a P (fixN P) 14 (by simp [scrN, topN, fixN]) _
    (by simp only [scrN, topN, fixN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (by
      simp only [scrN, topN, fixN, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
        List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
      intro w hw; subst hw; exact ap_kk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  simp [scrN, topN, fixN]

theorem w_nextF : u64At (mcOf base e a P (fixN P)) (P.sp - ofN 120).toNat = P.nMem % 2 ^ 64 := by
  rw [mc_u64 base e a P (fixN P) 15 (by simp [scrN, topN, fixN]) _
    (by simp only [scrN, topN, fixN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (by simp [scrN, topN, fixN])]
  simp [scrN, topN, fixN]

theorem w_formV : u64At (mcOf base e a P (varN P)) (P.sp - ofN 144).toNat = 2 := by
  rw [mc_u64 base e a P (varN P) 14 (by simp [scrN, topN, varN]) _
    (by simp only [scrN, topN, varN, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]; apply BitVec.eq_of_toNat_eq; simp)
    (by simp [scrN, topN, varN])]
  simp [scrN, topN, varN]

end

end Ssz.RISCV64.ssz_deserialize_size
