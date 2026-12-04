import SszProofs.RISCV64.ssz_get_generalized_index.Pos

/-! The leaf and next node of a position step (`12:` to `50:`): container field,
byte or bit leaf, vector or list element, and the two refusals. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000

/-- The depth the code keeps in a6 for a node that is not progressive. -/
abbrev dN (P : Pub) (st : GState) : Nat := bitlen (chunksOf P st - 1)

/-- The view at `50:`: next node address in a1, leaf in t6, packed flag in a3, a6 in `dv`
(the tree depth, or the chunks of a progressive node). -/
def view50 (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt dv : Nat) : Regs :=
  vw P k [(11, naddr P nxt), (31, BitVec.ofNat 64 leaf), (13, b2 pk),
    (16, BitVec.ofNat 64 dv), (15, BitVec.ofNat 64 (kindOf P st)),
    (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]

theorem naddr_eq (P : Pub) {f : Nat} (hf : f < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 f).toNat * (BitVec.ofNat 64 72).toNat) + BitVec.ofNat 64 P.t0 = naddr P f := by
  rw [toNat_of hf, toNat_of (by decide), ← BitVec.ofNat_add, naddr, Nat.add_comm, Nat.mul_comm]

theorem shr_lit {s : Nat} (hs : s < 2 ^ 64) (c : BitVec 6) :
    BitVec.ofNat 64 s >>> c.toNat = BitVec.ofNat 64 (s / 2 ^ c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_of hs, toNat_of (by have := Nat.div_le_self s (2 ^ c.toNat); omega),
    Nat.shiftRight_eq_div_pow]

theorem field_addr {e s t1 : Nat} (he : e < 2 ^ 64) (hs : s < 2 ^ 64) (h : t1 + 32 * (e + s) + 8 ≤ 2 ^ 64) :
    ((BitVec.ofNat 64 e + BitVec.ofNat 64 s) <<< (5 : BitVec 6).toNat + BitVec.ofNat 64 t1 + 0x0).toNat =
      t1 + 32 * (e + s) := by
  have : (5 : BitVec 6).toNat = 5 := rfl
  rw [this]
  have h0 : (0x0 : Addr) = 0#64 := rfl
  rw [h0, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, toNat_of he, toNat_of hs,
    toNat_of (by omega), Nat.shiftLeft_eq]
  simp only [Nat.reducePow]
  omega

theorem fld_node (P : Pub) (j : Nat) : u64At P.V (P.t1 + 32 * j) = (fieldRec P.D j).node := by
  simp only [fieldRec, fieldAt, Descriptor.fieldAddr, Pub.t1, Pub.D, descriptorAt, fieldStride]

theorem fld_flags (P : Pub) (j : Nat) : u64At P.V (P.t1 + 32 * j + 24) = (fieldRec P.D j).flags := by
  simp only [fieldRec, fieldAt, Descriptor.fieldAddr, Pub.t1, Pub.D, descriptorAt, fieldStride]

theorem field_addr24 {e s t1 : Nat} (he : e < 2 ^ 64) (hs : s < 2 ^ 64) (h : t1 + 32 * (e + s) + 32 ≤ 2 ^ 64) :
    ((BitVec.ofNat 64 e + BitVec.ofNat 64 s) <<< (5 : BitVec 6).toNat + BitVec.ofNat 64 t1 + 0x18).toNat =
      t1 + 32 * (e + s) + 24 := by
  have h5 : (5 : BitVec 6).toNat = 5 := rfl
  rw [h5]
  have h18 : (0x18 : Addr).toNat = 24 := rfl
  first
    | (rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, toNat_of he, toNat_of hs,
        toNat_of (by omega), h18, Nat.shiftLeft_eq]
       simp only [Nat.reducePow]
       omega)
    | bv_omega

theorem mul_leaf {a b : Nat} :
    BitVec.ofNat 64 (a * b) >>> (5 : BitVec 6).toNat ||| BitVec.ofNat 64 (a * b / 2 ^ 64) <<< (59 : BitVec 6).toNat =
      BitVec.ofNat 64 (a * b / 32 % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have h5 : (5 : BitVec 6).toNat = 5 := rfl
  have h59 : (59 : BitVec 6).toNat = 59 := rfl
  rw [h5, h59, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e1 : a * b / 2 ^ 64 % 2 ^ 64 * 2 ^ 59 % 2 ^ 64 = 2 ^ 59 * (a * b / 2 ^ 64 % 32) := by omega
  have lt : a * b % 2 ^ 64 / 2 ^ 5 < 2 ^ 59 := by omega
  rw [e1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt lt]
  omega

theorem len_lt (P : Pub) (st : GState) : (nodeRec P.D st.node).length < 2 ^ 64 := u64_lt _ _
theorem elem_lt (P : Pub) (st : GState) : (nodeRec P.D st.node).element < 2 ^ 64 := u64_lt _ _

/-- A container step past the last field. -/
theorem cont_fail (P : Pub) (k : Nat) (st : GState) (h9 : kindOf P st = 9)
    (hl : (nodeRec P.D st.node).length ≤ stepAt P k) :
    RunB P 0x95a (viewP P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 21)]) 4 :=
  (RunB.of (c := 2) ((brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_ca (by img) (by decide)
      rfl rfl (by rw [ne_tk (kind_lt P st) (by decide), h9]; rfl)).trans
    (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_ce (by img)
      (by decide) rfl rfl (geu_true (stepAt_lt P k) (len_lt P st) hl) (by decide))) (le_refl _)).trans
    (exit_at P (N := 0xae6) at_256 at_258 (by decide) (by decide) (by decide) rfl)

/-- A container step: the leaf is the position, the next node the field's node. -/
theorem cont_ok {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (h9 : kindOf P st = 9) (hl : stepAt P k < (nodeRec P.D st.node).length) :
    RunB P 0x95a (viewP P k st) 0x9dc
      (view50 P k st false (stepAt P k) (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node (dN P st)) 13 := by
  have nc := (hg.nodes _ hi).cont h9
  have sl := stepAt_lt P k
  have el := elem_lt P st
  have fF : P.t1 + 32 * ((nodeRec P.D st.node).element + stepAt P k) + 32 ≤ P.d + P.D.size := by
    have := hg.fs; unfold Pub.t1; omega
  have dF := hg.dF
  have tA : P.t1 % 8 = 0 := by have := hg.dA; have := hg.foA; unfold Pub.t1; omega
  have h : RunB P 0x95a (viewP P k st) 0x9dc (vw P k [
      (11, BitVec.ofNat 64 ((BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node).toNat *
        (BitVec.ofNat 64 72).toNat) + BitVec.ofNat 64 P.t0),
      (31, BitVec.ofNat 64 (stepAt P k)), (13, b2 false),
      (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (15, BitVec.ofNat 64 (kindOf P st)),
      (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 13 :=
    RunB.of (Run.weaken ((((((((((((brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_ca (by img)
        (by decide) rfl rfl (by rw [ne_tk (kind_lt P st) (by decide), h9]; rfl)).trans
      (brF (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_ce (by img)
        (by decide) rfl rfl (geu_false sl (len_lt P st) hl))).trans
      (mvR at_d2 (by img) (by decide) rfl (by decide) rfl)).trans
      (load at_d4 (by img) (by decide) rfl (by decide) rfl
        (node_load hg hi _ (fun n => n.element) (by decide) (by decide) (fld_element P st.node)))).trans
      (addR at_d8 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (slliR at_da (by img) (by decide) rfl (by decide) rfl)).trans
      (addR at_dc (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (load (val := BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node) at_de (by img)
        (by decide) rfl (by decide) rfl (by
          have := ctx_load (P := P) (q := P.t1 + 32 * ((nodeRec P.D st.node).element + stepAt P k))
            (Or.inl ⟨by unfold Pub.t1; omega, by omega⟩) (field_addr el sl (by omega)) (by omega)
          rwa [fld_node] at this))).trans
      (addiR at_e0 (by img) (by decide) rfl (by decide) rfl)).trans
      (mulLoR (vy := BitVec.ofNat 64 72) at_e4 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (addR at_e8 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (jumpR at_ea (by img) (by decide) (by decide))) (by unfold viewP vw; wk)) (by omega)
  rw [naddr_eq P (f := (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node) (u64_lt _ _)] at h
  exact h

/-- A position at or past the length of a vector, list, byte or bit type. -/
theorem pos_fail (P : Pub) (k : Nat) (st : GState) (h9 : kindOf P st ≠ 9)
    (hl : (nodeRec P.D st.node).length ≤ stepAt P k) :
    RunB P 0x95a (viewP P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 22)]) 4 :=
  (RunB.of (c := 2) ((brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_ca (by img) (by decide)
      rfl rfl (by rw [ne_tk (kind_lt P st) (by decide), decide_eq_false h9]; rfl) (by decide)).trans
    (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_ec (by img)
      (by decide) rfl rfl (geu_true (stepAt_lt P k) (len_lt P st) hl) (by decide))) (le_refl _)).trans
    (exit_at P (N := 0xaea) at_25a at_25c (by decide) (by decide) (by decide) rfl)

/-- To `20:` past the length check. -/
theorem pos_in (P : Pub) (k : Nat) (st : GState) (h9 : kindOf P st ≠ 9)
    (hl : stepAt P k < (nodeRec P.D st.node).length) :
    RunB P 0x95a (viewP P k st) 0x980 (viewP P k st) 2 :=
  RunB.of ((brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_ca (by img) (by decide)
      rfl rfl (by rw [ne_tk (kind_lt P st) (by decide), decide_eq_false h9]; rfl) (by decide)).trans
    (brF (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_ec (by img)
      (by decide) rfl rfl (geu_false (stepAt_lt P k) (len_lt P st) hl))) (le_refl _)

/-- `viewP` without s1, with a6 in `dv`. -/
def viewQ (P : Pub) (k : Nat) (st : GState) (dv : Nat) : Regs :=
  vw P k [(17, BitVec.ofNat 64 (nodeRec P.D st.node).length),
    (16, BitVec.ofNat 64 dv), (15, BitVec.ofNat 64 (kindOf P st)),
    (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, 0),
    (18, b2 st.over)]

theorem to_bytes (P : Pub) (k : Nat) (st : GState) (hb : kindOf P st = 3 ∨ kindOf P st = 4) :
    RunB P 0x980 (viewP P k st) 0x98c (viewQ P k st (dN P st)) 4 := by
  have kl := kind_lt P st
  rcases hb with h | h
  · exact RunB.of (Run.weaken ((addiR at_f0 (by img) (by decide) rfl (by decide) rfl).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 3) at_f2 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h]; rfl) (by decide))) (by unfold viewP viewQ vw; wk)) (by omega)
  · exact RunB.of (Run.weaken ((((addiR at_f0 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 3) at_f2 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h]; rfl))).trans
      (addiR at_f6 (by img) (by decide) rfl (by decide) rfl)).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_f8 (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide), h]; rfl))) (by unfold viewP viewQ vw; wk)) (le_refl _)

theorem to_22 (P : Pub) (k : Nat) (st : GState) (h3 : kindOf P st ≠ 3) (h4 : kindOf P st ≠ 4) :
    RunB P 0x980 (viewP P k st) 0x996 (viewQ P k st (dN P st)) 4 := by
  have kl := kind_lt P st
  exact RunB.of (Run.weaken ((((addiR at_f0 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 3) at_f2 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), decide_eq_false h3]))).trans
      (addiR at_f6 (by img) (by decide) rfl (by decide) rfl)).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 4) at_f8 (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide), decide_eq_false h4]; rfl) (by decide))) (by unfold viewQ vw; wk)) (le_refl _)

theorem to_bits (P : Pub) (k : Nat) (st : GState) (hb : kindOf P st = 5 ∨ kindOf P st = 6) :
    RunB P 0x996 (viewQ P k st (dN P st)) 0x9a2 (viewQ P k st (dN P st)) 4 := by
  have kl := kind_lt P st
  rcases hb with h | h
  · exact RunB.of (Run.weaken ((addiR at_106 (by img) (by decide) rfl (by decide) rfl).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 5) at_108 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h]; rfl) (by decide))) (by unfold viewQ vw; wk)) (by omega)
  · exact RunB.of (Run.weaken ((((addiR at_106 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 5) at_108 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), h]; rfl))).trans
      (addiR at_10c (by img) (by decide) rfl (by decide) rfl)).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_10e (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide), h]; rfl))) (by unfold viewQ vw; wk)) (le_refl _)

theorem to_24 (P : Pub) (k : Nat) (st : GState) (h5 : kindOf P st ≠ 5) (h6 : kindOf P st ≠ 6) :
    RunB P 0x996 (viewQ P k st (dN P st)) 0x9ac (viewQ P k st (dN P st)) 4 := by
  have kl := kind_lt P st
  exact RunB.of (Run.weaken ((((addiR at_106 (by img) (by decide) rfl (by decide) rfl).trans
      (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 5) at_108 (by img) (by decide) rfl rfl
        (by rw [eq_tk kl (by decide), decide_eq_false h5]))).trans
      (addiR at_10c (by img) (by decide) rfl (by decide) rfl)).trans
      (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_10e (by img) (by decide) rfl rfl
        (by rw [ne_tk kl (by decide), decide_eq_false h6]; rfl) (by decide))) (by unfold viewQ vw; wk)) (le_refl _)

/-- `21:`: a byte leaf, the position over 32. -/
theorem bytes_leaf (P : Pub) (k : Nat) (st : GState) :
    RunB P 0x98c (viewQ P k st (dN P st)) 0x9dc (view50 P k st true (stepAt P k / 32) st.node (dN P st)) 4 := by
  have h : RunB P 0x98c (viewQ P k st (dN P st)) 0x9dc (vw P k [(11, naddr P st.node),
      (31, BitVec.ofNat 64 (stepAt P k) >>> (5 : BitVec 6).toNat), (13, b2 true),
      (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (15, BitVec.ofNat 64 (kindOf P st)),
      (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 4 :=
    RunB.of (Run.weaken ((((srliR at_fc (by img) (by decide) rfl (by decide) rfl).trans
      (addiR at_100 (by img) (by decide) rfl (by decide) rfl)).trans
      (mvR at_102 (by img) (by decide) rfl (by decide) rfl)).trans
      (jumpR at_104 (by img) (by decide) (by decide))) (by unfold viewQ vw; wk)) (le_refl _)
  rw [shr_lit (stepAt_lt P k)] at h
  exact h

/-- `23:`: a bit leaf, the position over 256. -/
theorem bits_leaf (P : Pub) (k : Nat) (st : GState) :
    RunB P 0x9a2 (viewQ P k st (dN P st)) 0x9dc (view50 P k st true (stepAt P k / 256) st.node (dN P st)) 4 := by
  have h : RunB P 0x9a2 (viewQ P k st (dN P st)) 0x9dc (vw P k [(11, naddr P st.node),
      (31, BitVec.ofNat 64 (stepAt P k) >>> (8 : BitVec 6).toNat), (13, b2 true),
      (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (15, BitVec.ofNat 64 (kindOf P st)),
      (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 4 :=
    RunB.of (Run.weaken ((((srliR at_112 (by img) (by decide) rfl (by decide) rfl).trans
      (addiR at_116 (by img) (by decide) rfl (by decide) rfl)).trans
      (mvR at_118 (by img) (by decide) rfl (by decide) rfl)).trans
      (jumpR at_11a (by img) (by decide) (by decide))) (by unfold viewQ vw; wk)) (le_refl _)
  rw [shr_lit (stepAt_lt P k)] at h
  exact h

/-- The element node of the current node. -/
def elemOf (P : Pub) (st : GState) : Nat := (nodeRec P.D st.node).element

/-- The element size the code uses: `ssz_size` of a basic element, else 32. -/
def sizeOf (P : Pub) (st : GState) : Nat :=
  if (nodeRec P.D (elemOf P st)).kind ≤ kindBoolean then (nodeRec P.D (elemOf P st)).sszSize else 32

theorem bge_elem {ek : Nat} (h : ek ≤ 9) :
    ((0 : Addr).toInt ≤ (BitVec.ofNat 64 ek + 0xfffffffffffffffd).toInt) ↔ 3 ≤ ek := by
  interval_cases ek <;> decide

def viewE (P : Pub) (k : Nat) (st : GState) (dv a7 : Nat) : Regs :=
  vw P k [(11, naddr P (elemOf P st)), (17, BitVec.ofNat 64 a7), (16, BitVec.ofNat 64 dv),
    (15, BitVec.ofNat 64 (kindOf P st)), (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node),
    (10, BitVec.ofNat 64 st.index), (13, 0), (18, b2 st.over)]

theorem seq_a {P : Pub} {dv : Nat} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount) :
    RunB P 0x9ac (viewQ P k st dv) 0x9be (viewE P k st dv 32) 5 := by
  have h : RunB P 0x9ac (viewQ P k st dv) 0x9be (vw P k [
      (11, BitVec.ofNat 64 ((BitVec.ofNat 64 (elemOf P st)).toNat * (BitVec.ofNat 64 72).toNat) + BitVec.ofNat 64 P.t0),
      (17, BitVec.ofNat 64 32), (16, BitVec.ofNat 64 dv),
      (15, BitVec.ofNat 64 (kindOf P st)), (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node),
      (10, BitVec.ofNat 64 st.index), (13, 0), (18, b2 st.over)]) 5 :=
    RunB.of (Run.weaken (((((load at_11c (by img) (by decide) rfl (by decide) rfl
        (node_load hg hi _ (fun n => n.element) (by decide) (by decide) (fld_element P st.node))).trans
      (addiR at_120 (by img) (by decide) rfl (by decide) rfl)).trans
      (mulLoR (vy := BitVec.ofNat 64 72) at_124 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (addR at_128 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (addiR at_12a (by img) (by decide) rfl (by decide) rfl)) (by unfold viewQ vw; wk)) (le_refl _)
  rw [naddr_eq P (f := elemOf P st) (elem_lt P st)] at h
  exact h

theorem seq_b {P : Pub} {dv : Nat} (hg : Good P) (k : Nat) (st : GState) (he : elemOf P st < P.D.nodesCount) :
    RunB P 0x9be (viewE P k st dv 32) 0x9ca (viewE P k st dv (sizeOf P st)) 5 := by
  have ek := (hg.nodes _ he).kind
  have ekl : (nodeRec P.D (elemOf P st)).kind < 2 ^ 64 := u64_lt _ _
  have pre := (load (R := viewE P k st dv 32) (vb := naddr P (elemOf P st)) at_12e (by img) (by decide) rfl (by decide) rfl
      (node_load hg he _ (fun n => n.kind) (by decide) (by decide) (fld_kind P (elemOf P st)))).trans
    (addiR at_130 (by img) (by decide) rfl (by decide) rfl) (Ctx := Ctx P) (base := P.base) (Rd := RdOk P)
  by_cases b : (nodeRec P.D (elemOf P st)).kind ≤ kindBoolean
  · have hs : sizeOf P st = (nodeRec P.D (elemOf P st)).sszSize := by unfold sizeOf; rw [if_pos b]
    rw [hs]
    exact RunB.of (Run.weaken ((pre.trans (bgeF (vy := 0) at_132 (by img) (by decide) rfl rfl
      (by rw [bge_elem ek]; simp only [kindBoolean] at b; omega))).trans
      (load (vb := naddr P (elemOf P st)) at_136 (by img) (by decide) rfl (by decide) rfl
        (node_load hg he _ (fun n => n.sszSize) (by decide) (by decide) (fld_ssz P (elemOf P st)))))
      (by unfold viewE vw; wk)) (by omega)
  · have hs : sizeOf P st = 32 := by unfold sizeOf; rw [if_neg b]
    rw [hs]
    exact RunB.of (Run.weaken (pre.trans (bgeT (vy := 0) at_132 (by img) (by decide) rfl rfl
      (by rw [bge_elem ek]; simp only [kindBoolean] at b; omega) (by decide)))
      (by unfold viewE vw; wk)) (by omega)

theorem size_lt (P : Pub) (st : GState) : sizeOf P st < 2 ^ 64 := by
  unfold sizeOf; split
  · exact u64_lt _ _
  · decide

theorem seq_c (P : Pub) {dv : Nat} (k : Nat) (st : GState) :
    RunB P 0x9ca (viewE P k st dv (sizeOf P st)) 0x9dc
      (view50 P k st false (stepAt P k * sizeOf P st / 32 % 2 ^ 64) (elemOf P st) dv) 5 := by
  have h : RunB P 0x9ca (viewE P k st dv (sizeOf P st)) 0x9dc (vw P k [(11, naddr P (elemOf P st)),
      (31, BitVec.ofNat 64 ((BitVec.ofNat 64 (stepAt P k)).toNat * (BitVec.ofNat 64 (sizeOf P st)).toNat) >>>
        (5 : BitVec 6).toNat ||| BitVec.ofNat 64 ((BitVec.ofNat 64 (stepAt P k)).toNat *
          (BitVec.ofNat 64 (sizeOf P st)).toNat / 2 ^ 64) <<< (59 : BitVec 6).toNat),
      (13, b2 false), (16, BitVec.ofNat 64 dv), (15, BitVec.ofNat 64 (kindOf P st)),
      (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 5 :=
    RunB.of (Run.weaken (((((mulLoR at_13a (by img) (by decide) rfl (by decide) rfl rfl).trans
      (mulHiR at_13e (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (srliR at_142 (by img) (by decide) rfl (by decide) rfl)).trans
      (slliR at_146 (by img) (by decide) rfl (by decide) rfl)).trans
      (orR at_148 (by img) (by decide) rfl (by decide) rfl rfl)) (by unfold viewE vw; wk)) (le_refl _)
  rw [toNat_of (stepAt_lt P k), toNat_of (size_lt P st), mul_leaf] at h
  exact h

end Ssz.RISCV64.GG
