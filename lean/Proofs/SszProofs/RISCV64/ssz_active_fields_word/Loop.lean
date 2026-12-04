import SszProofs.RISCV64.ssz_active_fields_word.Run
import SszProofs.RISCV64.ssz_active_fields_word.Listed

/-! The machine loop of `ssz_active_fields_word` (image offsets 0x740 to 0x794).

Entry: `a0` ctx, `a1` node, `a2` out. The code zeroes the 32 bytes at `out`, then for each of the
`node.length` field records from `ctx.fields + 32 * node.element` reads the `flags` word at
offset 24, shifts it right by 8 (the layout position `p`), and sets bit `p mod 8` of byte
`p / 8` of `out` by a byte read, an `or` and a byte store.

The proof uses the run framework with a memory predicate (`ssz_encode_value.E`). The memory
predicate of the loop is `MI`: the 32 bytes of `out` hold `acc`, the word of the positions
processed so far (`acc L k` is byte `k` of the word whose bits are the positions in `L`), and
every other byte is the entry's. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Crypto.RISCV64
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.ssz_active_fields_word.E
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_active_fields_word.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem span_ge : 0x7a0 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

macro "img" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_active_fields_word.span_ge; omega))

/-! ## Register views -/

/-- A register view given as a list of (register number, value). -/
def regsOf (l : List (Nat × Addr)) : Regs := fun x => l.lookup x.toNat

theorem regsOf_weaken {R : Regs} {l : List (Nat × Addr)}
    (h : ∀ p ∈ l, p.1 < 32 ∧ R (BitVec.ofNat 5 p.1) = some p.2) :
    ∀ x v, regsOf l x = some v → R x = some v := by
  intro x v hx
  unfold regsOf at hx
  induction l generalizing v with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨n, w⟩ := p
    simp only [List.lookup_cons] at hx
    split at hx
    · next e =>
      simp only [Option.some.injEq] at hx
      subst hx
      have := (h (n, w) (by simp)).2
      simp only [beq_iff_eq] at e
      have ex : x = BitVec.ofNat 5 n := by rw [← e]; simp
      rw [ex]; exact this
    · exact ih (fun p hp => h p (by simp [hp])) v hx

/-- Weaken a run's end view to a view list: `wk` checks each entry. -/
macro "wk" : tactic => `(tactic| (apply Ssz.RISCV64.ssz_active_fields_word.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | decide | rfl))

/-! ## The word -/

/-- Byte `k` of the word whose bits are the positions `ps`. -/
def acc (ps : List Nat) (k : Nat) : BitVec 8 :=
  (ps.filter (fun p => p / 8 == k)).foldl (fun x p => x ||| ((1 : BitVec 8) <<< (p % 8))) 0

theorem acc_nil (k : Nat) : acc [] k = 0 := rfl

theorem acc_snoc (ps : List Nat) (p k : Nat) :
    acc (ps ++ [p]) k = if p / 8 = k then acc ps k ||| ((1 : BitVec 8) <<< (p % 8)) else acc ps k := by
  unfold acc
  rw [List.filter_append]
  by_cases h : p / 8 = k
  · simp [h, List.foldl_append]
  · simp [h]

/-- The memory of the loop. -/
def MI (m0 : Memory) (out : Nat) (L : List Nat) (mem : Memory) : Prop :=
  (∀ k, k < 32 → mem.read8 (ofN (out + k)) = acc L k) ∧
    ∀ p, (∀ k, k < 32 → p ≠ ofN (out + k)) → mem.read8 p = m0.read8 p

/-- The memory while `out` is being zeroed: `j` words are zero, nothing else changed. -/
def ZI (m0 : Memory) (out : Nat) (j : Nat) (mem : Memory) : Prop :=
  (∀ k, k < 8 * j → mem.read8 (ofN (out + k)) = 0) ∧
    ∀ p, (∀ k, k < 32 → p ≠ ofN (out + k)) → mem.read8 p = m0.read8 p

theorem MI_of_ZI {m0 : Memory} {out : Nat} {mem : Memory} (h : ZI m0 out 4 mem) : MI m0 out [] mem :=
  ⟨fun k hk => by rw [acc_nil]; exact h.1 k (by omega), h.2⟩

/-- A word outside `out` is the entry's. -/
theorem read64_out {m0 mem : Memory} {out : Nat} (h : ∀ p, (∀ k, k < 32 → p ≠ ofN (out + k)) → mem.read8 p = m0.read8 p)
    (a : Addr) (hap : ∀ i, i < 8 → ∀ k, k < 32 → a + ofN i ≠ ofN (out + k)) :
    mem.read64 a = m0.read64 a :=
  Ssz.RISCV64.Bytes.read64_eq m0 mem a fun i hi => h _ (hap i hi)

/-- A byte after a byte store. -/
theorem read8_write8 (mem : Memory) (a : Addr) (v : BitVec 8) (p : Addr) :
    (mem.write8 a v).read8 p = if p = a then v else mem.read8 p := Crypto.ARM64.Imported.read8_write8 mem a p v

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

theorem ofN_add (x k : Nat) : ofN x + ofN k = ofN (x + k) := (BitVec.ofNat_add x k).symm

theorem toNat_ofN {x : Nat} (h : x < 2 ^ 64) : (ofN x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofN_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ofN x = ofN y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofN hx, toNat_ofN hy] at this

/-- One step of the loop on the memory: `out[b] |= bit` with `b < 32`. -/
theorem MI_step {m0 : Memory} {out : Nat} {L : List Nat} {mem : Memory} (h : MI m0 out L mem) (hout : out + 32 ≤ 2 ^ 64)
    {p : Nat} (hp : p / 8 < 32) :
    MI m0 out (L ++ [p]) (mem.write8 (ofN (out + p / 8) + 0x0) (acc L (p / 8) ||| ((1 : BitVec 8) <<< (p % 8)))) := by
  constructor
  · intro k hk
    rw [read8_write8, acc_snoc, add0]
    by_cases e : k = p / 8
    · subst e
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun e' => e (by have := ofN_inj (by omega) (by omega) e'; omega)), if_neg (by omega), h.1 k hk]
  · intro q hq
    rw [read8_write8, if_neg, h.2 q hq]
    intro e
    exact hq (p / 8) hp (by rw [add0] at e; exact e)

/-- One zero word of `out`. -/
theorem ZI_step {m0 : Memory} {out j : Nat} {mem : Memory} (h : ZI m0 out j mem) (hout : out + 32 ≤ 2 ^ 64)
    (hA : out % 8 = 0) (hj : j < 4) {a : Addr} (ha : a = ofN out + ofN (8 * j)) :
    ZI m0 out (j + 1) (mem.write64 a 0) := by
  subst ha
  constructor
  · intro k hk
    by_cases hkj : k < 8 * j
    · rw [Ssz.RISCV64.Bytes.read8_write64_outside, h.1 k hkj]
      bv_omega
    · rw [Ssz.RISCV64.Bytes.read8_write64, if_pos (by bv_omega)]
      simp
  · intro p hp
    by_cases hn : (p - (ofN out + ofN (8 * j))).toNat < 8
    · exfalso
      have : p = ofN (out + (8 * j + (p - (ofN out + ofN (8 * j))).toNat)) := by bv_omega
      exact hp (8 * j + (p - (ofN out + ofN (8 * j))).toNat) (by omega) this
    · rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (by omega), h.2 p hp]

/-! ## Bit facts -/

/-- A byte or'ed in the register file and stored back. -/
theorem or_byte : ∀ x, x < 256 → ∀ k, k < 8 →
    ((BitVec.ofNat 8 x).zeroExtend 64 ||| ((1 : BitVec 64) <<< k)).setWidth 8 =
      BitVec.ofNat 8 x ||| ((1 : BitVec 8) <<< k) := by decide +kernel

theorem or_byte' (x : BitVec 8) (k : Nat) (hk : k < 8) :
    (x.zeroExtend 64 ||| ((1 : BitVec 64) <<< k)).setWidth 8 = x ||| ((1 : BitVec 8) <<< k) := by
  have := or_byte x.toNat x.isLt k hk
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem shr_ofN (x c : Nat) (hx : x < 2 ^ 64) : ofN x >>> c = ofN (x / 2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by have := Nat.div_le_self x (2 ^ c); omega), Nat.shiftRight_eq_div_pow]

theorem shl_ofN (x c : Nat) (hx : x < 2 ^ 64) : ofN x <<< c = ofN (x * 2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq]

theorem and7_ofN (x : Nat) (hx : x < 2 ^ 64) : ofN x &&& 7 = ofN (x % 8) := by
  apply BitVec.eq_of_toNat_eq
  have h : x &&& 7 = x % 8 := by
    have := Nat.and_two_pow_sub_one_eq_mod x 3
    simpa using this
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (7 : BitVec 64).toNat = 7 from rfl, h, Nat.mod_eq_of_lt (by omega : x % 8 < 2 ^ 64)]

theorem tkGeu (x y : Addr) : Branch.taken .geu x y = decide (y.toNat ≤ x.toNat) := by
  simp only [Branch.taken, BitVec.ult]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

/-! ## The entry facts -/

section
variable (m0 : Memory) (ctx node out : Nat)

/-- The three words of the header loads: `node.element`, `node.length`, `ctx.fields`. -/
def elemW : Addr := m0.read64 (ofN node + 0x10)
def lenW : Addr := m0.read64 (ofN node + 0x8)
def fldsW : Addr := m0.read64 (ofN ctx + 0x8)

/-- The first field record, and the end of the table, as the code computes them. -/
def Bw : Addr := (elemW m0 node <<< (5 : BitVec 6).toNat) + fldsW m0 ctx
def Ew : Addr := (lenW m0 node <<< (5 : BitVec 6).toNat) + Bw m0 ctx node

/-- The number of records. -/
def nrec : Nat := (lenW m0 node).toNat

/-- The `flags` word of record `i` and its layout position. -/
def flagsAt (i : Nat) : Addr := m0.read64 (Bw m0 ctx node + ofN (32 * i) + 0x18)
def posOf (i : Nat) : Nat := (flagsAt m0 ctx node i >>> (8 : BitVec 6).toNat).toNat

/-- The positions in record order. -/
def plist : List Nat := (List.range (nrec m0 node)).map (posOf m0 ctx node)

/-- What the loop needs of the entry. -/
structure Hyp : Prop where
  outA : out % 8 = 0
  outF : out + 32 ≤ 2 ^ 64
  cw8 : m0.canWrite (ofN out + 0x0) 8 = true ∧ m0.canWrite (ofN out + 0x8) 8 = true ∧
    m0.canWrite (ofN out + 0x10) 8 = true ∧ m0.canWrite (ofN out + 0x18) 8 = true
  cw1 : ∀ b, b < 32 → m0.canWrite (ofN (out + b) + 0x0) 1 = true
  cr1 : ∀ b, b < 32 → m0.canRead (ofN (out + b) + 0x0) 1 = true
  h1 : (ofN node + 0x10).toNat % 8 = 0 ∧ m0.canRead (ofN node + 0x10) 8 = true ∧
    ∀ i, i < 8 → ∀ k, k < 32 → ofN node + 0x10 + ofN i ≠ (ofN (out + k) : Addr)
  h2 : (ofN node + 0x8).toNat % 8 = 0 ∧ m0.canRead (ofN node + 0x8) 8 = true ∧
    ∀ i, i < 8 → ∀ k, k < 32 → ofN node + 0x8 + ofN i ≠ (ofN (out + k) : Addr)
  h3 : (ofN ctx + 0x8).toNat % 8 = 0 ∧ m0.canRead (ofN ctx + 0x8) 8 = true ∧
    ∀ i, i < 8 → ∀ k, k < 32 → ofN ctx + 0x8 + ofN i ≠ (ofN (out + k) : Addr)
  fFit : (Bw m0 ctx node).toNat + 32 * nrec m0 node < 2 ^ 64
  fAl : ∀ i, i < nrec m0 node → (Bw m0 ctx node + ofN (32 * i) + 0x18).toNat % 8 = 0
  fCr : ∀ i, i < nrec m0 node → m0.canRead (Bw m0 ctx node + ofN (32 * i) + 0x18) 8 = true
  fAp : ∀ i, i < nrec m0 node → ∀ j, j < 8 → ∀ k, k < 32 →
    Bw m0 ctx node + ofN (32 * i) + 0x18 + ofN j ≠ (ofN (out + k) : Addr)
  pos : ∀ i, i < nrec m0 node → posOf m0 ctx node i < 256

end

/-! ## Facts about the computed words -/

theorem ofN_toNat' (x : Addr) : ofN x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ofN x.isLt]

section
variable {m0 : Memory} {ctx node out : Nat}

theorem Ew_eq : Ew m0 ctx node = Bw m0 ctx node + ofN (32 * nrec m0 node) := by
  unfold Ew nrec
  have h : lenW m0 node <<< (5 : BitVec 6).toNat = ofN (32 * (lenW m0 node).toNat) := by
    have h5 : (5 : BitVec 6).toNat = 5 := rfl
    rw [← ofN_toNat' (lenW m0 node), shl_ofN _ _ (by have := (lenW m0 node).isLt; omega), h5,
      ofN_toNat' (lenW m0 node)]
    congr 1; omega
  rw [h, BitVec.add_comm]

/-- Record `i` and the end of the table. -/
theorem rec_toNat (H : Hyp m0 ctx node out) {i : Nat} (hi : i ≤ nrec m0 node) :
    (Bw m0 ctx node + ofN (32 * i)).toNat = (Bw m0 ctx node).toNat + 32 * i := by
  have := H.fFit
  rw [BitVec.toNat_add, toNat_ofN (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

end

/-! ## The loop -/

/-- The entry's registers that the code keeps: `x0`, the arguments, `ra`, `sp` and the
callee-saved registers. -/
def fixR (c : CPU) (ctx node out : Nat) : List (Nat × Addr) :=
  [(0, 0), (10, ofN ctx), (11, ofN node), (12, ofN out), (1, c.reg 1), (2, c.reg 2), (8, c.reg 8), (9, c.reg 9),
    (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21), (22, c.reg 22), (23, c.reg 23),
    (24, c.reg 24), (25, c.reg 25), (26, c.reg 26), (27, c.reg 27)]

/-- At the loop head (image offset 0x764): `t0` the record `i`, `t1` the end of the table. -/
def V (c : CPU) (m0 : Memory) (ctx node out : Nat) (i : Nat) : Regs :=
  regsOf ([(5, Bw m0 ctx node + ofN (32 * i)), (6, Ew m0 ctx node)] ++ fixR c ctx node out)

/-- The accesses of one iteration: record address `r`, byte address `ba`. -/
def accIter (base : Addr) (r ba : Addr) : List Access :=
  [.fetch (base + ofN 0x764) 4, .fetch (base + ofN 0x768) 4, .read (r + 0x18) .double,
    .fetch (base + ofN 0x76c) 4, .fetch (base + ofN 0x770) 4, .fetch (base + ofN 0x774) 2,
    .fetch (base + ofN 0x776) 4, .fetch (base + ofN 0x77a) 2, .fetch (base + ofN 0x77c) 4,
    .fetch (base + ofN 0x780) 4, .read (ba + 0x0) .byte, .fetch (base + ofN 0x784) 4,
    .fetch (base + ofN 0x788) 4, .write (ba + 0x0) .byte, .fetch (base + ofN 0x78c) 4,
    .fetch (base + ofN 0x790) 2]

section
variable {base : Addr} {m0 : Memory} {ctx node out : Nat}

/-- One iteration of the loop, for record `i`. -/
theorem iter (c : CPU) (H : Hyp m0 ctx node out) {i : Nat} (hi : i < nrec m0 node) :
    Run base m0 0x764 (V c m0 ctx node out i) (MI m0 out ((plist m0 ctx node).take i))
      0x764 (V c m0 ctx node out (i + 1)) (MI m0 out ((plist m0 ctx node).take (i + 1)))
      (accIter base (Bw m0 ctx node + ofN (32 * i)) (ofN (out + posOf m0 ctx node i / 8))) 13 [] := by
  have p256 : posOf m0 ctx node i < 256 := H.pos i hi
  have hr1 := rec_toNat H (i := i) (by omega)
  have hrn := rec_toNat H (i := nrec m0 node) (le_refl _)
  have hlt : (Bw m0 ctx node + ofN (32 * i)).toNat < (Ew m0 ctx node).toNat := by
    rw [Ew_eq, hr1, hrn]; omega
  have hL : (plist m0 ctx node)[i]'(by unfold plist; simp; exact hi) = posOf m0 ctx node i := by
    unfold plist; simp
  have take_s : (plist m0 ctx node).take (i + 1) = (plist m0 ctx node).take i ++ [posOf m0 ctx node i] := by
    rw [List.take_succ, List.getElem?_eq_getElem (by unfold plist; simp; exact hi), ← hL]
    simp
  generalize hq : flagsAt m0 ctx node i >>> (8 : BitVec 6).toNat = q at *
  generalize hp : posOf m0 ctx node i = p at *
  have hpq : q.toNat = p := by rw [← hp]; unfold posOf; rw [hq]
  have hb8 : p / 8 < 32 := by omega
  have qo : q = ofN p := by rw [← hpq, ofN_toNat']
  have byteA : (q >>> (3 : BitVec 6).toNat) + ofN out = ofN (out + p / 8) := by
    rw [qo, shr_ofN _ _ (by omega), ofN_add]
    congr 1; show p / 2 ^ 3 + out = _; omega
  have andA : q &&& 7 = ofN (p % 8) := by rw [qo]; exact and7_ofN _ (by omega)
  have shA : ((ofN (p % 8) : Addr).setWidth 6).toNat = p % 8 := by
    rw [BitVec.toNat_setWidth, toNat_ofN (by omega)]; omega
  have stepA : (Bw m0 ctx node + ofN (32 * i)) + 0x20 = Bw m0 ctx node + ofN (32 * (i + 1)) := by
    rw [BitVec.add_assoc, show (0x20 : Addr) = ofN 32 from rfl, ofN_add]
    congr 2
  have chain := ((((((((((
    brF (R := V c m0 ctx node out i) (M := MI m0 out ((plist m0 ctx node).take i)) (base := base)
      (m0 := m0) at_24 (by img) (by decide) rfl rfl
      (by rw [tkGeu]; exact decide_eq_false (Nat.not_le.mpr hlt))).trans
    (ld (b := 5) (dst := 7) (vb := Bw m0 ctx node + ofN (32 * i)) (imm := 0x18)
      (val := flagsAt m0 ctx node i) (listed := at_28) (hN := by img) (even := by decide)
      (hd0 := by decide) (hb := rfl) (al := H.fAl i hi) (cr := H.fCr i hi)
      (rv := fun mem hm => read64_out hm.2 _ (H.fAp i hi)))).trans
    (srli (c := (8 : BitVec 6)) (vx := flagsAt m0 ctx node i) (val := q)
      (listed := at_2c) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (he := hq))).trans
    (srli (c := (3 : BitVec 6)) (vx := q) (val := q >>> (3 : BitVec 6).toNat)
      (listed := at_30) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (he := rfl))).trans
    (add (vx := q >>> (3 : BitVec 6).toNat) (vy := ofN out) (val := ofN (out + p / 8))
      (listed := at_34) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (hy := rfl)
      (he := byteA))).trans
    (andi (vx := q) (val := ofN (p % 8)) (listed := at_36) (hN := by img)
      (even := by decide) (hd0 := by decide) (hx := rfl) (he := andA))).trans
    (li (listed := at_3a) (hN := by img) (even := by decide) (hd0 := by decide))).trans
    (sll (vx := 1) (vy := ofN (p % 8)) (val := (1 : Addr) <<< (p % 8))
      (listed := at_3c) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (hy := rfl)
      (he := by rw [shA]))).trans
    (lbu (vb := ofN (out + p / 8)) (val := (acc ((plist m0 ctx node).take i) (p / 8)).zeroExtend 64)
      (listed := at_40) (hN := by img) (even := by decide) (hd0 := by decide) (hb := rfl)
      (cr := H.cr1 (p / 8) hb8)
      (rv := fun mem hm => by rw [add0, hm.1 (p / 8) hb8]))).trans
    (orR (vx := (acc ((plist m0 ctx node).take i) (p / 8)).zeroExtend 64) (vy := (1 : Addr) <<< (p % 8))
      (val := (acc ((plist m0 ctx node).take i) (p / 8)).zeroExtend 64 ||| ((1 : Addr) <<< (p % 8)))
      (listed := at_44) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl)
      (hy := rfl) (he := rfl))).trans
    (sb (vb := ofN (out + p / 8))
      (vr := (acc ((plist m0 ctx node).take i) (p / 8)).zeroExtend 64 ||| ((1 : Addr) <<< (p % 8)))
      (M' := MI m0 out ((plist m0 ctx node).take (i + 1))) (listed := at_48)
      (hN := by img) (even := by decide) (hb := rfl) (hr := rfl) (cw := H.cw1 (p / 8) hb8)
      (hm := fun mem hm => by
        rw [take_s, or_byte' _ _ (by omega)]
        exact MI_step hm H.outF hb8))
  have chain2 := (chain.trans
    (addi (v := Bw m0 ctx node + ofN (32 * i)) (val := Bw m0 ctx node + ofN (32 * (i + 1)))
      (listed := at_4c) (hN := by img) (even := by decide) (hd0 := by decide) (hv := rfl)
      (he := stepA))).trans
    (jump (listed := at_50) (hN := by img) (even := by decide) (T := 0x764) (ht := by decide))
  refine Run.cast (Run.mono chain2 (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)) ?_ (by omega) rfl
  · unfold V fixR; wk
  · simp [accIter]

/-- The accesses of the loop from record `i`, then the final test. -/
def accLoop (base : Addr) (B : Addr) (out : Nat) : Nat → List Nat → List Access
  | _, [] => [.fetch (base + ofN 0x764) 4]
  | i, p :: ps => accIter base (B + ofN (32 * i)) (ofN (out + p / 8)) ++ accLoop base B out (i + 1) ps

/-- The loop from record `i` to its exit at offset 0x792. -/
theorem loop (c : CPU) (H : Hyp m0 ctx node out) :
    ∀ k i, i + k = nrec m0 node →
      Run base m0 0x764 (V c m0 ctx node out i) (MI m0 out ((plist m0 ctx node).take i))
        0x792 (V c m0 ctx node out (nrec m0 node)) (MI m0 out (plist m0 ctx node))
        (accLoop base (Bw m0 ctx node) out i ((plist m0 ctx node).drop i)) (13 * k + 1) [] := by
  have hlen : (plist m0 ctx node).length = nrec m0 node := by unfold plist; simp
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi' : i = nrec m0 node := by omega
    subst hi'
    have take_all : (plist m0 ctx node).take (nrec m0 node) = plist m0 ctx node := by
      rw [← hlen]; exact List.take_length
    have drop_all : (plist m0 ctx node).drop (nrec m0 node) = [] := by
      rw [← hlen]; exact List.drop_length
    refine Run.cast (Run.mono (brT (R := V c m0 ctx node out (nrec m0 node))
      (M := MI m0 out ((plist m0 ctx node).take (nrec m0 node))) (base := base) (m0 := m0) at_24 (by img)
      (by decide) rfl rfl (by rw [tkGeu, Ew_eq]; exact decide_eq_true (le_refl _)) (by decide))
      (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) (fun mem h => by rwa [take_all] at h)) ?_ rfl rfl
    rw [drop_all]; rfl
  | succ k ih =>
    intro i hi
    have hlt : i < nrec m0 node := by omega
    have it := iter (base := base) c H hlt
    have rest := ih (i + 1) (by omega)
    have hd : (plist m0 ctx node).drop i = posOf m0 ctx node i :: (plist m0 ctx node).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      unfold plist; simp
    refine Run.cast (it.trans rest) ?_ (by omega) rfl
    rw [hd]; simp [accLoop]

/-- The accesses from the entry to the loop head. -/
def accHead (base : Addr) (ctx node out : Nat) : List Access :=
  [.fetch (base + ofN 0x740) 4, .write (ofN out + 0x0) .double, .fetch (base + ofN 0x744) 4,
    .write (ofN out + 0x8) .double, .fetch (base + ofN 0x748) 4, .write (ofN out + 0x10) .double,
    .fetch (base + ofN 0x74c) 4, .write (ofN out + 0x18) .double, .fetch (base + ofN 0x750) 4,
    .read (ofN node + 0x10) .double, .fetch (base + ofN 0x754) 4, .read (ofN node + 0x8) .double,
    .fetch (base + ofN 0x758) 4, .read (ofN ctx + 0x8) .double, .fetch (base + ofN 0x75c) 2,
    .fetch (base + ofN 0x75e) 2, .fetch (base + ofN 0x760) 2, .fetch (base + ofN 0x762) 2]

/-- The code from the entry to the loop head: the four zero stores, the three header loads and the
table bounds. -/
theorem head (c : CPU) (H : Hyp m0 ctx node out) :
    Run base m0 0x740 (regsOf (fixR c ctx node out)) (ZI m0 out 0) 0x764 (V c m0 ctx node out 0) (MI m0 out [])
      (accHead base ctx node out) 11 [] := by
  have oa := H.outA
  have oF := H.outF
  have chain := (((((((((
    sdZ (b := 12) (vb := ofN out) (imm := 0x0) (M' := ZI m0 out 1) (base := base) (m0 := m0)
      (R := regsOf (fixR c ctx node out)) (M := ZI m0 out 0) (listed := at_0) (hN := by img) (even := by decide)
      (hb := rfl) (al := by bv_omega) (cw := H.cw8.1)
      (hm := fun mem h => ZI_step h H.outF H.outA (by decide) rfl)).trans
    (sdZ (b := 12) (vb := ofN out) (imm := 0x8) (M' := ZI m0 out 2) (listed := at_4) (hN := by img)
      (even := by decide) (hb := rfl) (al := by bv_omega) (cw := H.cw8.2.1)
      (hm := fun mem h => ZI_step h H.outF H.outA (by decide) rfl))).trans
    (sdZ (b := 12) (vb := ofN out) (imm := 0x10) (M' := ZI m0 out 3) (listed := at_8) (hN := by img)
      (even := by decide) (hb := rfl) (al := by bv_omega) (cw := H.cw8.2.2.1)
      (hm := fun mem h => ZI_step h H.outF H.outA (by decide) rfl))).trans
    (sdZ (b := 12) (vb := ofN out) (imm := 0x18) (M' := ZI m0 out 4) (listed := at_c) (hN := by img)
      (even := by decide) (hb := rfl) (al := by bv_omega) (cw := H.cw8.2.2.2)
      (hm := fun mem h => ZI_step h H.outF H.outA (by decide) rfl))).trans
    (ld (b := 11) (dst := 5) (vb := ofN node) (imm := 0x10) (val := elemW m0 node) (listed := at_10)
      (hN := by img) (even := by decide) (hd0 := by decide) (hb := rfl) (al := H.h1.1) (cr := H.h1.2.1)
      (rv := fun mem hm => read64_out hm.2 _ H.h1.2.2))).trans
    (ld (b := 11) (dst := 6) (vb := ofN node) (imm := 0x8) (val := lenW m0 node) (listed := at_14)
      (hN := by img) (even := by decide) (hd0 := by decide) (hb := rfl) (al := H.h2.1) (cr := H.h2.2.1)
      (rv := fun mem hm => read64_out hm.2 _ H.h2.2.2))).trans
    (ld (b := 10) (dst := 7) (vb := ofN ctx) (imm := 0x8) (val := fldsW m0 ctx) (listed := at_18)
      (hN := by img) (even := by decide) (hd0 := by decide) (hb := rfl) (al := H.h3.1) (cr := H.h3.2.1)
      (rv := fun mem hm => read64_out hm.2 _ H.h3.2.2))).trans
    (slli (c := (5 : BitVec 6)) (vx := elemW m0 node) (val := elemW m0 node <<< (5 : BitVec 6).toNat)
      (listed := at_1c) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (he := rfl))).trans
    (add (vx := elemW m0 node <<< (5 : BitVec 6).toNat) (vy := fldsW m0 ctx) (val := Bw m0 ctx node)
      (listed := at_1e) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (hy := rfl)
      (he := rfl))).trans
    (slli (c := (5 : BitVec 6)) (vx := lenW m0 node) (val := lenW m0 node <<< (5 : BitVec 6).toNat)
      (listed := at_20) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (he := rfl))
  have chain2 := chain.trans
    (add (vx := lenW m0 node <<< (5 : BitVec 6).toNat) (vy := Bw m0 ctx node) (val := Ew m0 ctx node)
      (listed := at_22) (hN := by img) (even := by decide) (hd0 := by decide) (hx := rfl) (hy := rfl)
      (he := rfl))
  refine Run.cast (Run.mono chain2 (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => MI_of_ZI h)) ?_ rfl rfl
  · unfold V fixR
    rw [show Bw m0 ctx node + ofN (32 * 0) = Bw m0 ctx node from by simp]
    wk
  · simp [accHead]

/-- The accesses of the whole run before the return. -/
def accAll (base : Addr) (m0 : Memory) (ctx node out : Nat) : List Access :=
  accHead base ctx node out ++ accLoop base (Bw m0 ctx node) out 0 (plist m0 ctx node) ++
    [.fetch (base + ofN 0x792) 2]

/-- The whole run up to the `ret`: the head, the loop and `li a0, 0`. -/
theorem runAll (c : CPU) (H : Hyp m0 ctx node out) :
    Run base m0 0x740 (regsOf (fixR c ctx node out)) (ZI m0 out 0) 0x794
      (Function.update (V c m0 ctx node out (nrec m0 node)) 10 (some 0)) (MI m0 out (plist m0 ctx node))
      (accAll base m0 ctx node out) (11 + (13 * nrec m0 node + 1) + 1) [] := by
  have lp := loop (base := base) c H (nrec m0 node) 0 (by omega)
  refine Run.cast (((head (base := base) c H).trans lp).trans
    (li (R := V c m0 ctx node out (nrec m0 node)) (M := MI m0 out (plist m0 ctx node)) (listed := at_52)
      (hN := by img) (even := by decide) (hd0 := by decide))) ?_ rfl rfl
  simp [accAll]

end

end Ssz.RISCV64.ssz_active_fields_word
