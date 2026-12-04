import SszProofs.RISCV64.Mem

/-! The COPY32 macro of asm/core/riscv64: 32 bytes from `src` to `dst` through
a6 and a7, as one segment of `runCall`:

    ld a6, 0(src); ld a7, 8(src); sd a6, 0(dst); sd a7, 8(dst)
    ld a6, 16(src); ld a7, 24(src); sd a6, 16(dst); sd a7, 24(dst) -/

namespace Ssz.RISCV64.Copy32

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt runCall)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)

def copyAcc (base : Addr) (N : Nat) (S D : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 N) 4, .read (S + 0) .double,
   .fetch (base + BitVec.ofNat 64 (N + 4)) 4, .read (S + 8) .double,
   .fetch (base + BitVec.ofNat 64 (N + 8)) 4, .write (D + 0) .double,
   .fetch (base + BitVec.ofNat 64 (N + 12)) 4, .write (D + 8) .double,
   .fetch (base + BitVec.ofNat 64 (N + 16)) 4, .read (S + 16) .double,
   .fetch (base + BitVec.ofNat 64 (N + 20)) 4, .read (S + 24) .double,
   .fetch (base + BitVec.ofNat 64 (N + 24)) 4, .write (D + 16) .double,
   .fetch (base + BitVec.ofNat 64 (N + 28)) 4, .write (D + 24) .double]

def copyWrites (m : Memory) (S D : Addr) : List (Addr × Addr) :=
  [(D + 0, m.read64 (S + 0)), (D + 8, m.read64 (S + 8)),
   (D + 16, m.read64 (S + 16)), (D + 24, m.read64 (S + 24))]

def Apart32 (S D : Addr) : Prop :=
  S.toNat + 32 ≤ 2 ^ 64 ∧ D.toNat + 32 ≤ 2 ^ 64 ∧ (S.toNat + 32 ≤ D.toNat ∨ D.toNat + 32 ≤ S.toNat)

theorem off_aligned {a : Addr} (k : Addr) (fit : a.toNat + 32 ≤ 2 ^ 64) (al : a.toNat % 8 = 0)
    (hk : k.toNat ≤ 24) (h8 : k.toNat % 8 = 0) : (a + k).toNat % 8 = 0 := by
  bv_omega

theorem off_read {m : Memory} {a : Addr} (k : Addr) (hk : k.toNat ≤ 24) (fit : a.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ i < 32, m.canRead (a + BitVec.ofNat 64 i) 1 = true) : m.canRead (a + k) 8 = true := by
  apply Ssz.RISCV64.Mem.canRead_from
  intro i hi
  have e : a + k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k.toNat + i) := by bv_omega
  rw [e]; exact h _ (by omega)

theorem off_write {m : Memory} {a : Addr} (k : Addr) (hk : k.toNat ≤ 24) (fit : a.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ i < 32, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) : m.canWrite (a + k) 8 = true := by
  apply Ssz.RISCV64.Mem.canWrite_from
  intro i hi
  have e : a + k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k.toNat + i) := by bv_omega
  rw [e]; exact h _ (by omega)

theorem off_apart {S D : Addr} (ap : Apart32 S D) (j k : Addr) (hj : j.toNat ≤ 24) (hk : k.toNat ≤ 24)
    {i : Nat} (hi : i < 8) : 8 ≤ (S + j + BitVec.ofNat 64 i - (D + k)).toNat := by
  obtain ⟨f1, f2, a⟩ := ap
  bv_omega

theorem regKeep {u v : CPU} {r : Reg} {val : Addr}
    (hv : ∀ y, v.reg y = if y = 0 then 0 else if y = r then val else u.reg y) (x : Reg) (h : x ≠ r) :
    v.reg x = u.reg x := by
  rw [hv]
  by_cases z : x = 0
  · subst z; simp [CPU.reg]
  · rw [if_neg z, if_neg h]

theorem regSet {u v : CPU} {r : Reg} {val : Addr} (nz : r ≠ 0)
    (hv : ∀ y, v.reg y = if y = 0 then 0 else if y = r then val else u.reg y) : v.reg r = val := by
  rw [hv, if_neg nz, if_pos rfl]

theorem pcN {t : CPU} {base : Addr} {a b : Nat} (h : t.pc = base + BitVec.ofNat 64 a) (e : a = b) :
    t.pc = base + BitVec.ofNat 64 b := by rw [h, e]

section
variable {base : Addr} {m0 : Memory} {s : CPU} {N : Nat}

theorem copy32 {src dst : Reg} (d : Nat) (placed : Placed base m0) (auth : Auth m0 s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + 32 ≤ imageSpan) (even : N % 2 = 0)
    (srcOk : src ≠ 16 ∧ src ≠ 17) (dstOk : dst ≠ 16 ∧ dst ≠ 17)
    (l0 : localAt N = some (.base (.scalar ⟨.load .double 16 src 0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.scalar ⟨.load .double 17 src 8, 4⟩)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .double 16 dst 0, 4⟩)))
    (l3 : localAt (N + 12) = some (.base (.scalar ⟨.store .double 17 dst 8, 4⟩)))
    (l4 : localAt (N + 16) = some (.base (.scalar ⟨.load .double 16 src 16, 4⟩)))
    (l5 : localAt (N + 20) = some (.base (.scalar ⟨.load .double 17 src 24, 4⟩)))
    (l6 : localAt (N + 24) = some (.base (.scalar ⟨.store .double 16 dst 16, 4⟩)))
    (l7 : localAt (N + 28) = some (.base (.scalar ⟨.store .double 17 dst 24, 4⟩)))
    (ap : Apart32 (s.reg src) (s.reg dst))
    (alS : (s.reg src).toNat % 8 = 0) (alD : (s.reg dst).toNat % 8 = 0)
    (canR : ∀ i < 32, m0.canRead (s.reg src + BitVec.ofNat 64 i) 1 = true)
    (canW : ∀ i < 32, m0.canWrite (s.reg dst + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Seg base m0 s d t d (copyAcc base N (s.reg src) (s.reg dst)) 8 [] ∧
      t.pc = base + BitVec.ofNat 64 (N + 32) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → t.reg x = s.reg x) ∧
      t.mem = writes s.mem (copyWrites s.mem (s.reg src) (s.reg dst)) := by
  have f1 := ap.1
  have f2 := ap.2.1
  have rS : ∀ k : Addr, k.toNat ≤ 24 → m0.canRead (s.reg src + k) 8 = true := fun k hk => off_read k hk f1 canR
  have wD : ∀ k : Addr, k.toNat ≤ 24 → m0.canWrite (s.reg dst + k) 8 = true := fun k hk => off_write k hk f2 canW
  have aS : ∀ k : Addr, k.toNat ≤ 24 → k.toNat % 8 = 0 → (s.reg src + k).toNat % 8 = 0 :=
    fun k hk h8 => off_aligned k f1 alS hk h8
  have aD : ∀ k : Addr, k.toNat ≤ 24 → k.toNat % 8 = 0 → (s.reg dst + k).toNat % 8 = 0 :=
    fun k hk h8 => off_aligned k f2 alD hk h8
  have n16 : (16 : Reg) ≠ 0 := by decide
  have n17 : (17 : Reg) ≠ 0 := by decide
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.ld (N := N) (k := 4) d placed auth pc (by omega) even l0
    (aS 0 (by decide) (by decide)) (rS 0 (by decide))
  have s1 : t1.reg src = s.reg src := regKeep r1 src srcOk.1
  have d1 : t1.reg dst = s.reg dst := regKeep r1 dst dstOk.1
  obtain ⟨t2, g2, p2, r2, m2⟩ := Ssz.RISCV64.Ops.ld (N := N + 4) (k := 4) d placed g1.auth p1 (by omega)
    (by omega) l1 (by rw [s1]; exact aS 8 (by decide) (by decide)) (by rw [s1]; exact rS 8 (by decide))
  have s2 : t2.reg src = s.reg src := (regKeep r2 src srcOk.2).trans s1
  have d2 : t2.reg dst = s.reg dst := (regKeep r2 dst dstOk.2).trans d1
  have v2a : t2.reg 16 = s.mem.read64 (s.reg src + 0) := by
    rw [regKeep r2 16 (by decide), regSet n16 r1]
  have v2b : t2.reg 17 = s.mem.read64 (s.reg src + 8) := by rw [regSet n17 r2, m1, s1]
  obtain ⟨t3, g3, p3, r3, m3⟩ := Ssz.RISCV64.Ops.sd (N := N + 8) (k := 4) d placed g2.auth (pcN p2 (by omega))
    (by omega) (by omega) l2 (by rw [d2]; exact aD 0 (by decide) (by decide)) (by rw [d2]; exact wD 0 (by decide))
  obtain ⟨t4, g4, p4, r4, m4⟩ := Ssz.RISCV64.Ops.sd (N := N + 12) (k := 4) d placed g3.auth (pcN p3 (by omega))
    (by omega) (by omega) l3 (by rw [r3, d2]; exact aD 8 (by decide) (by decide))
    (by rw [r3, d2]; exact wD 8 (by decide))
  have m4' : t4.mem = writes s.mem [(s.reg dst + 0, s.mem.read64 (s.reg src + 0)),
      (s.reg dst + 8, s.mem.read64 (s.reg src + 8))] := by
    rw [m4, m3, m2, m1, r3, r3, d2, v2a, v2b]; rfl
  have s4 : t4.reg src = s.reg src := by rw [r4, r3, s2]
  have d4 : t4.reg dst = s.reg dst := by rw [r4, r3, d2]
  have mid : ∀ k : Addr, k.toNat ≤ 24 → 16 ≤ k.toNat →
      t4.mem.read64 (s.reg src + k) = s.mem.read64 (s.reg src + k) := by
    intro k hk hk'
    rw [m4']
    apply Ssz.RISCV64.Mem.writes_read64_outside
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact off_apart ap k 0 hk (by decide) hi
    · exact off_apart ap k 8 hk (by decide) hi
  obtain ⟨t5, g5, p5, r5, m5⟩ := Ssz.RISCV64.Ops.ld (N := N + 16) (k := 4) d placed g4.auth (pcN p4 (by omega))
    (by omega) (by omega) l4 (by rw [s4]; exact aS 16 (by decide) (by decide)) (by rw [s4]; exact rS 16 (by decide))
  have s5 : t5.reg src = s.reg src := (regKeep r5 src srcOk.1).trans s4
  have d5 : t5.reg dst = s.reg dst := (regKeep r5 dst dstOk.1).trans d4
  obtain ⟨t6, g6, p6, r6, m6⟩ := Ssz.RISCV64.Ops.ld (N := N + 20) (k := 4) d placed g5.auth p5
    (by omega) (by omega) l5 (by rw [s5]; exact aS 24 (by decide) (by decide)) (by rw [s5]; exact rS 24 (by decide))
  have d6 : t6.reg dst = s.reg dst := (regKeep r6 dst dstOk.2).trans d5
  have v6a : t6.reg 16 = s.mem.read64 (s.reg src + 16) := by
    rw [regKeep r6 16 (by decide), regSet n16 r5, s4]; exact mid 16 (by decide) (by decide)
  have v6b : t6.reg 17 = s.mem.read64 (s.reg src + 24) := by
    rw [regSet n17 r6, m5, s5]; exact mid 24 (by decide) (by decide)
  obtain ⟨t7, g7, p7, r7, m7⟩ := Ssz.RISCV64.Ops.sd (N := N + 24) (k := 4) d placed g6.auth (pcN p6 (by omega))
    (by omega) (by omega) l6 (by rw [d6]; exact aD 16 (by decide) (by decide)) (by rw [d6]; exact wD 16 (by decide))
  obtain ⟨t8, g8, p8, r8, m8⟩ := Ssz.RISCV64.Ops.sd (N := N + 28) (k := 4) d placed g7.auth (pcN p7 (by omega))
    (by omega) (by omega) l7 (by rw [r7, d6]; exact aD 24 (by decide) (by decide))
    (by rw [r7, d6]; exact wD 24 (by decide))
  refine ⟨t8, ?_, pcN p8 (by omega), ?_, ?_⟩
  · refine (g1.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8).cast ?_ rfl rfl
    rw [s1, d2, r3, d2, s4, s5, d6, r7, d6]
    rfl
  · intro x h16 h17
    rw [r8, r7, regKeep r6 x h17, regKeep r5 x h16, r4, r3, regKeep r2 x h17, regKeep r1 x h16]
  · rw [m8, m7, m6, m5, m4']
    simp only [r7, d6, v6a, v6b, copyWrites, ← Ssz.RISCV64.Mem.writes_snoc, List.cons_append, List.nil_append]

end

/-! ## The copied bytes -/

theorem writes_read8_at (m m' : Memory) (l1 l2 : List (Addr × Addr)) (a b : Addr) {r : Nat} (hr : r < 8)
    (apart : ∀ w ∈ l2, 8 ≤ (a + BitVec.ofNat 64 r - w.1).toNat) :
    (writes m (l1 ++ (a, m'.read64 b) :: l2)).read8 (a + BitVec.ofNat 64 r) = m'.read8 (b + BitVec.ofNat 64 r) := by
  rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_cons,
    Ssz.RISCV64.Mem.writes_read8_outside l2 _ _ apart, Ssz.RISCV64.Bytes.read8_write64,
    Ssz.RISCV64.Bytes.offset_toNat a (by omega), if_pos hr, Ssz.RISCV64.Bytes.read64_byte _ _ _ hr]

/-- Byte `i` of the destination is byte `i` of the source. -/
theorem copy_read8_in (m : Memory) (S D : Addr) (fit : D.toNat + 32 ≤ 2 ^ 64) {i : Nat} (hi : i < 32) :
    (writes m (copyWrites m S D)).read8 (D + BitVec.ofNat 64 i) = m.read8 (S + BitVec.ofNat 64 i) := by
  have sh : ∀ (a : Addr) (k : Nat) r, k ≤ 24 → a + BitVec.ofNat 64 (k + r) = a + BitVec.ofNat 64 k + BitVec.ofNat 64 r := by
    intro a k r _; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have ap : ∀ (j k : Addr) r, j.toNat ≤ 24 → k.toNat ≤ 24 → j.toNat + 8 ≤ k.toNat → r < 8 →
      8 ≤ (D + j + BitVec.ofNat 64 r - (D + k)).toNat := by
    intro j k r hj hk h hr; bv_omega
  unfold copyWrites
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h
  · rw [show i = 0 + i by omega, sh D 0 _ (by omega), sh S 0 _ (by omega)]
    exact writes_read8_at m m [] _ _ _ h (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      exacts [ap 0 8 i (by decide) (by decide) (by decide) h, ap 0 16 i (by decide) (by decide) (by decide) h,
        ap 0 24 i (by decide) (by decide) (by decide) h])
  · rw [show i = 8 + (i - 8) by omega, sh D 8 _ (by omega), sh S 8 _ (by omega)]
    exact writes_read8_at m m [_] _ _ _ (by omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [ap 8 16 _ (by decide) (by decide) (by decide) (by omega), ap 8 24 _ (by decide) (by decide) (by decide) (by omega)])
  · rw [show i = 16 + (i - 16) by omega, sh D 16 _ (by omega), sh S 16 _ (by omega)]
    exact writes_read8_at m m [_, _] _ _ _ (by omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl; exact ap 16 24 _ (by decide) (by decide) (by decide) (by omega))
  · rw [show i = 24 + (i - 24) by omega, sh D 24 _ (by omega), sh S 24 _ (by omega)]
    exact writes_read8_at m m [_, _, _] _ _ _ (by omega) (by simp)

/-- Bytes outside the destination keep their value. -/
theorem copy_read8_out (m : Memory) (S D p : Addr) (fit : D.toNat + 32 ≤ 2 ^ 64)
    (h : ¬(D.toNat ≤ p.toNat ∧ p.toNat < D.toNat + 32)) :
    (writes m (copyWrites m S D)).read8 p = m.read8 p := by
  apply Ssz.RISCV64.Mem.writes_read8_outside
  intro w hw
  simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> bv_omega

end Ssz.RISCV64.Copy32
