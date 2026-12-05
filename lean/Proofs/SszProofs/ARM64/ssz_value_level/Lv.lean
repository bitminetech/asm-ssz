import SszProofs.ARM64.ssz_value_level.Step

/-!
The ten u64 fields of a `Level` at `L` in the imported memory (`fld`), the
stores that set one field and keep the others (`lv_store`), and the load and
store steps of a stretch whose writes stay in the first 80 bytes of the
`Level`:

- `RdOk s W a`: the 8 bytes at `a` are readable in `s` and outside `W`, so a
  load reads the value of `s`;
- `step_ld`: a load of such a u64;
- `step_st`: a store of one `Level` field.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut)

set_option maxRecDepth 100000

/-- Field `k` of the `Level` at `L`. -/
def fld (m : Arm64.Memory) (L : BitVec 64) (k : Nat) : BitVec 64 := m.read64 (L + BitVec.ofNat 64 (8 * k))

/-- The ten fields of the `Level` at `L` are `G 0`, …, `G 9`. -/
def LvHolds (m : Arm64.Memory) (L : BitVec 64) (G : Nat → BitVec 64) : Prop := ∀ k, k < 10 → fld m L k = G k

theorem lv_store {m : Arm64.Memory} {L : BitVec 64} {G : Nat → BitVec 64} (k : Nat) (v : BitVec 64) (hk : k < 10)
    (h : LvHolds m L G) : LvHolds (m.write64 (L + BitVec.ofNat 64 (8 * k)) v) L (Function.update G k v) := by
  intro j hj
  unfold fld
  by_cases e : j = k
  · subst e; rw [read64_write64_same, Function.update_self]
  · rw [Function.update_of_ne e, read64_write64_sep _ _ _ _ (sep8_offsets L (8 * k) (8 * j) (by omega)
      (by omega) (by omega))]
    exact h j hj

theorem read_xzr (t : State) : t.readReg64 .xzr = 0#64 := rfl

theorem within_shift_n {a p : BitVec 64} {c n : Nat} (hc : c + 8 ≤ n) (hn : n < 2 ^ 63)
    (h : Within (a + BitVec.ofNat 64 c) 8 p) : Within a n p := by
  unfold Within at *
  have e : p - a = BitVec.ofNat 64 c + (p - (a + BitVec.ofNat 64 c)) := by
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The 8 bytes at `a` are readable at entry and outside `W`. -/
def RdOk (s : State) (W : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  (∀ i, i < 8 → s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) ∧ ∀ p, Within a 8 p → ¬W p

theorem rd_val {t : State} (c : Ctx base sha s F W t) {a : BitVec 64} (ok : RdOk s W a) :
    t.mem.read64 a = s.mem.read64 a :=
  read64_congr fun i hi => c.same _ (ok.2 _ (within_offset a i 8 hi (by omega)))

theorem rd_perm {t : State} (c : Ctx base sha s F W t) {a : BitVec 64} (ok : RdOk s W a) :
    t.mem.canRead a 8 = true :=
  caller_read_of_bytes _ _ _ fun i hi => (c.keep _).1 (ok.1 i hi)

/-- A load of a u64 that holds its entry value. -/
theorem step_ld {t : State} {o : Nat} {rd b : BitVec 5} {off A : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (hb : t.readReg64 (.gpr b) = A) (ok : RdOk s W (A + off)) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (A + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (s.mem.read64 (A + off)) := by
  rw [← hb] at ok ⊢
  obtain ⟨u, h, cu, r⟩ := step_ldr (ret := ret) c pc ho code hF h31 (rd_perm c ok)
  rw [rd_val c ok] at r
  exact ⟨u, h, cu, r⟩

/-- The `Level` writes: the first 80 bytes at `L`. -/
def WL (L : BitVec 64) (p : BitVec 64) : Prop := Within L 80 p

/-- A store of field `k` of the `Level` at `L` (X3 in `s`), the only writes of the stretch. -/
theorem step_st {t : State} {o k : Nat} {rt : Reg} {off L : BitVec 64} {G : Nat → BitVec 64}
    (c : Ctx base sha s F (WL L) t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 rt (.Offset (.gpr 3#5) off))) (h3 : t.readReg64 (.gpr 3#5) = L)
    (hoff : off = BitVec.ofNat 64 (8 * k)) (hk : k < 10)
    (perm : ∀ p, Within L 80 p → s.mem.canWrite p 1 = true) (lv : LvHolds t.mem L G) :
    ∃ u, Seg base sha ret t u [aev base o s.sp true (L + off)] ∧ Ctx base sha s F (WL L) u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      u.pstate = t.pstate ∧ LvHolds u.mem L (Function.update G k (t.readReg64 rt)) := by
  have region : ∀ p, Within (t.readReg64 (.gpr 3#5) + off) 8 p → WL L p := by
    intro p hp
    rw [h3, hoff] at hp
    exact within_shift_n (c := 8 * k) (by omega) (by omega) hp
  have wr : t.mem.canWrite (t.readReg64 (.gpr 3#5) + off) 8 = true := by
    apply caller_write_of_bytes
    intro i hi
    rw [(c.keep _).2]
    apply perm
    rw [h3, hoff, add_lit]
    exact within_offset L (8 * k + i) 80 (by omega) (by omega)
  obtain ⟨u, h, cu, upc, umem, uregs, ups⟩ := step_str (ret := ret) c pc ho code wr region
  rw [h3] at h umem
  refine ⟨u, h, cu, upc, uregs, ups, ?_⟩
  rw [umem, hoff]
  exact lv_store k _ hk lv

end Ssz.ARM64.ssz_value_level
