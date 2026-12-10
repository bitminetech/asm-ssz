import SszProofs.ARM64.ssz_build_proof.Piece

/-!
`ssz_build_proof` label 31 (3636 to 3648): `t` := `D − used`; `t` = 0 ends the pass (label
70, 4364); else the level's `mixin` picks the mixin turn (3652) or the tree (label 35,
3808). `seg31`. Also the steps that keep `Cr`: a register step off X19..X28
(`Cr.regOut`) and a jump (`Cr.jump`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The `valueLevel` of node `i` in slot `s`. -/
abbrev refL (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : Level :=
  Ssz.Reference.valueLevel (descriptorAt m a.type) m i s

theorem ofNat_sub64 {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem ofNat_eq0 {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [toNat_ofNat_lt hx] at this; simpa using this
  · intro h; rw [h]

/-- A level word: the load of `lv + k`. -/
theorem lv_read (t : State) (lv k : Nat) :
    t.mem.read64 (BitVec.ofNat 64 lv + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (u64At (fun p => t.mem.read8 p) (lv + k)) := by
  rw [ofNat_add64, read64_u64At _ t.mem (fun _ => rfl)]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Cr.regOut (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t u : State} (c : Cr e m a P lv w i s used acc t)
    (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) {o : Nat} {rd : BitVec 5} {v : BitVec 64}
    (r : RegOut e.base o t u rd v) (hr : rd.toNat < 19 ∨ 28 < rd.toNat) : Cr e m a P lv w i s used acc u :=
  Cr.of_same he A c cu (fun j h1 h2 => r.other j (fun h => by subst h; omega)) (fun p _ => by rw [r.mem])

theorem Cr.jump (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t u : State} (c : Cr e m a P lv w i s used acc t)
    (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) {d : Nat} (r : JumpOut e.base d t u) :
    Cr e m a P lv w i s used acc u :=
  Cr.of_same he A c cu (fun j _ _ => r.regs j) (fun p _ => by rw [r.mem])

theorem Cr.flag (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t u : State} (c : Cr e m a P lv w i s used acc t)
    (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) {o : Nat} {ps : PState} (r : FlagOut e.base o t u ps) :
    Cr e m a P lv w i s used acc u :=
  Cr.of_same he A c cu (fun j _ _ => r.regs j) (fun p _ => by rw [r.mem])

/-- The level word `lv + k` (`k + 8 ≤ 96`): its permissions and its `OK` read. -/
theorem lv_perm (he : entry m a) (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t : State} (c : Cr e m a P lv w i s used acc t) {k : Nat} (hk : k + 8 ≤ 96) :
    t.mem.canRead (BitVec.ofNat 64 (lv + k)) 8 = true ∧
      ∀ base o, OK e m a (aev base o (S0 e.state) false (BitVec.ofNat 64 (lv + k))) := by
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have hf := (scr_fit he).1
  refine ⟨(perm8 A c.ctx (scr_hi he (by omega) (by omega))).1, fun base o => ok_rdw A (by omega) fun p hp => ?_⟩
  right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega

/-- Label 31: `t` = 0 ends the pass; else the mixin turn or the tree. -/
theorem seg31 (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t : State} (h : At31 e m a P lv w i s used acc t) :
    (used = dN m a ∧ ∃ u, Piece e m a 2 t u ∧ Cr e m a P lv w i s used acc u ∧
        u.pc = e.base + BitVec.ofNat 64 4364) ∨
      (used < dN m a ∧ (refL m a i s).mixin = 0 ∧ ∃ u, Piece e m a 4 t u ∧ Cr e m a P lv w i s used acc u ∧
        u.pc = e.base + BitVec.ofNat 64 3808) ∨
      (used < dN m a ∧ (refL m a i s).mixin ≠ 0 ∧ ∃ u, Piece e m a 4 t u ∧ Cr e m a P lv w i s used acc u ∧
        u.pc = e.base + BitVec.ofNat 64 3652 ∧ u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) ∧
        u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin) := by
  have c := h.cr
  have dl := dN_lt h0
  have ul := c.usedLe
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx h.pc (by decide) i3636 (by decide) (by decide)
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have x9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  have p1 : Piece e m a 1 t u1 := Piece.one s1 (ok_pev A)
  by_cases hu : used = dN m a
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4364) c1 r1.pc (by decide) i3640 (by decide)
      (by rw [x9, hu, Nat.sub_self])
    exact Or.inl ⟨hu, u2, p1.trans (Piece.one s2 (ok_pev A)), Cr.jump he A cr1 c2 j2, j2.pc⟩
  have hlt : used < dN m a := by omega
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i3640
    (by rw [x9]; exact fun h => absurd ((ofNat_eq0 (by omega)).mp h) (by omega))
  have cr2 := Cr.jump he A cr1 c2 j2
  have x20 : u2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr2.x20
  obtain ⟨pr, okr⟩ := lv_perm he A cr2 (k := 48) (by omega)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2 j2.pc (by decide) i3644 (by decide) (by decide)
    (by rw [x20, ofNat_add64]; exact pr)
  rw [x20, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl] at s3 r3
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).mixin := by
    rw [r3.val, lv_read, (lv_fields cr2.st).2.2.2.1]
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields cr2.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have p3 : Piece e m a 3 t u3 :=
    (p1.trans (Piece.one s2 (ok_pev A))).trans (Piece.one s3 (by rw [ofNat_add64]; exact okr _ _))
  by_cases hm : (refL m a i s).mixin = 0
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_cbz_taken (ret := ret e) (d := 3808) c3 r3.pc (by decide) i3648 (by decide)
      (by rw [x10, hm])
    exact Or.inr (Or.inl ⟨hlt, hm, u4, p3.trans (Piece.one s4 (ok_pev A)), Cr.jump he A cr3 c4 j4, j4.pc⟩)
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_cbz_next (ret := ret e) c3 r3.pc (by decide) i3648
      (by rw [x10]; exact fun h => hm ((ofNat_eq0 ml).mp h))
    refine Or.inr (Or.inr ⟨hlt, hm, u4, p3.trans (Piece.one s4 (ok_pev A)), Cr.jump he A cr3 c4 j4, j4.pc, ?_⟩)
    refine ⟨by rw [j4.regs, r3.other 9#5 (by decide), j2.regs, x9], by rw [j4.regs, x10]⟩

end

end Ssz.ARM64.ssz_build_proof
