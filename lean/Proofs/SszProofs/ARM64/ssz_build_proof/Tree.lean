import SszProofs.ARM64.ssz_build_proof.MixR

/-!
`ssz_build_proof`: the tree of a level (labels 35 and 36). `At36`: the state at label 36
(7608) after `step` turns down the tree, `q` the path so far, `accT` the nodes of these
turns; `loop` ties the rest of the run to `treeLoop`. `tree35`: label 35 (7584 to 7604)
stores `T` = `D − used`, the depth, `q` = 0 and `step` = 0, then label 36.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The subtree roots of the level of node `i` in slot `s`, as `proofLevels` takes them. -/
abbrev sibF (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : Nat → Nat → ByteArray :=
  Ssz.Reference.subtreeRoot (descriptorAt m a.type) m (Ssz.Reference.valueFuel (descriptorAt m a.type)) (refL m a i s)

theorem refL_depth (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : (refL m a i s).depth ≤ 64 := by
  rw [Ssz.Proofs.Reference.SubtreeContract.valueLevel_depth, ← Ssz.Proofs.Reference.ValueLevelWalk.levelDepth_eq]
  exact Ssz.Proofs.Reference.MerkleWalkBounds.levelDepth_le _ _

/-- The state at label 36. -/
structure At36 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc0 : List ByteArray) (T step q : Nat) (accT : List ByteArray) (t : State) : Prop where
  cr : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) t
  pc : t.pc = e.base + BitVec.ofNat 64 7608
  wT : t.mem.read64 (S0 e.state + BitVec.ofNat 64 176) = BitVec.ofNat 64 T
  wD : t.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 (refL m a i s).depth
  wq : t.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 q
  ws : t.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 step
  hT : used0 + T = dN m a
  sT : step ≤ T
  sD : step ≤ (refL m a i s).depth
  qlt : q < 2 ^ step
  loop : Ssz.Reference.treeLoop (sibF m a i s) (index m a) T (refL m a i s).depth step q accT =
    Ssz.Reference.treeLoop (sibF m a i s) (index m a) T (refL m a i s).depth 0 0 []

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Two locals apart by 8 bytes or more. -/
theorem fsep (A : Adm e m a) {c d : Nat} (hc : c + 8 ≤ 192) (hd : d + 8 ≤ 192) (h : c + 8 ≤ d ∨ d + 8 ≤ c) :
    Sep8 (S0 e.state + BitVec.ofNat 64 c) (S0 e.state + BitVec.ofNat 64 d) := by
  have e1 := S0_add A (k := c) (by omega)
  have e2 := S0_add A (k := d) (by omega)
  have := e.state.sp.isLt
  have r := room A
  apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

/-- A local store under `Ctx`. -/
theorem fstoreC (A : Adm e m a) {t : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    {o k : Nat} {rt : Reg} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (pc : t.pc = e.base + BitVec.ofNat 64 o) (h1 : 96 ≤ k) (hk : k + 8 ≤ 192) :
    ∃ u, Piece e m a 1 t u ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u ∧
      u.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (t.readReg64 rt) ∧
      ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  have hsp : t.sp = S0 e.state := c.sp
  obtain ⟨u, s1, c1, pc1, m1, g1, _⟩ := hstep_str_sp (ret := ret e) c pc ho code
    (by rw [hsp]; exact al0 A) (by rw [hsp, hoff]; exact (fperm A c hk).2)
    (by rw [hsp, hoff]; exact fwall A h1 hk)
  rw [hsp, hoff] at m1 s1
  exact ⟨u, Piece.one s1 (ok_frame A hk), c1, pc1, m1, g1⟩

/-- A local store from `Cr`. -/
theorem fstore (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t : State}
    (c : Cr e m a P lv w i s used acc t) {o k : Nat} {rt : Reg} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (pc : t.pc = e.base + BitVec.ofNat 64 o) (h1 : 96 ≤ k) (hk : k + 8 ≤ 192) (hk2 : k + 8 ≤ 152 ∨ 160 ≤ k) :
    ∃ u, Piece e m a 1 t u ∧ Cr e m a P lv w i s used acc u ∧ u.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (t.readReg64 rt) ∧
      ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  obtain ⟨u, p1, c1, pc1, m1, g1⟩ := fstoreC A c.ctx ho code hoff pc h1 hk
  exact ⟨u, p1, Cr.fstore he A big c c1 h1 hk hk2 m1 g1, pc1, m1, g1⟩

/-- A local load under `Ctx`. -/
theorem fload (A : Adm e m a) {t : State} {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W t)
    {o k : Nat} {rd : BitVec 5} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) (pc : t.pc = e.base + BitVec.ofNat 64 o) (hk : k + 8 ≤ 192) :
    ∃ u, Piece e m a 1 t u ∧ Ctx e.base e.sha (s0 e.state) F18 W u ∧
      RegOut e.base o t u rd (t.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) := by
  have hsp : t.sp = S0 e.state := c.sp
  obtain ⟨u, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) c pc ho code hF h31
    (by rw [hsp]; exact al0 A) (by rw [hsp, hoff]; exact (fperm A c hk).1)
  rw [hsp, hoff] at s1 r1
  exact ⟨u, Piece.one s1 (ok_frame A hk), c1, r1⟩

/-- Label 35: the tree of the level starts. -/
theorem tree35 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : State}
    (c : Cr e m a P lv w i s used acc u) (pc : u.pc = e.base + BitVec.ofNat 64 7584) :
    ∃ g, Piece e m a 6 u g ∧ At36 e m a P lv w i s used acc (dN m a - used) 0 0 [] g := by
  have dl := dN_lt h0
  have ul := c.usedLe
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  obtain ⟨u1, s1, c1, r1⟩ := hstep_subr (ret := ret e) c.ctx pc (by decide) i7584 (by decide) (by decide)
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (dN m a - used) := by
    rw [r1.val, c.x26, c.x27, dW_val he A h0, ofNat_sub64 ul (by omega)]
  obtain ⟨u2, p2, cr2, pc2, m2, g2⟩ := fstore he A big cr1 (k := 176) (by decide) i7588 rfl r1.pc (by omega)
    (by omega) (by omega)
  rw [v9] at m2
  have x20 : u2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr2.x20
  obtain ⟨pr, okr⟩ := lv_perm he A cr2 (k := 40) (by omega)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) cr2.ctx pc2 (by decide) i7592 (by decide) (by decide)
    (by rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]; exact pr)
  rw [x20, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] at s3 r3
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (refL m a i s).depth := by
    rw [r3.val, lv_read, (lv_fields cr2.st).2.2.1]
  obtain ⟨u4, p4, cr4, pc4, m4, g4⟩ := fstore he A big cr3 (k := 184) (by decide) i7596 rfl r3.pc (by omega)
    (by omega) (by omega)
  rw [v10] at m4
  obtain ⟨u5, p5, cr5, pc5, m5, g5⟩ := fstore he A big cr4 (k := 160) (by decide) i7600 rfl pc4 (by omega)
    (by omega) (by omega)
  obtain ⟨u6, p6, cr6, pc6, m6, g6⟩ := fstore he A big cr5 (k := 168) (by decide) i7604 rfl pc5 (by omega)
    (by omega) (by omega)
  rw [xzr0] at m5 m6
  have p : Piece e m a 6 u u6 := ((((((Piece.one s1 (ok_pev A)).trans p2).trans
    (Piece.one s3 (by rw [ofNat_add64]; exact okr _ _))).trans p4).trans p5).trans p6)
  refine ⟨u6, p, ⟨by rw [Nat.add_zero, List.append_nil]; exact cr6, pc6, ?_, ?_, ?_, ?_, by omega, Nat.zero_le _,
    Nat.zero_le _, by decide, rfl⟩⟩
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r3.mem, m2, read64_write64_same]
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5,
      read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m4, read64_write64_same]
  · rw [m6, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m5, read64_write64_same]; rfl
  · rw [m6, read64_write64_same]; rfl

end

end Ssz.ARM64.ssz_build_proof
