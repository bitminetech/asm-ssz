import SszProofs.RISCV64.ssz_build_proof.Pass30

/-! `ssz_build_proof`: loads of scratch, branch and frame words from a `Cr` state, the fields of
the level (`lvF`), a run of straight code from a `Cr` state (`Cr.run`), and label 31
(0xbec to 0xbfc): the end of the pass, the tree, or the mixin turn (`seg31`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

open Ssz.Reference (valueLevel)

local notation "ofN" => BitVec.ofNat 64

/-- The reference level of node `i` in slot `s`. -/
abbrev refL (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : Level :=
  valueLevel (descriptorAt m a.type) m i s

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

theorem subRv {base : Addr} {c0 : CPU} {N : Nat} {W : List (Addr × Addr)} {R : Regs} {dst x y : Reg}
    {vx vy val : Addr} (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx - vy = val) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) 4] 1 := by
  rw [← he]; exact subR listed hN even hd hd0 hx hy

theorem sub_of {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : ofN x - ofN y = ofN (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_of hx, toNat_of (by omega), toNat_of (by omega)]
  omega

/-- A load of a scratch or branch word. -/
theorem ldS (ent : entry m a) (adm : Adm b e m a) {M : Memory} (au : Auth e.cpu.mem M) {x : Nat}
    (hx : (a.scratch ≤ x ∧ x + 8 ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch ≤ x ∧ x + 8 ≤ a.branch + branchSize m a.branch)) (h8 : x % 8 = 0) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ M.canRead ad 8 = true ∧ (writes M []).read64 ad = ofN (u64At (fun p => M.read8 p) x) ∧
      Q b e m a (.read ad .double) := by
  subst hd
  have hw := wr_range ent hx
  have fit : x + 8 ≤ 2 ^ 64 := by
    obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, -⟩ := ent
    unfold Fits at sF bF; omega
  refine ⟨by rw [toNat_of (by omega)]; exact h8, ?_, ?_, ?_⟩
  · apply au.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro j hj
    rw [← BitVec.ofNat_add]
    exact (adm.writePerm _ (hw j hj)).1
  · show M.read64 (ofN x) = _
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ M (fun _ => rfl), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · apply Footprint.ok_read
    intro j hj _ _
    right
    rw [← BitVec.ofNat_add]
    exact hw j hj

/-- A load of a frame word below the slots. -/
theorem ldF (adm : Adm b e m a) (hb : 208 ≤ b) {M : Memory} (au : Auth e.cpu.mem M) {k : Nat}
    (hk : k + 8 ≤ 112) (hkA : k % 8 = 0) {ad : Addr} (had : ad = sp1 e + ofN k) :
    ad.toNat % 8 = 0 ∧ M.canRead ad 8 = true ∧ Q b e m a (.read ad .double) := by
  subst had
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have h1 := fr_toNat (e.cpu.reg 2) (k := k) (by omega) (by omega)
  refine ⟨by unfold sp1; rw [h1]; omega, ?_, ?_⟩
  · apply au.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    exact (adm.stackPerm _ (ssz_level_root.stack_below (208 - k - i) (by omega) (by omega) big
      (fr_eq2 _ (by omega)))).1
  · exact ssz_level_root.ok_read_stack (208 - k) (by omega) (by omega) big (fr_eq _ (by omega))

/-- The fields of the level that the code reads are those of the reference level. -/
theorem lvF {M : Bytes} (st : LevelState m M a lv w i s) :
    u64At M lv = (refL m a i s).mode ∧ u64At M (lv + 8) = (refL m a i s).count ∧
      u64At M (lv + 40) = (refL m a i s).depth ∧ u64At M (lv + 48) = (refL m a i s).mixin ∧
      u64At M (lv + 56) = (refL m a i s).length := by
  obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ st.level.2
  exact ⟨h1, h2, h5, h6, h7⟩

theorem refL_lt (st : LevelState m (fun p => u.mem.read8 p) a lv w i s) :
    (refL m a i s).depth < 2 ^ 64 ∧ (refL m a i s).mixin < 2 ^ 64 ∧ (refL m a i s).length < 2 ^ 64 ∧
      (refL m a i s).mode < 2 ^ 64 ∧ (refL m a i s).count < 2 ^ 64 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lvF st
  rw [← h1, ← h2, ← h3, ← h4, ← h5]
  exact ⟨u64_lt _ _, u64_lt _ _, u64_lt _ _, u64_lt _ _, u64_lt _ _⟩

/-- A run of straight code with frame stores only (none at the pass word) from a `Cr` state. -/
theorem Cr.run (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) {N N' : Nat} (pc : u.pc = e.base + ofN N) {W : List (Addr × Addr)}
    {R : Regs} {A : List Access} {n : Nat}
    (R0 : RQ Tr e.base u (Q b e m a) N [] (viewK m a e lv w used) N' W R A n)
    (hR : ∀ x v, viewK m a e lv w used x = some v → R x = some v)
    (hW : ∀ w ∈ W, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e + ofN k) :
    ∃ t, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ St Tr e.base u N' W R t ∧
      Cr b e m a P lv w i s used acc t := by
  obtain ⟨t, g, st⟩ := R0.1 h.placed u (h.start pc)
  exact ⟨t, Seg.lift h.auth g, R0.2, st, h.frame ent adm hb hs st hR hW h.usedLe h.len⟩

/-- The view at label 31 after the test of `t`. -/
def view31 (m : Bytes) (a : Args) (e : Env) (lv w used : Nat) : Regs :=
  Function.update (viewK m a e lv w used) 5 (some (ofN (dD m a - used)))

theorem t_lt (m : Bytes) (a : Args) (used : Nat) : dD m a - used < 2 ^ 64 := by have := dD_lt m a; omega

set_option maxRecDepth 100000 in
/-- `t` = 0: from label 31 to label 70. -/
theorem r31end (h : Cr b e m a P lv w i s used acc u) (ht : dD m a - used = 0) :
    RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xe1c [] (view31 m a e lv w used)
      [.fetch (e.base + ofN 0xbec) 4, .fetch (e.base + ofN 0xbf0) 4] 2 :=
  (q1 hfq (subRv (R := viewK m a e lv w used) at_dc (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of h.usedLe (by have := dD_lt m a; omega)))).trans
    (q1 hfq (brT (T := 0xe1c) at_e0 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (t_lt m a used)]; exact decide_eq_true (by rw [ht]; rfl)) (by decide)))

set_option maxRecDepth 100000 in
/-- `t` ≠ 0: the mixin word and its test. -/
theorem r31mix (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) (ht : dD m a - used ≠ 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xbf8 []
      (Function.update (view31 m a e lv w used) 6 (some (ofN (refL m a i s).mixin))) A 3 := by
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l1, c1, v1, q1'⟩ := ldS ent adm h.auth (x := lv + 48) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x30) (by addrEqH)
  rw [(lvF h.st).2.2.2.1] at v1
  exact ⟨_, ((q1 hfq (subRv (R := viewK m a e lv w used) at_dc (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of h.usedLe (by have := dD_lt m a; omega)))).trans
    (q1 hfq (brF at_e0 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (t_lt m a used)]; exact decide_eq_false (by simpa using ht))))).trans
    (q2 hfq (load at_e4 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')⟩

end

/-! ## The status loads before LEAVE, from any start state -/

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {c0 : CPU} {W : List (Addr × Addr)} {R : Regs}

theorem exOkG : RQ Tr e.base c0 (Q b e m a) 0xe40 W R 0xe60 W (Function.update R 10 (some 0x0))
    [.fetch (e.base + ofN 0xe40) 2, .fetch (e.base + ofN 0xe42) 2] 2 :=
  (q1 hfq (liR at_330 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_332 (by imgB) (by decide) (T := 0xe60) (by decide)))

theorem exSmallG : RQ Tr e.base c0 (Q b e m a) 0xe44 W R 0xe60 W (Function.update R 10 (some 0x1))
    [.fetch (e.base + ofN 0xe44) 2, .fetch (e.base + ofN 0xe46) 2] 2 :=
  (q1 hfq (liR at_334 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_336 (by imgB) (by decide) (T := 0xe60) (by decide)))

theorem exMixinG : RQ Tr e.base c0 (Q b e m a) 0xe50 W R 0xe60 W (Function.update R 10 (some 0x19))
    [.fetch (e.base + ofN 0xe50) 2, .fetch (e.base + ofN 0xe52) 2] 2 :=
  (q1 hfq (liR at_340 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_342 (by imgB) (by decide) (T := 0xe60) (by decide)))

theorem exPackedG : RQ Tr e.base c0 (Q b e m a) 0xe54 W R 0xe60 W (Function.update R 10 (some 0x1a))
    [.fetch (e.base + ofN 0xe54) 2, .fetch (e.base + ofN 0xe56) 2] 2 :=
  (q1 hfq (liR at_344 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_346 (by imgB) (by decide) (T := 0xe60) (by decide)))

theorem exGapG : RQ Tr e.base c0 (Q b e m a) 0xe58 W R 0xe60 W (Function.update R 10 (some 0x1b))
    [.fetch (e.base + ofN 0xe58) 2, .fetch (e.base + ofN 0xe5a) 2] 2 :=
  (q1 hfq (liR at_348 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_34a (by imgB) (by decide) (T := 0xe60) (by decide)))

theorem exPastG : RQ Tr e.base c0 (Q b e m a) 0xe5c W R 0xe60 W (Function.update R 10 (some 0x20))
    [.fetch (e.base + ofN 0xe5c) 4] 1 :=
  q1 hfq (liR at_34c (by imgB) (by decide) rfl (by decide))

end

end Ssz.RISCV64.ssz_build_proof
