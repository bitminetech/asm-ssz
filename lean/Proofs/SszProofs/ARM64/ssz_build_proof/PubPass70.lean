import SszProofs.ARM64.ssz_build_proof.PubTop
import SszProofs.ARM64.ssz_build_proof.Pass70

/-!
`ssz_build_proof` public trace: label 70 with exact events (`pass70_x`, a copy of `pass70`):
`p70a` (pass 1, to label 79), `p70b` (pass 0 with the branch too small, to label 80),
`p70c` (pass 0 on to label 30 of pass 1).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- Pass 1 at label 70: the pass word and the jump. -/
def p70a (base : BitVec 64) (s : State) : List Event :=
  [aev base 4364 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4368 (S0 s)]

/-- Pass 0 at label 70 with the branch too small. -/
def p70b (base : BitVec 64) (s : State) (br : Nat) : List Event :=
  [aev base 4364 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4368 (S0 s),
   aev base 4372 (S0 s) false (BitVec.ofNat 64 br), pev base 4376 (S0 s), pev base 4380 (S0 s),
   pev base 4384 (S0 s), pev base 4388 (S0 s)]

/-- Pass 0 at label 70 on to label 30 of pass 1. -/
def p70c (base : BitVec 64) (s : State) (br : Nat) : List Event :=
  p70b base s br ++ [pev base 4392 (S0 s), aev base 4396 (S0 s) true (BitVec.ofNat 64 (br + 8)),
    aev base 4400 (S0 s) true (BitVec.ofNat 64 (br + 16)), pev base 4404 (S0 s),
    aev base 4408 (S0 s) true (S0 s + BitVec.ofNat 64 152), pev base 4412 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A local load under `Ctx`, with its event. -/
theorem fload_x (A : Adm e m a) {t : State} {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W t)
    {o k : Nat} {rd : BitVec 5} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) (pc : t.pc = e.base + BitVec.ofNat 64 o) (hk : k + 8 ≤ 208) :
    ∃ u, Seg e.base e.sha (ret e) t u [aev e.base o (S0 e.state) false (S0 e.state + BitVec.ofNat 64 k)] ∧
      Ctx e.base e.sha (s0 e.state) F18 W u ∧
      RegOut e.base o t u rd (t.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) := by
  have hsp : t.sp = S0 e.state := c.sp
  obtain ⟨u, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) c pc ho code hF h31
    (by rw [hsp]; exact al0 A) (by rw [hsp, hoff]; exact (fperm A c hk).1)
  rw [hsp, hoff] at s1 r1
  exact ⟨u, s1, c1, r1⟩

/-- A local store under `Ctx`, with its event. -/
theorem fstoreC_x (A : Adm e m a) {t : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    {o k : Nat} {rt : Reg} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (pc : t.pc = e.base + BitVec.ofNat 64 o) (h1 : 96 ≤ k) (hk : k + 8 ≤ 208) :
    ∃ u, Seg e.base e.sha (ret e) t u [aev e.base o (S0 e.state) true (S0 e.state + BitVec.ofNat 64 k)] ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u ∧
      u.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (t.readReg64 rt) ∧
      ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  have hsp : t.sp = S0 e.state := c.sp
  obtain ⟨u, s1, c1, pc1, m1, g1, _⟩ := hstep_str_sp (ret := ret e) c pc ho code
    (by rw [hsp]; exact al0 A) (by rw [hsp, hoff]; exact (fperm A c hk).2)
    (by rw [hsp, hoff]; exact fwall A h1 hk)
  rw [hsp, hoff] at m1 s1
  exact ⟨u, s1, c1, pc1, m1, g1⟩

/-- Label 70. -/
theorem pass70_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {acc : List ByteArray} {g : State}
    (c : Cr e m a P lv w i s (dN m a) acc g) (pc : g.pc = e.base + BitVec.ofNat 64 4364) :
    (P = 1 ∧ ∃ v, Seg e.base e.sha (ret e) g v (p70a e.base e.state) ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧ v.pc = e.base + BitVec.ofNat 64 4416) ∨
      (P = 0 ∧ branchSize m a.branch < 24 + 32 * dN m a ∧ ∃ v, Seg e.base e.sha (ret e) g v (p70b e.base e.state a.branch) ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧ v.pc = e.base + BitVec.ofNat 64 4424) ∨
      (P = 0 ∧ 24 + 32 * dN m a ≤ branchSize m a.branch ∧
        ∃ v, Seg e.base e.sha (ret e) g v (p70c e.base e.state a.branch) ∧ At30 e m a 1 v) := by
  have dl := dN_lt h0
  have bf := br_fit he
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 152) (by decide) i4364 rfl (by decide) (by decide) pc (by omega)
  have v9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 P := by rw [r1.val, c.pass]
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  rcases c.p01 with rfl | rfl
  swap
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbnz_taken (ret := ret e) (d := 4416) c1 r1.pc (by decide) i4368 (by decide)
      (by rw [v9]; decide)
    exact Or.inl ⟨rfl, u2, p1.trans s2, c2, j2.pc⟩
  right
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbnz_next (ret := ret e) c1 r1.pc (by decide) i4368 (by rw [v9])
  have cr2 := Cr.jump he A cr1 c2 j2
  -- the branch size
  have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.branch := by rw [cr2.x22, reg4 A]
  have rdB : ∀ p, Ssz.Layout.Within a.branch 8 p → readable m a p := fun p hp => Or.inr (Or.inr (Or.inr (Or.inr hp)))
  have rdP : u2.mem.canRead (BitVec.ofNat 64 a.branch) 8 = true := by
    have q := canRead_range u2.mem (BitVec.ofNat 64 a.branch) 8 0 8 (le_refl _) (fun k hk => (c2.keep _).1 (by
      rw [m0_eq, ofNat_add64]
      refine enter_canRead _ _ _ _ 1 (A.readPerm _ (rdB _ ?_))
      unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at q
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2 j2.pc (by decide) i4372 (by decide) (by decide)
    (by rw [x22, BitVec.add_zero]; exact rdP)
  rw [x22, BitVec.add_zero] at s3 r3
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (branchSize m a.branch) := by
    rw [r3.val, read64_u64At (fun p => u2.mem.read8 p) u2.mem (fun _ => rfl)]
    congr 1
    apply u64At_same
    intro j hj
    have hw : Ssz.Layout.Within a.branch 8 (addr (a.branch + j)) := within_addr _ _ _ hj (by omega)
    exact cr2.readable_byte he A big (rdB _ hw)
  have cr3 := Cr.regOut he A cr2 c3 r3 (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := hstep_lsl5 (ret := ret e) c3 r3.pc (by decide) i4376 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := hstep_addi (ret := ret e) c4 r4.pc (by decide) i4380 (by decide) (by decide)
  have v11 : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (24 + 32 * dN m a) := by
    rw [r5.val, r4.val, r3.other 26#5 (by decide), cr2.x26, dW_val he A h0, shl5 (by omega),
      show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64, Nat.add_comm]
  have v10' : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (branchSize m a.branch) := by
    rw [r5.other 10#5 (by decide), r4.other 10#5 (by decide), v10]
  have cr5 := Cr.regOut he A (Cr.regOut he A cr3 c4 r4 (by decide)) c5 r5 (by decide)
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret e) c5 r5.pc (by decide) i4384
  have cr6 := Cr.flag he A cr5 c6 f6
  have blt : branchSize m a.branch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have p6 := p1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have cc : ConditionHolds .CC u6.pstate = decide (branchSize m a.branch < 24 + 32 * dN m a) := by
    rw [f6.pstate, v10', v11, ConditionHolds, flags_c, toNat_ofNat_lt (by omega), toNat_ofNat_lt blt]
    by_cases q : branchSize m a.branch < 24 + 32 * dN m a
    · rw [decide_eq_true q, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false q, decide_eq_true (by omega)]; rfl
  by_cases hb : branchSize m a.branch < 24 + 32 * dN m a
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret e) (d := 4424) c6 f6.pc (by decide) i4388 (by decide)
      (by rw [cc]; exact decide_eq_true hb)
    exact Or.inl ⟨rfl, hb, u7, p6.trans s7, c7, j7.pc⟩
  refine Or.inr ⟨rfl, by omega, ?_⟩
  obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret e) c6 f6.pc (by decide) i4388
    (by rw [cc]; exact decide_eq_false hb)
  have cr7 := Cr.jump he A cr6 c7 j7
  -- the header
  obtain ⟨u8, s8, c8, r8⟩ := hstep_movz (ret := ret e) c7 j7.pc (by decide) i4392 (by decide) (by decide)
  have cr8 := Cr.regOut he A cr7 c8 r8 (by decide)
  have x22' : u8.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.branch := by rw [cr8.x22, reg4 A]
  have bw : ∀ k, k + 8 ≤ 24 → ∀ j, j < 8 → writable m a (BitVec.ofNat 64 (a.branch + k + j)) := fun k hk j hj => by
    left; unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  have bwall : ∀ k, k + 8 ≤ 24 → ∀ p, Within (BitVec.ofNat 64 (a.branch + k)) 8 p → Wall e m a p := fun k hk p hp => by
    rw [within_nat_iff (by omega)] at hp
    left; left; unfold Ssz.Layout.Within at hp ⊢; omega
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := hstep_str (ret := ret e) c8 r8.pc (by decide) i4396
    (by rw [x22', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]
        exact (perm8 A c8 (bw 8 (by omega))).2)
    (by rw [x22', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]; exact bwall 8 (by omega))
  rw [x22', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64, r8.val] at m9
  rw [x22', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64] at s9
  have x22'' : u9.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.branch := by rw [g9, x22']
  obtain ⟨u10, s10, c10, pc10, m10, g10, _⟩ := hstep_str (ret := ret e) c9 pc9 (by decide) i4400
    (by rw [x22'', show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]
        exact (perm8 A c9 (bw 16 (by omega))).2)
    (by rw [x22'', show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]; exact bwall 16 (by omega))
  rw [x22'', show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64, g9, r8.other 26#5 (by decide),
    cr7.x26, dW_val he A h0] at m10
  rw [x22'', show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64] at s10
  -- pass := 1
  obtain ⟨u11, s11, c11, r11⟩ := hstep_movz (ret := ret e) c10 pc10 (by decide) i4404 (by decide) (by decide)
  obtain ⟨u12, p12, c12, pc12, m12, g12⟩ := fstoreC_x A c11 (k := 152) (by decide) i4408 rfl r11.pc (by omega) (by omega)
  rw [r11.val] at m12
  obtain ⟨u13, s13, c13, j13⟩ := hstep_b (ret := ret e) (d := 3564) c12 pc12 (by decide) i4412 (by decide)
  have p13 := p6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (p12.trans s13))))))
  have m13 : u13.mem = ((u7.mem.write64 (BitVec.ofNat 64 (a.branch + 8)) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64
      (BitVec.ofNat 64 (a.branch + 16)) (BitVec.ofNat 64 (dN m a))).write64 (S0 e.state + BitVec.ofNat 64 152)
      ((0x0001#16 : BitVec 16).zeroExtend 64) := by
    rw [j13.mem, m12, r11.mem, m10, m9, r8.mem]
  have rg13 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → u13.readReg64 (.gpr j) = u7.readReg64 (.gpr j) := fun j h9 h10 => by
    rw [j13.regs, g12, r11.other j h9, g10, g9, r8.other j h10]
  have hdr : ∀ p, ¬Ssz.Layout.Within (a.branch + 8) 16 p → ¬Within (S0 e.state + BitVec.ofNat 64 152) 8 p →
      u13.mem.read8 p = u7.mem.read8 p := by
    intro p h1 h2
    rw [m13, read8_write64_out _ _ _ _ h2, read8_write64_out _ _ _ _ (by
      rw [within_nat_iff (by omega)]; unfold Ssz.Layout.Within at h1 ⊢; omega), read8_write64_out _ _ _ _ (by
      rw [within_nat_iff (by omega)]; unfold Ssz.Layout.Within at h1 ⊢; omega)]
  have hsp : ∀ p, Within (S0 e.state + BitVec.ofNat 64 152) 8 p → stack e p := fun p hp =>
    frame_within A (c := 152) (k := 8) (by omega) hp
  have br_ns : ∀ p, Ssz.Layout.Within (a.branch + 8) 16 p → ¬stack e p := fun p hp =>
    notStack A (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega)))
  -- the header words at `u13`
  have r16 : u13.mem.read64 (BitVec.ofNat 64 (a.branch + 16)) = BitVec.ofNat 64 (dN m a) := by
    rw [m13, read64_write64_sep _ _ _ _ (by
        have e1 := S0_add A (k := 152) (by omega)
        have := e.state.sp.isLt
        have r := room A
        have bs := br_stack he A
        apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [toNat_ofNat_lt (by omega)]) <;>
          omega), read64_write64_same]
  have r8' : u13.mem.read64 (BitVec.ofNat 64 (a.branch + 8)) = BitVec.ofNat 64 24 := by
    rw [m13, read64_write64_sep _ _ _ _ (by
        have e1 := S0_add A (k := 152) (by omega)
        have := e.state.sp.isLt
        have r := room A
        have bs := br_stack he A
        apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [e1]) <;> (try rw [toNat_ofNat_lt (by omega)]) <;>
          omega), read64_write64_sep _ _ _ _ (by
        apply Ssz.ARM64.ssz_hash_tree_root.sep_of_toNat <;> (try rw [toNat_ofNat_lt (by omega)]) <;>
          (try rw [toNat_ofNat_lt (by omega)]) <;> omega), read64_write64_same]
    rfl
  refine ⟨u13, p13, ⟨c13, j13.pc, by rw [rg13 19#5 (by decide) (by decide), cr7.x19],
    by rw [rg13 21#5 (by decide) (by decide), cr7.x21], by rw [rg13 22#5 (by decide) (by decide), cr7.x22],
    by rw [rg13 23#5 (by decide) (by decide), cr7.x23], by rw [rg13 24#5 (by decide) (by decide), cr7.x24],
    by rw [rg13 25#5 (by decide) (by decide), cr7.x25], by rw [rg13 26#5 (by decide) (by decide), cr7.x26], ?_, ?_,
    Or.inr rfl, fun _ => ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega⟩⟩⟩
  · intro p hp
    show u13.mem.read8 p = mC e p
    have ns := setKeep_ns he A big hp
    rw [hdr p (fun q => setKeep_br he A big hp (by unfold Ssz.Layout.Within at q; omega)) (fun q => ns (hsp p q))]
    exact cr7.keep p hp
  · rw [m13]; exact read64_write64_same _ _ _
  · rw [u64At_read64 _ u13.mem (fun _ => rfl), r8', toNat_ofNat_lt (by omega)]
  · rw [u64At_read64 _ u13.mem (fun _ => rfl), r16, toNat_ofNat_lt (by omega)]

end

end Ssz.ARM64.ssz_build_proof
