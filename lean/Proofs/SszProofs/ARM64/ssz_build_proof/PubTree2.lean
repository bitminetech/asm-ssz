import SszProofs.ARM64.ssz_build_proof.PubTree35
import SszProofs.ARM64.ssz_build_proof.PubCallS3
import SszProofs.ARM64.ssz_build_proof.PubCallZ

/-!
`ssz_build_proof` public trace: one turn down the tree, with exact events. `at36_next` (the new
label 36 state from the `Cr` after the turn), `tree_step_pre` (a copy of `tree_step` up to the BL
at 3976: in pass 0 the whole turn, in pass 1 the `AtS` state at the call), `tree_step_post` (the
final B at 4008 and the new label 36 state).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)
open Ssz.ARM64.ssz_value_level (addFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of a turn down the tree up to the pass word test. -/
def ts0Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 3844 (S0 s) false (S0 s + BitVec.ofNat 64 168), aev base 3848 (S0 s) false (S0 s + BitVec.ofNat 64 176),
    aev base 3852 (S0 s) false (S0 s + BitVec.ofNat 64 184), pev base 3856 (S0 s), pev base 3860 (S0 s),
    pev base 3864 (S0 s), pev base 3868 (S0 s), pev base 3872 (S0 s),
    aev base 3876 (S0 s) true (S0 s + BitVec.ofNat 64 168), pev base 3880 (S0 s), pev base 3884 (S0 s),
    pev base 3888 (S0 s), aev base 3892 (S0 s) false (S0 s + BitVec.ofNat 64 160), pev base 3896 (S0 s),
    aev base 3900 (S0 s) true (S0 s + BitVec.ofNat 64 160), pev base 3904 (S0 s),
    aev base 3908 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 3912 (S0 s)]

/-- In pass 1 the events up to the carry test. -/
def tsATr (base : BitVec 64) (s : State) : List Event :=
  ts0Tr base s ++ [pev base 3916 (S0 s), pev base 3920 (S0 s), pev base 3924 (S0 s),
    aev base 3928 (S0 s) false (S0 s + BitVec.ofNat 64 192), pev base 3932 (S0 s), pev base 3936 (S0 s),
    pev base 3940 (S0 s), pev base 3944 (S0 s), pev base 3948 (S0 s)]

/-- Without a carry the turn goes on to the BL at 3976. -/
def ts1Tr (base : BitVec 64) (s : State) : List Event :=
  tsATr base s ++ [aev base 3952 (S0 s) true (S0 s + BitVec.ofNat 64 128),
    aev base 3956 (S0 s) true (S0 s + BitVec.ofNat 64 136), pev base 3960 (S0 s), pev base 3964 (S0 s),
    pev base 3968 (S0 s), pev base 3972 (S0 s)]

/-- With a carry the zero tree is copied and the turn ends. -/
def tsZTr (base : BitVec 64) (s : State) (sc d dst : Nat) : List Event :=
  tsATr base s ++ zeroTr base s sc d dst ++ [pev base 4008 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0 : List ByteArray}
  {TD base T step q : Nat} {accT : List ByteArray} {t : State}

/-- The new label 36 state after a turn. -/
theorem at36_next (h : At36 e m a P lv w i s used0 acc0 TD base T step q accT t) (hs : step < T ∧ step < TD)
    {g : State} {x : ByteArray}
    (cg : Cr e m a P lv w i s (used0 + step + 1) (acc0 ++ accT ++ [x]) g) (pg : g.pc = e.base + BitVec.ofNat 64 3844)
    (wg' : ∀ k, (k = 176 ∨ k = 184 ∨ k = 192) → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) =
      t.mem.read64 (S0 e.state + BitVec.ofNat 64 k))
    (wq' : g.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 (qNext m a T step q))
    (ws' : g.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (step + 1))
    (hx : x = sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))) :
    At36 e m a P lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
      (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g := by
  have hb := Ssz.Proofs.Reference.BuildProofWalk.idxBit_lt (index m a) (T - (step + 1))
  have qq : qNext m a T step q < 2 ^ (step + 1) := Ssz.Proofs.Reference.MerkleWalkBounds.q_step_lt _ _ _ h.qlt hb
  have hT := h.hT
  have hst : step + 1 ≤ T := by omega
  subst hx
  refine ⟨by rw [← Nat.add_assoc, ← List.append_assoc]; exact cg, pg, by rw [wg' 176 (Or.inl rfl)]; exact h.wT,
    by rw [wg' 184 (Or.inr (Or.inl rfl))]; exact h.wD, by rw [wg' 192 (Or.inr (Or.inr rfl))]; exact h.wF, h.hb,
    wq', ws', h.hT, hst, by omega, qq, ?_⟩
  rw [← h.loop]
  conv => rhs; rw [Ssz.Reference.treeLoop]
  rw [if_pos hs]

/-- What the call of a turn leaves of the frame: the words the turn kept. -/
structure TsMid (e : Env) (m : Bytes) (a : Args) (T step q : Nat) (t u15 u30 : State) : Prop where
  w15 : ∀ k, (k = 176 ∨ k = 184 ∨ k = 192) → u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) =
    t.mem.read64 (S0 e.state + BitVec.ofNat 64 k)
  wq15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 (qNext m a T step q)
  ws15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (step + 1)
  fw : ∀ k, k + 8 ≤ 208 → (k + 8 ≤ 128 ∨ 144 ≤ k) →
    u30.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k)

/-- One turn down the tree up to the BL (or to the end of a turn with a carry), with exact events. -/
theorem tree_step_pre (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0)
    (h : At36 e m a P lv w i s used0 acc0 TD base T step q accT t) (hs : step < T ∧ step < TD) :
    (P = 0 ∧ ∃ g, Seg e.base e.sha (ret e) t g (ts0Tr e.base e.state) ∧
      At36 e m a P lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
        (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g ∧
      LvSame lv t g) ∨
    (P = 1 ∧ base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) < 2 ^ 64 ∧
      ∃ u15 u30, Seg e.base e.sha (ret e) t u30 (ts1Tr e.base e.state) ∧
      AtS e m a lv w i s (used0 + step) (acc0 ++ accT)
        (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1)) u15 u30 ∧
      u30.pc = e.base + BitVec.ofNat 64 3976 ∧ LvSame lv t u15 ∧ TsMid e m a T step q t u15 u30) ∨
    (P = 1 ∧ ¬base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) < 2 ^ 64 ∧
      ∃ g, Seg e.base e.sha (ret e) t g (tsZTr e.base e.state a.scratch (TD - (step + 1)) (brNode m a (used0 + step))) ∧
      At36 e m a P lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
        (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g ∧
      LvSame lv t g) := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have dD := h.hb.le64 (refL_depth m a i s)
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have hb := Ssz.Proofs.Reference.BuildProofWalk.idxBit_lt (index m a) (T - (step + 1))
  have qq : qNext m a T step q < 2 ^ (step + 1) := Ssz.Proofs.Reference.MerkleWalkBounds.q_step_lt _ _ _ h.qlt hb
  have p63 : 2 ^ (step + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have p62 : 2 * 2 ^ step ≤ 2 ^ 64 := by rw [← Nat.pow_succ']; exact p63
  -- the loads and the two bound checks
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 168) (by decide) i3844 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload_x A c1 (k := 176) (by decide) i3848 rfl (by decide) (by decide) r1.pc (by omega)
  obtain ⟨u3, p3, c3, r3⟩ := fload_x A c2 (k := 184) (by decide) i3852 rfl (by decide) (by decide) r2.pc (by omega)
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by
    rw [r3.other 11#5 (by decide), r2.other 11#5 (by decide), r1.val, h.ws]
  have v9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by
    rw [r3.other 9#5 (by decide), r2.val, r1.mem, h.wT]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by
    rw [r3.val, r2.mem, r1.mem, h.wD]
  have cr3 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u3 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)) c3 r3 (by decide)
  obtain ⟨u4, s4, c4, f4⟩ := hstep_cmp (ret := ret e) c3 r3.pc (by decide) i3856
  obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_next (ret := ret e) c4 f4.pc (by decide) i3860 (by
    rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp; omega)
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret e) c5 j5.pc (by decide) i3864
  have v11' : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by rw [j5.regs, f4.regs, v11]
  have v10' : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by rw [j5.regs, f4.regs, v10]
  obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret e) c6 f6.pc (by decide) i3868 (by
    rw [f6.pstate, ConditionHolds, flags_c, v11', v10', toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp; omega)
  have cr7 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u7 :=
    Cr.jump he A (Cr.flag he A (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) c6 f6) c7 j7
  have rg7 : ∀ j, u7.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j => by
    rw [j7.regs, f6.regs, j5.regs, f4.regs]
  -- step := step + 1
  obtain ⟨u8, s8, c8, r8⟩ := hstep_addi (ret := ret e) c7 j7.pc (by decide) i3872 (by decide) (by decide)
  have v11s : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (step + 1) := by
    rw [r8.val, rg7, v11, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have cr8 := Cr.regOut he A cr7 c8 r8 (by decide)
  obtain ⟨u9, p9, cr9, pc9, m9, g9, lu9⟩ := fstore_x he A big cr8 (k := 168) (by decide) i3876 rfl r8.pc (by omega)
    (by omega) (by omega)
  rw [v11s] at m9
  -- the bit and the new q
  obtain ⟨u10, s10, c10, r10⟩ := hstep_subr (ret := ret e) cr9.ctx pc9 (by decide) i3880 (by decide) (by decide)
  have v12a : u10.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (T - (step + 1)) := by
    rw [r10.val, g9, g9, r8.other 9#5 (by decide), v11s, rg7, v9, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u11, s11, c11, r11⟩ := hstep_lsrv (ret := ret e) c10 r10.pc (by decide) i3884 (by decide) (by decide)
  obtain ⟨u12, s12, c12, r12⟩ := hstep_andi (ret := ret e) c11 r11.pc (by decide) i3888 (by decide) (by decide)
  have v12 : u12.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (Ssz.Reference.idxBit (index m a) (T - (step + 1))) := by
    rw [r12.val, r11.val, v12a, r10.other 24#5 (by decide), g9, r8.other 24#5 (by decide), rg7, cr3.x24,
      and1_bit _ _ (by omega), gW_val he A, toNat_ofNat_lt (index_lt m a)]
    rfl
  have cr12 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u12 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A cr9 c10 r10 (by decide)) c11 r11 (by decide)) c12 r12 (by decide)
  obtain ⟨u13, p13, c13, r13⟩ := fload_x A c12 (k := 160) (by decide) i3892 rfl (by decide) (by decide) r12.pc (by omega)
  have v13a : u13.readReg64 (.gpr 13#5) = BitVec.ofNat 64 q := by
    rw [r13.val, r12.mem, r11.mem, r10.mem, m9, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)),
      r8.mem, j7.mem, f6.mem, j5.mem, f4.mem, r3.mem, r2.mem, r1.mem, h.wq]
  obtain ⟨u14, s14, c14, r14⟩ := hstep_orr1 (ret := ret e) c13 r13.pc (by decide) i3896 (by decide) (by decide)
  have v13 : u14.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (qNext m a T step q) := by
    rw [r14.val, r13.other 12#5 (by decide), v12, v13a, orr_q _ _ hb (by have := h.qlt; omega)]
  have cr14 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u14 :=
    Cr.regOut he A (Cr.regOut he A cr12 c13 r13 (by decide)) c14 r14 (by decide)
  obtain ⟨u15, p15, cr15, pc15, m15, g15, lu15⟩ := fstore_x he A big cr14 (k := 160) (by decide) i3900 rfl r14.pc (by omega)
    (by omega) (by omega)
  rw [v13] at m15
  -- the frame words at `u15`
  have w15 : ∀ k, (k = 176 ∨ k = 184 ∨ k = 192) → u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) =
      t.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
    intro k hk
    rw [m15, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r14.mem, r13.mem, r12.mem,
      r11.mem, r10.mem, m9, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)),
      r8.mem, j7.mem, f6.mem, j5.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  have wq15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 (qNext m a T step q) := by
    rw [m15, read64_write64_same]
  have ws15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (step + 1) := by
    rw [m15, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r14.mem, r13.mem, r12.mem,
      r11.mem, r10.mem, m9, read64_write64_same]
  have rg15 : ∀ j : BitVec 5, (j = 10#5 ∨ j = 11#5 ∨ j = 13#5 ∨ 19 ≤ j.toNat) →
      u15.readReg64 (.gpr j) = u14.readReg64 (.gpr j) := fun j _ => g15 j
  -- used := used + 1
  obtain ⟨u16, s16, c16, r16⟩ := hstep_addi (ret := ret e) cr15.ctx pc15 (by decide) i3904 (by decide) (by decide)
  have v27 : u16.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
    rw [r16.val, cr15.x27, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have pass15 := cr15.pass
  obtain ⟨u17, p17, c17, r17⟩ := fload_x A c16 (k := 152) (by decide) i3908 rfl (by decide) (by decide) r16.pc (by omega)
  have v14 : u17.readReg64 (.gpr 14#5) = BitVec.ofNat 64 P := by rw [r17.val, r16.mem, pass15]
  have hst : step + 1 ≤ T := by omega
  have mem7 : u7.mem = t.mem := by rw [j7.mem, f6.mem, j5.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  have lv15 : LvSame lv t u15 := (LvSame.of_mem (by rw [r8.mem, mem7] : u8.mem = t.mem)).trans
    (lu9.trans ((LvSame.of_mem (by rw [r14.mem, r13.mem, r12.mem, r11.mem, r10.mem] : u14.mem = u9.mem)).trans lu15))
  have A1 : Seg e.base e.sha (ret e) t u7 [aev e.base 3844 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 168),
      aev e.base 3848 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
      aev e.base 3852 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 3856 (S0 e.state),
      pev e.base 3860 (S0 e.state), pev e.base 3864 (S0 e.state), pev e.base 3868 (S0 e.state)] :=
    p1.trans (p2.trans (p3.trans (s4.trans (s5.trans (s6.trans s7)))))
  have A2 : Seg e.base e.sha (ret e) u7 u12 [pev e.base 3872 (S0 e.state),
      aev e.base 3876 (S0 e.state) true (S0 e.state + BitVec.ofNat 64 168), pev e.base 3880 (S0 e.state),
      pev e.base 3884 (S0 e.state), pev e.base 3888 (S0 e.state)] :=
    s8.trans (p9.trans (s10.trans (s11.trans s12)))
  have A3 : Seg e.base e.sha (ret e) u12 u17 [aev e.base 3892 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 160),
      pev e.base 3896 (S0 e.state), aev e.base 3900 (S0 e.state) true (S0 e.state + BitVec.ofNat 64 160),
      pev e.base 3904 (S0 e.state), aev e.base 3908 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 152)] :=
    p13.trans (s14.trans (p15.trans (s16.trans p17)))
  have A123 := A1.trans (A2.trans A3)
  rcases c.p01 with rfl | rfl
  · -- pass 0: back to label 36
    obtain ⟨u18, s18, c18, j18⟩ := hstep_cbz_taken (ret := ret e) (d := 3844) c17 r17.pc (by decide) i3912 (by decide)
      (by rw [v14])
    have m18 : u18.mem = u15.mem := by rw [j18.mem, r17.mem, r16.mem]
    have rg18 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 27#5 → u18.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h14 h27
      rw [j18.regs, r17.other j h14, r16.other j h27]
    have st := cr15.st
    have hm : (fun p => u18.mem.read8 p) = (fun p => u15.mem.read8 p) := by rw [m18]
    rw [← hm] at st
    have cr18 : Cr e m a 0 lv w i s (used0 + step + 1) (acc0 ++ accT ++ [sibF m a i s
        (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) u18 :=
      Cr.build he cr15 c18 (fun j h1 h2 _ => rg18 j (fun q => by subst q; simp at h1) (fun q => by subst q; simp at h2))
        (by rw [rg18 20#5 (by decide) (by decide), cr15.x20])
        (by rw [j18.regs, r17.other 27#5 (by decide), v27])
        (by rw [rg18 28#5 (by decide) (by decide), cr15.x28]) (fun p _ => by rw [m18]) st
        (by have := cr15.usedLe; omega) (fun q => absurd q (by decide)) (fun q => absurd q (by decide))
    exact Or.inl ⟨rfl, u18, A123.trans s18, at36_next h hs cr18 j18.pc (fun k hk => by rw [m18]; exact w15 k hk)
      (by rw [m18]; exact wq15) (by rw [m18]; exact ws15) rfl, lv15.trans (LvSame.of_mem m18)⟩
  · -- pass 1: the node of the turn
    obtain ⟨u18, s18, c18, j18⟩ := hstep_cbz_next (ret := ret e) c17 r17.pc (by decide) i3912 (by rw [v14]; decide)
    have rg18 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 27#5 → u18.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h14 h27
      rw [j18.regs, r17.other j h14, r16.other j h27]
    obtain ⟨u19, s19, c19, r19⟩ := hstep_eori (ret := ret e) c18 j18.pc (by decide) i3916 (by decide) (by decide)
    obtain ⟨u20, s20, c20, r20⟩ := hstep_subr (ret := ret e) c19 r19.pc (by decide) i3920 (by decide) (by decide)
    obtain ⟨u21, s21, c21, r21⟩ := hstep_lslv (ret := ret e) c20 r20.pc (by decide) i3924 (by decide) (by decide)
    have v16 : u20.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (TD - (step + 1)) := by
      rw [r20.val, r19.other 10#5 (by decide), rg18 10#5 (by decide) (by decide), rg15 10#5 (by decide), r14.other 10#5
        (by decide), r13.other 10#5 (by decide), r12.other 10#5 (by decide), r11.other 10#5 (by decide),
        r10.other 10#5 (by decide), g9, r8.other 10#5 (by decide), rg7, v10,
        r19.other 11#5 (by decide), rg18 11#5 (by decide) (by decide), rg15 11#5 (by decide), r14.other 11#5 (by decide),
        r13.other 11#5 (by decide), r12.other 11#5 (by decide), r11.other 11#5 (by decide), r10.other 11#5 (by decide),
        g9, v11s, ofNat_sub64 (by omega) (by omega)]
    have lo_lt := Ssz.Proofs.Reference.MerkleWalkBounds.sib_lo_lt q step TD _ h.qlt hb (by omega)
    have p2D : 2 ^ TD ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) dD
    have v15 : u21.readReg64 (.gpr 15#5) = BitVec.ofNat 64
        ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := by
      rw [r21.val, v16, r20.other 15#5 (by decide), r19.val, rg18 13#5 (by decide) (by decide), rg15 13#5 (by decide),
        v13]
      exact xor_shl _ _ (by omega) (by omega) (lt_of_lt_of_le lo_lt p2D)
    have m21 : u21.mem = u15.mem := by rw [r21.mem, r20.mem, r19.mem, j18.mem, r17.mem, r16.mem]
    have hsib := h.hb.sib (refL_depth m a i s) qq (by omega)
    obtain ⟨u21a, p21a, c21a, r21a⟩ := fload_x A c21 (k := 192) (by decide) i3928 rfl (by decide) (by decide) r21.pc
      (by omega)
    have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
      subst q; omega
    have rgA : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u21a.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h1 h27
      rw [r21a.other j (ne _ (by decide) j h1), r21.other j (ne _ (by decide) j h1),
        r20.other j (ne _ (by decide) j h1), r19.other j (ne _ (by decide) j h1), rg18 j (ne _ (by decide) j h1) h27]
    have v27' : u21a.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
      rw [r21a.other 27#5 (by decide), r21.other 27#5 (by decide), r20.other 27#5 (by decide),
        r19.other 27#5 (by decide), j18.regs, r17.other 27#5 (by decide), v27]
    -- the node address
    obtain ⟨u22, s22, c22, r22⟩ := hstep_subr (ret := ret e) c21a r21a.pc (by decide) i3932 (by decide) (by decide)
    have v12a : u22.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used0 + step + 1)) := by
      rw [r22.val, v27', rgA 26#5 (by decide) (by decide), cr15.x26, dW_val he A h0, ofNat_sub64 (by omega) (by omega)]
    obtain ⟨u23, s23, c23, r23⟩ := hstep_addl (ret := ret e) c22 r22.pc (by decide) i3936 (by decide) (by decide)
      (by decide)
    have v12b : u23.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used0 + step + 1))) := by
      rw [r23.val, v12a, r22.other 22#5 (by decide), rgA 22#5 (by decide) (by decide), cr15.x22, reg4 A,
        shl5 (by omega), ofNat_add64]
    obtain ⟨u24, s24, c24, r24⟩ := hstep_addi (ret := ret e) c23 r23.pc (by decide) i3940 (by decide) (by decide)
    have v4 : u24.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a (used0 + step)) := by
      rw [r24.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
        show a.branch + 32 * (dN m a - (used0 + step + 1)) + 24 = brNode m a (used0 + step) by unfold brNode; omega]
    -- the first leaf of the sibling: base + sibling, with the carry
    obtain ⟨u25, s25, c25, r25⟩ := hstep_adds (ret := ret e) c24 r24.pc (by decide) i3944 (by decide) (by decide)
    have x15a : u24.readReg64 (.gpr 15#5) = BitVec.ofNat 64 ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := by
      rw [r24.other 15#5 (by decide), r23.other 15#5 (by decide), r22.other 15#5 (by decide), r21a.other 15#5 (by decide),
        v15]
    have x17a : u24.readReg64 (.gpr 17#5) = BitVec.ofNat 64 base := by
      rw [r24.other 17#5 (by decide), r23.other 17#5 (by decide), r22.other 17#5 (by decide), r21a.val, m21,
        w15 192 (by simp), h.wF]
    have hbl : base < 2 ^ 64 := h.hb.base_lt
    have mem21 : u25.mem = u15.mem := by rw [r25.mem, r24.mem, r23.mem, r22.mem, r21a.mem, m21]
    have clt : (refL m a i s).count < 2 ^ 64 := by
      rw [← (lv_fields cr15.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have rg25 : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u25.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h1 h27
      rw [r25.other j (ne _ (by decide) j h1), r24.other j (ne _ (by decide) j h1),
        r23.other j (ne _ (by decide) j h1), r22.other j (ne _ (by decide) j h1), rgA j h1 h27]
    have v27'' : u25.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
      rw [r25.other 27#5 (by decide), r24.other 27#5 (by decide), r23.other 27#5 (by decide),
        r22.other 27#5 (by decide), v27']
    have v4' : u25.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a (used0 + step)) := by
      rw [r25.other 4#5 (by decide), v4]
    have v16' : u25.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (TD - (step + 1)) := by
      rw [r25.other 16#5 (by decide), r24.other 16#5 (by decide), r23.other 16#5 (by decide),
        r22.other 16#5 (by decide), r21a.other 16#5 (by decide), r21.other 16#5 (by decide), v16]
    have hlo : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := lt_of_lt_of_le lo_lt p2D
    have hcar : (addFlags (u24.readReg64 (.gpr 15#5)) (u24.readReg64 (.gpr 17#5))).c =
        decide (2 ^ 64 ≤ ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) + base) := by
      rw [x15a, x17a, addFlags_c, Ssz.ARM64.Bridge.toNat_ofNat_lt hlo, Ssz.ARM64.Bridge.toNat_ofNat_lt hbl]
    have hsum : u25.readReg64 (.gpr 15#5) = BitVec.ofNat 64
        (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) := by
      rw [r25.val, x15a, x17a, ofNat_add64, Nat.add_comm base]
    have hdl : TD - (step + 1) ≤ 64 := by have := hsib.1; omega
    by_cases hc : base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) < 2 ^ 64
    · -- no carry: the range and the call
      obtain ⟨u26, s26, c26, j26⟩ := hstep_bcond_next (ret := ret e) c25 r25.pc (by decide) i3948 (by
        rw [r25.pstate, ConditionHolds, hcar]; simp; omega)
      obtain ⟨u27, p27, c27, pc27, m27, g27⟩ := fstoreC_x A c26 (k := 128) (by decide) i3952 rfl j26.pc (by omega)
        (by omega)
      obtain ⟨u28, p28, c28, pc28, m28, g28⟩ := fstoreC_x A c27 (k := 136) (by decide) i3956 rfl pc27 (by omega)
        (by omega)
      rw [j26.regs, hsum] at m27
      rw [g27, j26.regs, v16'] at m28
      have rg28 : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u28.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
        intro j h1 h27
        rw [g28, g27, j26.regs, rg25 j h1 h27]
      have v27''' : u28.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
        rw [g28, g27, j26.regs, v27'']
      obtain ⟨u29, s29, c29, r29⟩ := hstep_mov (ret := ret e) c28 pc28 (by decide) i3960 (by decide) (by decide)
      obtain ⟨u30, s30, c30, r30⟩ := hstep_mov (ret := ret e) c29 r29.pc (by decide) i3964 (by decide) (by decide)
      obtain ⟨u31, s31, c31, r31⟩ := hstep_addi (ret := ret e) c30 r30.pc (by decide) i3968 (by decide) (by decide)
      obtain ⟨u32, s32, c32, r32⟩ := hstep_mov (ret := ret e) c31 r31.pc (by decide) i3972 (by decide) (by decide)
      have rg32 : ∀ j : BitVec 5, 19 ≤ j.toNat → u32.readReg64 (.gpr j) = u28.readReg64 (.gpr j) := fun j h1 => by
        rw [r32.other j (ne _ (by decide) j h1), r31.other j (ne _ (by decide) j h1),
          r30.other j (ne _ (by decide) j h1), r29.other j (ne _ (by decide) j h1)]
      have mem32 : u32.mem = u28.mem := by rw [r32.mem, r31.mem, r30.mem, r29.mem]
      have hsp30 : u30.sp = S0 e.state := c30.sp
      have hlo' : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 :=
        lt_of_lt_of_le lo_lt p2D
      have at30 : AtS e m a lv w i s (used0 + step) (acc0 ++ accT)
          (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))
          u15 u32 := {
        cr := cr15
        ctx := c32
        rg := fun j h1 _ h27 => by rw [rg32 j h1, rg28 j h1 h27]
        x27 := by rw [rg32 27#5 (by decide), v27''']
        x0 := by
          rw [r32.other 0#5 (by decide), r31.other 0#5 (by decide), r30.other 0#5 (by decide), r29.val,
            rg28 19#5 (by decide) (by decide), cr15.x19]
        x1 := by
          rw [r32.other 1#5 (by decide), r31.other 1#5 (by decide), r30.val, r29.other 20#5 (by decide),
            rg28 20#5 (by decide) (by decide), cr15.x20]
        x2 := by
          rw [r32.other 2#5 (by decide), r31.val, show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
          show u30.sp + _ = _
          rw [hsp30]
        x3 := by
          rw [r32.val, r31.other 28#5 (by decide), r30.other 28#5 (by decide), r29.other 28#5 (by decide), rg28 28#5 (by decide) (by decide), cr15.x28]
        x4 := by
          rw [r32.other 4#5 (by decide), r31.other 4#5 (by decide), r30.other 4#5 (by decide),
            r29.other 4#5 (by decide), g28, g27, j26.regs, v4']
        mem := fun p hp => by
          rw [mem32, m28, read8_write64_out _ _ _ _ (prot_fs he A big cr15 (k := 136) (by omega) (by omega) hp), m27,
            read8_write64_out _ _ _ _ (prot_fs he A big cr15 (k := 128) (by omega) (by omega) hp), j26.mem, mem21]
        loW := by
          rw [mem32, m28, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m27,
            read64_write64_same]
        dpW := by rw [mem32, m28, read64_write64_same]
        lof := hc
        dpLe := hsib.1
        rs := hsib.2 hc
        ult := by omega }
      have tr : Seg e.base e.sha (ret e) t u32 (ts1Tr e.base e.state) :=
        (A123.trans s18).trans (s19.trans (s20.trans (s21.trans (p21a.trans (s22.trans (s23.trans (s24.trans
          (s25.trans (s26.trans (p27.trans (p28.trans (s29.trans (s30.trans (s31.trans s32))))))))))))))
      exact Or.inr (Or.inl ⟨rfl, hc, u15, u32, tr, at30, r32.pc, lv15, ⟨w15, wq15, ws15, fun k hk hk2 => by
        rw [mem32, m28, read64_write64_sep _ _ _ _ (fsep A (by omega) hk (by omega)), m27,
          read64_write64_sep _ _ _ _ (fsep A (by omega) hk (by omega)), j26.mem, mem21]⟩⟩)
    · -- carry: the sibling starts past 2^64: the zero tree
      obtain ⟨u26, s26, c26, j26⟩ := hstep_bcond_taken (ret := ret e) (d := 3984) c25 r25.pc (by decide) i3948
        (by decide) (by rw [r25.pstate, ConditionHolds, hcar]; simp; omega)
      have atz : AtZ e m a lv w i s (used0 + step) (acc0 ++ accT) (TD - (step + 1)) u15 u26 := {
        cr := cr15
        ctx := c26
        pc := j26.pc
        rg := fun j h1 _ h27 => by rw [j26.regs, rg25 j h1 h27]
        x27 := by rw [j26.regs, v27'']
        x4 := by rw [j26.regs, v4']
        x16 := by rw [j26.regs, v16']
        mem := fun p hp => by rw [j26.mem, mem21]
        dle := hdl
        ult := by omega }
      obtain ⟨g, pg, cg, gpc, gfr, lg⟩ := call_zero_x he A big atz
      obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 3844) cg.ctx gpc (by decide) i4008 (by decide)
      have fw : ∀ k, k + 8 ≤ 208 →
          g2.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
        intro k hk
        rw [jg2.mem, gfr k hk, j26.mem, mem21]
      have hz : sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1)) =
          EthLib.Serialization.Ssz.zeroSubtree (TD - (step + 1)) := sibF_zero m a i s _ (by omega)
      have tr : Seg e.base e.sha (ret e) t g2 (tsZTr e.base e.state a.scratch (TD - (step + 1)) (brNode m a (used0 + step))) :=
        (((A123.trans s18).trans (s19.trans (s20.trans (s21.trans (p21a.trans (s22.trans (s23.trans (s24.trans
          (s25.trans s26))))))))).trans pg).trans sg2
      exact Or.inr (Or.inr ⟨rfl, hc, g2, tr,
        at36_next h hs (Cr.jump he A cg cg2 jg2) jg2.pc
          (fun k hk => by rw [fw k (by omega)]; exact w15 k hk) (by rw [fw 160 (by omega)]; exact wq15)
          (by rw [fw 168 (by omega)]; exact ws15) hz.symm,
        lv15.trans ((LvSame.of_mem (by rw [j26.mem, mem21] : u26.mem = u15.mem)).trans (lg.trans (LvSame.of_mem jg2.mem)))⟩)

/-- The BL of a turn is done: the final B and the new label 36 state. -/
theorem tree_step_post (he : entry m a) (A : Adm e m a) (h : At36 e m a 1 lv w i s used0 acc0 TD base T step q accT t)
    (hs : step < T ∧ step < TD) {u15 u30 g : State} (M : TsMid e m a T step q t u15 u30)
    (cg : Cr e m a 1 lv w i s (used0 + step + 1) (acc0 ++ accT ++ [sibRoot m a i s
      (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g)
    (pc : g.pc = e.base + BitVec.ofNat 64 3980)
    (gfr : ∀ k, k + 8 ≤ 208 → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u30.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) :
    ∃ g2, Seg e.base e.sha (ret e) g g2 [pev e.base 3980 (S0 e.state)] ∧
      At36 e m a 1 lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
        (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g2 ∧
      LvSame lv g g2 := by
  obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 3844) cg.ctx pc (by decide) i3980 (by decide)
  have fw : ∀ k, k + 8 ≤ 208 → (k + 8 ≤ 128 ∨ 144 ≤ k) →
      g2.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
    intro k hk hk2
    rw [jg2.mem, gfr k hk, M.fw k hk hk2]
  exact ⟨g2, sg2, at36_next h hs (Cr.jump he A cg cg2 jg2) jg2.pc (fun k hk => by
      rw [fw k (by omega) (by omega)]; exact M.w15 k hk) (by rw [fw 160 (by omega) (by omega)]; exact M.wq15)
      (by rw [fw 168 (by omega) (by omega)]; exact M.ws15) rfl, LvSame.of_mem jg2.mem⟩

end

end Ssz.ARM64.ssz_build_proof
