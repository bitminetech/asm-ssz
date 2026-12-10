import SszProofs.ARM64.ssz_build_proof.PubTree4
import SszProofs.ARM64.ssz_build_proof.Tree4

/-!
`ssz_build_proof` public trace: label 38 (4012 to 4084) with exact events (`seg38_x`, a copy of
`seg38`) and its pair `Pr.seg38`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of label 38 when the depth is reached. -/
def sg0Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4012 (S0 s) false (S0 s + BitVec.ofNat 64 176), aev base 4016 (S0 s) false (S0 s + BitVec.ofNat 64 184),
    pev base 4020 (S0 s), pev base 4024 (S0 s)]

def sg1Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  sg0Tr base s ++ [aev base 4028 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 0), pev base 4032 (S0 s)]

def sg2Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  sg1Tr base s lv ++ [aev base 4036 (S0 s) false (S0 s + BitVec.ofNat 64 160),
    aev base 4040 (S0 s) false (S0 s + BitVec.ofNat 64 192), pev base 4044 (S0 s), pev base 4048 (S0 s),
    aev base 4052 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 8), pev base 4056 (S0 s), pev base 4060 (S0 s)]

def sg3Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  sg2Tr base s lv ++ [aev base 4064 (S0 s) true (S0 s + BitVec.ofNat 64 144), pev base 4068 (S0 s),
    pev base 4072 (S0 s), pev base 4076 (S0 s), pev base 4080 (S0 s), pev base 4084 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 38. -/
theorem seg38_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0 : List ByteArray} {TD base T step q : Nat}
    {accT : List ByteArray} {t : State} (h : At38 e m a P lv w i s used0 acc0 TD base T step q accT t) :
    (T ≤ TD ∧ used0 + step = dN m a ∧ ∃ g, Seg e.base e.sha (ret e) t g (sg0Tr e.base e.state) ∧
        Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) g ∧ g.pc = e.base + BitVec.ofNat 64 4364 ∧ LvSame lv t g) ∨
      (TD < T ∧ (refL m a i s).mode = modePacked ∧ ∃ g,
        Seg e.base e.sha (ret e) t g (sg1Tr e.base e.state lv) ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 4456 ∧ LvSame lv t g) ∨
      (TD < T ∧ (refL m a i s).mode ≠ modePacked ∧ (refL m a i s).count ≤ base + q ∧
        ∃ g, Seg e.base e.sha (ret e) t g (sg2Tr e.base e.state lv) ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧
          g.pc = e.base + BitVec.ofNat 64 4464 ∧ LvSame lv t g) ∨
      (TD < T ∧ step = TD ∧ ∃ t0 g,
        Seg e.base e.sha (ret e) t g (sg3Tr e.base e.state lv) ∧
        AtC e m a P lv w i s (used0 + step) (acc0 ++ accT) (base + q) t0 g ∧ LvSame lv t g) := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have dD := h.hb.le64 (refL_depth m a i s)
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have stop := h.stop
  have qlt := h.qlt
  have p64 : 2 ^ step ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := h.sD; omega)
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 176) (by decide) i4012 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload_x A c1 (k := 184) (by decide) i4016 rfl (by decide) (by decide) r1.pc (by omega)
  have v9 : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by rw [r2.other 9#5 (by decide), r1.val, h.wT]
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by rw [r2.val, r1.mem, h.wD]
  have cr2 := Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)
  obtain ⟨u3, s3, c3, f3⟩ := hstep_cmp (ret := ret e) c2 r2.pc (by decide) i4020
  have cr3 := Cr.flag he A cr2 c3 f3
  have H3 : Seg e.base e.sha (ret e) t u3 [aev e.base 4012 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
      aev e.base 4016 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 4020 (S0 e.state)] :=
    p1.trans (p2.trans s3)
  by_cases hTD : T ≤ TD
  · obtain ⟨u4, s4, c4, j4⟩ := hstep_bcond_taken (ret := ret e) (d := 4364) c3 f3.pc (by decide) i4024 (by decide)
      (by rw [f3.pstate, v9, v10, ls_iff _ _ (by omega) (by omega)]; exact decide_eq_true hTD)
    have mg : u4.mem = t.mem := by rw [j4.mem, f3.mem, r2.mem, r1.mem]
    exact Or.inl ⟨hTD, by have := h.sT; omega, u4, H3.trans s4, Cr.jump he A cr3 c4 j4, j4.pc, LvSame.of_mem mg⟩
  have hsD : step = TD := by have := h.sD; omega
  obtain ⟨u4, s4, c4, j4⟩ := hstep_bcond_next (ret := ret e) c3 f3.pc (by decide) i4024
    (by rw [f3.pstate, v9, v10, ls_iff _ _ (by omega) (by omega)]; exact decide_eq_false hTD)
  have cr4 := Cr.jump he A cr3 c4 j4
  have H4 := H3.trans s4
  have x20 : u4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr4.x20
  -- the mode
  obtain ⟨pr0, okr0⟩ := lv_perm he A cr4 (k := 0) (by omega)
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ldr (ret := ret e) c4 j4.pc (by decide) i4028 (by decide) (by decide)
    (by rw [x20, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofNat_add64]; exact pr0)
  rw [x20, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] at s5 r5
  have cr5 := Cr.regOut he A cr4 c5 r5 (by decide)
  have v11 : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (refL m a i s).mode := by
    rw [r5.val, lv_read, Nat.add_zero, (lv_fields cr4.st).1]
  have mlt : (refL m a i s).mode < 2 ^ 64 := by
    rw [← (lv_fields cr4.st).1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  by_cases hm : (refL m a i s).mode = modePacked
  · obtain ⟨u6, s6, c6, j6⟩ := hstep_cbz_taken (ret := ret e) (d := 4456) c5 r5.pc (by decide) i4032 (by decide)
      (by rw [v11, hm]; rfl)
    have mg : u6.mem = t.mem := by rw [j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem]
    have H6 : Seg e.base e.sha (ret e) t u6 [aev e.base 4012 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
        aev e.base 4016 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 4020 (S0 e.state),
        pev e.base 4024 (S0 e.state), aev e.base 4028 (S0 e.state) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 0),
        pev e.base 4032 (S0 e.state)] := H4.trans (s5.trans s6)
    exact Or.inr (Or.inl ⟨by omega, hm, u6, H6, c6, j6.pc, LvSame.of_mem mg⟩)
  obtain ⟨u6, s6, c6, j6⟩ := hstep_cbz_next (ret := ret e) c5 r5.pc (by decide) i4032
    (by rw [v11]; exact fun q' => hm (by have := (ofNat_eq0 mlt).mp q'; unfold modePacked; exact this))
  have cr6 := Cr.jump he A cr5 c6 j6
  have H6 : Seg e.base e.sha (ret e) t u6 [aev e.base 4012 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
      aev e.base 4016 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 4020 (S0 e.state),
      pev e.base 4024 (S0 e.state), aev e.base 4028 (S0 e.state) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 0),
      pev e.base 4032 (S0 e.state)] := H4.trans (s5.trans s6)
  -- q and the count
  obtain ⟨u7a, p7a, c7a, r7a⟩ := fload_x A c6 (k := 160) (by decide) i4036 rfl (by decide) (by decide) j6.pc (by omega)
  obtain ⟨u7b, p7b, c7b, r7b⟩ := fload_x A c7a (k := 192) (by decide) i4040 rfl (by decide) (by decide) r7a.pc (by omega)
  obtain ⟨u7s, s7s, c7s, r7s⟩ := hstep_adds (ret := ret e) c7b r7b.pc (by decide) i4044 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := hstep_csinv (ret := ret e) c7s r7s.pc (by decide) i4048 (by decide) (by decide)
  have hbl : base < 2 ^ 64 := h.hb.base_lt
  have hql : q < 2 ^ 64 := lt_of_lt_of_le qlt p64
  have ha13 : u7b.readReg64 (.gpr 13#5) = BitVec.ofNat 64 q := by
    rw [r7b.other 13#5 (by decide), r7a.val, j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem, h.wq]
  have ha16 : u7b.readReg64 (.gpr 16#5) = BitVec.ofNat 64 base := by
    rw [r7b.val, r7a.mem, j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem, h.wF]
  have v13 : u7.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (min (base + q) (2 ^ 64 - 1)) := by
    have sv := sat_val q base hql hbl
    rw [Nat.add_comm q base] at sv
    rw [r7.val, r7s.pstate, r7s.val, ha13, ha16]
    exact sv
  have hbq' : min (base + q) (2 ^ 64 - 1) < 2 ^ 64 := by omega
  have cr7 := Cr.regOut he A (Cr.subs he A (Cr.regOut he A (Cr.regOut he A cr6 c7a r7a (by decide)) c7b r7b
    (by decide)) c7s r7s (by decide)) c7 r7 (by decide)
  have x20' : u7.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := cr7.x20
  obtain ⟨pr8, okr8⟩ := lv_perm he A cr7 (k := 8) (by omega)
  obtain ⟨u8, s8, c8, r8⟩ := hstep_ldr (ret := ret e) c7 r7.pc (by decide) i4052 (by decide) (by decide)
    (by rw [x20', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]; exact pr8)
  rw [x20', show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] at s8 r8
  have cr8 := Cr.regOut he A cr7 c8 r8 (by decide)
  have v12 : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (refL m a i s).count := by
    rw [r8.val, lv_read, (lv_fields cr7.st).2.1]
  have clt : (refL m a i s).count < 2 ^ 64 := by
    rw [← (lv_fields cr7.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v13' : u8.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (min (base + q) (2 ^ 64 - 1)) := by
    rw [r8.other 13#5 (by decide), v13]
  obtain ⟨u9, s9, c9, f9⟩ := hstep_cmp (ret := ret e) c8 r8.pc (by decide) i4056
  have cr9 := Cr.flag he A cr8 c9 f9
  have H9 : Seg e.base e.sha (ret e) t u9 [aev e.base 4012 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
      aev e.base 4016 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 4020 (S0 e.state),
      pev e.base 4024 (S0 e.state), aev e.base 4028 (S0 e.state) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 0),
      pev e.base 4032 (S0 e.state), aev e.base 4036 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 160),
      aev e.base 4040 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 192), pev e.base 4044 (S0 e.state),
      pev e.base 4048 (S0 e.state),
      aev e.base 4052 (S0 e.state) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 8), pev e.base 4056 (S0 e.state)] :=
    H6.trans (p7a.trans (p7b.trans (s7s.trans (s7.trans (s8.trans s9)))))
  by_cases hc : (refL m a i s).count ≤ base + q
  · obtain ⟨u10, s10, c10, j10⟩ := hstep_bcond_taken (ret := ret e) (d := 4464) c9 f9.pc (by decide) i4060
      (by decide) (by rw [f9.pstate, v13', v12, cs_iff _ _ hbq' clt]; exact decide_eq_true (by omega))
    have mg : u10.mem = t.mem := by rw [j10.mem, f9.mem, r8.mem, r7.mem, r7s.mem, r7b.mem, r7a.mem, j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, hc, u10, H9.trans s10, c10, j10.pc, LvSame.of_mem mg⟩))
  obtain ⟨u10, s10, c10, j10⟩ := hstep_bcond_next (ret := ret e) c9 f9.pc (by decide) i4060
    (by rw [f9.pstate, v13', v12, cs_iff _ _ hbq' clt]; exact decide_eq_false (by omega))
  have cr10 := Cr.jump he A cr9 c10 j10
  -- the index word and the arguments
  obtain ⟨u11, p11, cr11, pc11, m11, g11, l11⟩ := fstore_x he A big cr10 (k := 144) (by decide) i4064 rfl j10.pc
    (by omega) (by omega) (by omega)
  have hmin : min (base + q) (2 ^ 64 - 1) = base + q := by omega
  rw [j10.regs, f9.regs, v13', hmin] at m11
  obtain ⟨u12, s12, c12, r12⟩ := hstep_addi (ret := ret e) cr11.ctx pc11 (by decide) i4068 (by decide) (by decide)
  obtain ⟨u13, s13, c13, r13⟩ := hstep_mov (ret := ret e) c12 r12.pc (by decide) i4072 (by decide) (by decide)
  obtain ⟨u14, s14, c14, r14⟩ := hstep_mov (ret := ret e) c13 r13.pc (by decide) i4076 (by decide) (by decide)
  obtain ⟨u15, s15, c15, r15⟩ := hstep_addi (ret := ret e) c14 r14.pc (by decide) i4080 (by decide) (by decide)
  obtain ⟨u16, s16, c16, r16⟩ := hstep_mov (ret := ret e) c15 r15.pc (by decide) i4084 (by decide) (by decide)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  have rg16 : ∀ j : BitVec 5, 19 ≤ j.toNat → u16.readReg64 (.gpr j) = u11.readReg64 (.gpr j) := fun j h1 => by
    rw [r16.other j (ne _ (by decide) j h1), r15.other j (ne _ (by decide) j h1), r14.other j (ne _ (by decide) j h1),
      r13.other j (ne _ (by decide) j h1), r12.other j (ne _ (by decide) j h1)]
  have mem16 : u16.mem = u11.mem := by rw [r16.mem, r15.mem, r14.mem, r13.mem, r12.mem]
  have hsp14 : u14.sp = S0 e.state := c14.sp
  have H10 := H9.trans s10
  have T6 : Seg e.base e.sha (ret e) u10 u16 [aev e.base 4064 (S0 e.state) true (S0 e.state + BitVec.ofNat 64 144),
      pev e.base 4068 (S0 e.state), pev e.base 4072 (S0 e.state), pev e.base 4076 (S0 e.state),
      pev e.base 4080 (S0 e.state), pev e.base 4084 (S0 e.state)] :=
    p11.trans (s12.trans (s13.trans (s14.trans (s15.trans s16))))
  have mg10 : u10.mem = t.mem := by rw [j10.mem, f9.mem, r8.mem, r7.mem, r7s.mem, r7b.mem, r7a.mem, j6.mem, r5.mem, j4.mem, f3.mem, r2.mem, r1.mem]
  refine Or.inr (Or.inr (Or.inr ⟨by omega, hsD, u11, u16, H10.trans T6,  ?_,
    (LvSame.of_mem mg10).trans (l11.trans (LvSame.of_mem mem16))⟩))
  exact {
    cr := cr11
    ctx := c16
    pc := r16.pc
    rg := rg16
    x0 := by
      rw [r16.other 0#5 (by decide), r15.other 0#5 (by decide), r14.other 0#5 (by decide), r13.val,
        r12.other 19#5 (by decide), cr11.x19]
    x1 := by
      rw [r16.other 1#5 (by decide), r15.other 1#5 (by decide), r14.val, r13.other 20#5 (by decide),
        r12.other 20#5 (by decide), cr11.x20]
    x2 := by
      rw [r16.other 2#5 (by decide), r15.val, show ((0x090#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 144 from rfl]
      show u14.sp + _ = _
      rw [hsp14]
    x3 := by
      rw [r16.val, r15.other 14#5 (by decide), r14.other 14#5 (by decide), r13.other 14#5 (by decide), r12.val,
        cr11.x28, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]
    mem := mem16
    idxW := by rw [mem16, m11, read64_write64_same]
    hmode := hm
    hq := by omega }

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Label 38 of both runs. -/
theorem Pr.seg38 (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0₁ acc0₂ : List ByteArray} {TD base T step q : Nat}
    {accT₁ accT₂ : List ByteArray} {t₁ t₂ : State} (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At38 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step q accT₁ t₁)
    (h₂ : At38 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step q accT₂ t₂) (lv₀ : LvAll lv t₁ t₂) :
    (T ≤ TD ∧ used0 + step = dN m₁ a ∧ ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
        Cr e₁ m₁ a P lv w i s (used0 + step) (acc0₁ ++ accT₁) g₁ ∧
        Cr e₂ m₂ a P lv w i s (used0 + step) (acc0₂ ++ accT₂) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4364 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4364 ∧ LvAll lv g₁ g₂) ∨
      (TD < T ∧ (refL m₁ a i s).mode = modePacked ∧ ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
        Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧ Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4456 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4456) ∨
      (TD < T ∧ (refL m₁ a i s).mode ≠ modePacked ∧ (refL m₁ a i s).count ≤ base + q ∧
        ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
        Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧ Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
        g₁.pc = e₁.base + BitVec.ofNat 64 4464 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4464) ∨
      (TD < T ∧ step = TD ∧ ∃ t0₁ t0₂ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
        AtC e₁ m₁ a P lv w i s (used0 + step) (acc0₁ ++ accT₁) (base + q) t0₁ g₁ ∧
        AtC e₂ m₂ a P lv w i s (used0 + step) (acc0₂ ++ accT₂) (base + q) t0₂ g₂ ∧ LvAll lv g₁ g₂) := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hr := refL_two SA
  have dd := dN_same pr
  have L0 : sg0Tr e₂.base e₂.state = sg0Tr e₁.base e₁.state := by unfold sg0Tr; rw [V.base, V.S0]
  have L1 : sg1Tr e₂.base e₂.state lv = sg1Tr e₁.base e₁.state lv := by unfold sg1Tr; rw [L0, V.base, V.S0]
  have L2 : sg2Tr e₂.base e₂.state lv = sg2Tr e₁.base e₁.state lv := by unfold sg2Tr; rw [L1, V.base, V.S0]
  have L3 : sg3Tr e₂.base e₂.state lv = sg3Tr e₁.base e₁.state lv := by unfold sg3Tr; rw [L2, V.base, V.S0]
  have r₁ := seg38_x pr.he₁ pr.A₁ big₁ h0 h₁
  have r₂ := seg38_x pr.he₂ pr.A₂ big₂ h0₂ h₂
  rcases r₁ with ⟨c₁, d₁, g₁, q₁, C₁, p₁, l₁⟩ | ⟨c₁, m₁', g₁, q₁, C₁, p₁, l₁⟩ | ⟨c₁, m₁', n₁, g₁, q₁, C₁, p₁, l₁⟩ |
      ⟨c₁, d₁, u₁, g₁, q₁, C₁, l₁⟩ <;>
    rcases r₂ with ⟨c₂, d₂, g₂, q₂, C₂, p₂, l₂⟩ | ⟨c₂, m₂', g₂, q₂, C₂, p₂, l₂⟩ | ⟨c₂, m₂', n₂, g₂, q₂, C₂, p₂, l₂⟩ |
      ⟨c₂, d₂, u₂, g₂, q₂, C₂, l₂⟩
  all_goals try rw [hr] at m₂'
  all_goals try rw [hr] at n₂
  all_goals try rw [dd] at d₂
  · rw [L0] at q₂
    exact Or.inl ⟨c₁, d₁, g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂, lv₀.step l₁ l₂⟩
  · exact absurd c₁ (Nat.not_le.mpr c₂)
  · exact absurd c₁ (Nat.not_le.mpr c₂)
  · exact absurd c₁ (Nat.not_le.mpr c₂)
  · exact absurd c₂ (Nat.not_le.mpr c₁)
  · rw [L1] at q₂
    exact Or.inr (Or.inl ⟨c₁, m₁', g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂⟩)
  · exact absurd m₁' m₂'
  · have hm₂ := C₂.hmode
    rw [hr] at hm₂
    exact absurd m₁' hm₂
  · exact absurd c₂ (Nat.not_le.mpr c₁)
  · exact absurd m₂' m₁'
  · rw [L2] at q₂
    exact Or.inr (Or.inr (Or.inl ⟨c₁, m₁', n₁, g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂⟩))
  · have hq₂ := C₂.hq
    rw [hr] at hq₂
    exact absurd n₁ (Nat.not_le.mpr hq₂)
  · exact absurd c₂ (Nat.not_le.mpr c₁)
  · have hm₁ := C₁.hmode
    exact absurd m₂' hm₁
  · have hq₁ := C₁.hq
    exact absurd n₂ (Nat.not_le.mpr hq₁)
  · rw [L3] at q₂
    exact Or.inr (Or.inr (Or.inr ⟨c₁, d₁, u₁, u₂, g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, lv₀.step l₁ l₂⟩))

end

end Ssz.ARM64.ssz_build_proof
