import SszProofs.ARM64.ssz_build_proof.PubSpineHead
import SszProofs.ARM64.ssz_build_proof.SpineTurn
import SszProofs.ARM64.ssz_build_proof.PubCallS3
import SszProofs.ARM64.ssz_build_proof.PubCallP2
import SszProofs.ARM64.ssz_build_proof.PubSpRoot

/-!
`ssz_build_proof` public trace: the turns on a spine (right turn 4272 to 4360, left turn 4176 to 4268)
with exact events (`spine_tail_x`, `spine_one_x`, `zero_tail_x`, `spine_zero_x`, copies of the
`SpineTurn` lemmas) and their pairs `Pr.spineOne` and `Pr.spineZero`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c flags_z)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The end of a right spine turn. -/
def stTr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4320 (S0 s) false (S0 s + BitVec.ofNat 64 192), aev base 4324 (S0 s) false (S0 s + BitVec.ofNat 64 200),
    pev base 4328 (S0 s), pev base 4332 (S0 s), pev base 4336 (S0 s), pev base 4340 (S0 s), pev base 4344 (S0 s),
    aev base 4348 (S0 s) true (S0 s + BitVec.ofNat 64 192), pev base 4352 (S0 s),
    aev base 4356 (S0 s) true (S0 s + BitVec.ofNat 64 200), pev base 4360 (S0 s)]

/-- The end of a left spine turn. -/
def ztTr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4260 (S0 s) false (S0 s + BitVec.ofNat 64 200), aev base 4264 (S0 s) true (S0 s + BitVec.ofNat 64 184),
    pev base 4268 (S0 s)]

/-- The right turn of pass 0. -/
def so0Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4272 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4276 (S0 s)] ++ stTr base s

/-- The right turn of pass 1 up to the call. -/
def so1Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4272 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4276 (S0 s),
    aev base 4280 (S0 s) true (S0 s + BitVec.ofNat 64 128), aev base 4284 (S0 s) true (S0 s + BitVec.ofNat 64 136),
    pev base 4288 (S0 s), pev base 4292 (S0 s), pev base 4296 (S0 s), pev base 4300 (S0 s), pev base 4304 (S0 s),
    pev base 4308 (S0 s), pev base 4312 (S0 s)]

/-- The left turn of pass 0. -/
def zr0Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4176 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4180 (S0 s)] ++ ztTr base s

/-- The left turn of pass 1 below depth 64, up to the call. -/
def zr1Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 4176 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4180 (S0 s), pev base 4184 (S0 s),
    pev base 4188 (S0 s), pev base 4192 (S0 s), pev base 4196 (S0 s), pev base 4200 (S0 s), pev base 4216 (S0 s),
    pev base 4220 (S0 s), pev base 4224 (S0 s), aev base 4228 (S0 s) true (S0 s + BitVec.ofNat 64 128),
    pev base 4232 (S0 s), aev base 4236 (S0 s) true (S0 s + BitVec.ofNat 64 136), pev base 4240 (S0 s),
    pev base 4244 (S0 s), pev base 4248 (S0 s), pev base 4252 (S0 s)]

/-- The left turn of pass 1 at depth 64 (the zero node), to the end. -/
def zr64Tr (base : BitVec 64) (s : State) (brN : Nat) : List Event :=
  [aev base 4176 (S0 s) false (S0 s + BitVec.ofNat 64 152), pev base 4180 (S0 s), pev base 4184 (S0 s),
    pev base 4188 (S0 s), pev base 4192 (S0 s), pev base 4196 (S0 s), pev base 4200 (S0 s),
    pairEv base 4204 (S0 s) true (BitVec.ofNat 64 brN + 0x0#64),
    pairEv base 4208 (S0 s) true (BitVec.ofNat 64 brN + 0x10#64), pev base 4212 (S0 s)] ++ ztTr base s

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The end of a right spine turn with exact events. -/
theorem spine_tail_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i used : Nat} {s : SlotRef} {acc : List ByteArray} {lo d : Nat} {g : State}
    (c : Cr e m a P lv w i s used acc g) (pc : g.pc = e.base + BitVec.ofNat 64 4320)
    (wLo : g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo)
    (wD : g.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (hk : ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k)
    (hd : (refL m a i s).depth = Ssz.Layout.depthSpine) :
    ∃ g', Seg e.base e.sha (ret e) g g' (stTr e.base e.state) ∧
      SpIn e m a P lv w i s used acc (min (lo + 2 ^ d) (2 ^ 64 - 1)) (lo + 2 ^ d) (d + 2) g' ∧ LvSame lv g g' := by
  have rel := spRel_next hk (count_lt64 c.st)
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have lo64 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
  have d64 : d ≤ 64 := by omega
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 192) (by decide) i4320 rfl (by decide) (by decide) pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload_x A c1 (k := 200) (by decide) i4324 rfl (by decide) (by decide) r1.pc (by omega)
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lo := by
    rw [r2.other 10#5 (by decide), r1.val, wLo]
  have v13 : u2.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by
    rw [r2.val, r1.mem, wD]
  obtain ⟨u3, s3, c3, r3⟩ := hstep_movz (ret := ret e) c2 r2.pc (by decide) i4328 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := hstep_lslv (ret := ret e) c3 r3.pc (by decide) i4332 (by decide) (by decide)
  have v13' : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by
    rw [r4.other 13#5 (by decide), r3.other 13#5 (by decide), v13]
  obtain ⟨u5, s5, c5, r5⟩ := hstep_addr (ret := ret e) c4 r4.pc (by decide) i4336 (by decide) (by decide)
  have v13'' : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by rw [r5.other 13#5 (by decide), v13']
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmpi (ret := ret e) c5 r5.pc (by decide) i4340
  obtain ⟨u7, s7, c7, r7⟩ := hstep_csinv (ret := ret e) c6 f6.pc (by decide) i4344 (by decide) (by decide)
  have hc : u6.pstate.c = decide (64 ≤ d) := by
    rw [f6.pstate, flags_c, v13'', toNat_ofNat_lt (by omega),
      show ((0x040#12 : BitVec 12).zeroExtend 64).toNat = 64 from rfl]
  have v10f : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (min (lo + 2 ^ d) (2 ^ 64 - 1)) := by
    rw [r7.val, hc]
    by_cases hd64 : d < 64
    · have e1 : decide (64 ≤ d) = false := decide_eq_false (by omega)
      have p : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hd64
      have hlt : lo + 2 ^ d < 2 ^ 64 := by
        obtain ⟨n1, _, _, n4⟩ := spine_next k (by omega)
        rw [hlok, hdk]; omega
      have v11 : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (2 ^ d) := by
        rw [r4.val, r3.val, r3.other 13#5 (by decide), v13]
        exact one_shl d hd64
      rw [e1, if_pos rfl, f6.regs, r5.val, r4.other 10#5 (by decide), r3.other 10#5 (by decide), v10, v11,
        ofNat_add64, Nat.min_eq_left (by omega)]
    · have e1 : decide (64 ≤ d) = true := decide_eq_true (by omega)
      have d64 : d = 64 := by omega
      rw [e1, if_neg (by decide), Nat.min_eq_right (by rw [d64]; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofNat_lt (by omega)]; rfl
  have cr7 : Cr e m a P lv w i s used acc u7 :=
    Cr.regOut he A (Cr.flag he A (Cr.regOut he A (Cr.regOut he A (Cr.regOut he A (Cr.regOut he A (Cr.regOut he A c c1 r1
      (by decide)) c2 r2 (by decide)) c3 r3 (by decide)) c4 r4 (by decide)) c5 r5 (by decide)) c6 f6) c7 r7 (by decide)
  obtain ⟨u8, p8, cr8, pc8, m8, g8, lv8⟩ := fstore_x he A big cr7 (k := 192) (by decide) i4348 rfl r7.pc (by omega)
    (by omega) (by omega)
  rw [v10f] at m8
  obtain ⟨u9, s9, c9, r9⟩ := hstep_addi (ret := ret e) cr8.ctx pc8 (by decide) i4352 (by decide) (by decide)
  have v13c : u9.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (d + 2) := by
    rw [r9.val, g8, r7.other 13#5 (by decide), f6.regs, v13'',
      show ((0x002#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 2 from rfl, ofNat_add64]
  have cr9 := Cr.regOut he A cr8 c9 r9 (by decide)
  obtain ⟨u10, p10, cr10, pc10, m10, g10, lv10⟩ := fstore_x he A big cr9 (k := 200) (by decide) i4356 rfl r9.pc (by omega)
    (by omega) (by omega)
  rw [v13c] at m10
  obtain ⟨u11, s11, c11, j11⟩ := hstep_b (ret := ret e) (d := 4132) cr10.ctx pc10 (by decide) i4360 (by decide)
  have cr11 : Cr e m a P lv w i s used acc u11 := Cr.jump he A cr10 c11 j11
  have q := (((((((((p1.trans p2).trans s3).trans s4).trans s5).trans s6).trans s7).trans p8).trans s9).trans p10).trans s11
  refine ⟨u11, q, ⟨cr11, j11.pc, ?_, ?_, hd, rel.1, by omega, rel.2⟩, ?_⟩
  · rw [j11.mem, m10, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r9.mem, m8,
      read64_write64_same]
  · rw [j11.mem, m10, read64_write64_same]

  · have m7 : u7.mem = g.mem := by rw [r7.mem, f6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
    exact ((((LvSame.of_mem m7).trans lv8).trans (LvSame.of_mem r9.mem)).trans lv10).trans (LvSame.of_mem j11.mem)



/-- Two local stores keep the `Level` bytes. -/
theorem lvSame_wr2 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 : State}
    (c : Cr e m a P lv w i s used acc t0) {t u : State} {k₁ k₂ : Nat} (h₁ : k₁ + 8 ≤ 208) (h₁' : k₁ + 8 ≤ 152 ∨ 160 ≤ k₁)
    (h₂ : k₂ + 8 ≤ 208) (h₂' : k₂ + 8 ≤ 152 ∨ 160 ≤ k₂) {v₁ v₂ : BitVec 64}
    (hm : u.mem = (t.mem.write64 (S0 e.state + BitVec.ofNat 64 k₁) v₁).write64 (S0 e.state + BitVec.ofNat 64 k₂) v₂) :
    LvSame lv t u := by
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  intro j hj
  rw [hm]
  have hp : Ssz.Layout.Within lv 80 (addr (lv + j)) := within_addr lv 80 j hj (by omega)
  rw [read8_write64_out _ _ _ _ (prot_fs he A big c h₂ h₂' (Or.inr (Or.inl hp))),
    read8_write64_out _ _ _ _ (prot_fs he A big c h₁ h₁' (Or.inr (Or.inl hp)))]

/-- The end of a left spine turn with exact events. -/
theorem zero_tail_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i used : Nat} {s : SlotRef} {acc : List ByteArray} {lo d : Nat} {g : State}
    (c : Cr e m a P lv w i s used acc g) (pc : g.pc = e.base + BitVec.ofNat 64 4260)
    (wLo : g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo)
    (wD : g.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d) :
    ∃ g', Seg e.base e.sha (ret e) g g' (ztTr e.base e.state) ∧ Cr e m a P lv w i s used acc g' ∧
      g'.pc = e.base + BitVec.ofNat 64 3828 ∧
      g'.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 d ∧
      g'.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo ∧ LvSame lv g g' := by
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 200) (by decide) i4260 rfl (by decide) (by decide) pc (by omega)
  have cr1 := Cr.regOut he A c c1 r1 (by decide)
  obtain ⟨u2, p2, cr2, pc2, m2, g2, lv2⟩ := fstore_x he A big cr1 (k := 184) (by decide) i4264 rfl r1.pc (by omega)
    (by omega) (by omega)
  have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by rw [r1.val, wD]
  rw [v13] at m2
  obtain ⟨u3, s3, c3, j3⟩ := hstep_b (ret := ret e) (d := 3828) cr2.ctx pc2 (by decide) i4268 (by decide)
  refine ⟨u3, (p1.trans p2).trans s3, Cr.jump he A cr2 c3 j3, j3.pc, ?_, ?_, ?_⟩
  · rw [j3.mem, m2, read64_write64_same]
  · rw [j3.mem, m2, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r1.mem]
    exact wLo
  · exact (((LvSame.of_mem r1.mem).trans lv2).trans (LvSame.of_mem j3.mem))

/-- The right turn on a spine with exact events: pass 0 to the end, pass 1 to the call. -/
theorem spine_one_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P lv w i used : Nat} {s : SlotRef} {acc : List ByteArray} {lw lo d : Nat}
    {t0 u : State} (h : SpM e m a P lv w i s used acc lw lo d t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 4272)
    (wLo : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wD : u.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (hk : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k)
    (hd : (refL m a i s).depth = Ssz.Layout.depthSpine) :
    (P = 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g (so0Tr e.base e.state) ∧
      SpIn e m a P lv w i s (used + 1) (acc ++ [sibF m a i s lo d]) (min (lo + 2 ^ d) (2 ^ 64 - 1)) (lo + 2 ^ d) (d + 2) g ∧
      LvSame lv u g) ∨
    (P = 1 ∧ ∃ g, Seg e.base e.sha (ret e) u g (so1Tr e.base e.state) ∧ AtS e m a lv w i s used acc lo d t0 g ∧
      g.pc = e.base + BitVec.ofNat 64 4316 ∧
      (∀ k', k' + 8 ≤ 208 → (k' + 8 ≤ 128 ∨ 144 ≤ k') →
        g.mem.read64 (S0 e.state + BitVec.ofNat 64 k') = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k')) ∧
      LvSame lv u g) := by
  obtain ⟨hlw, hk⟩ := hk
  have wLo' : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo := by rw [wLo, hlw]
  have x10' : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 lo := by rw [h.x10, hlw]
  have c0 := h.cr
  have dl : used < dN m a := h.ult
  have dl2 := dN_lt h0
  have hf := (scr_fit he).1
  have bf := br_fit he
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have lo64 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A h.ctx (k := 152) (by decide) i4272 rfl (by decide) (by decide) pc (by omega)
  have v14 : u1.readReg64 (.gpr 14#5) = BitVec.ofNat 64 P := by rw [r1.val, h.mem]; exact c0.pass
  have m1 : u1.mem = u.mem := r1.mem
  have h1 : SpM e m a P lv w i s used acc lw lo d t0 u1 :=
    h.step c1 (fun j hj => r1.other j (by
      rcases hj with rfl | rfl | hj
      · decide
      · decide
      · intro q; subst q; exact absurd hj (by decide))) m1
  rcases c0.p01 with rfl | rfl
  · -- pass 0: no call
    obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4320) c1 r1.pc (by decide) i4276 (by decide)
      (by rw [v14])
    have h2 := h1.step c2 (fun j _ => j2.regs j) j2.mem
    have cr2 := h2.cr0 he (acc ++ [sibF m a i s lo d])
    obtain ⟨g, pg, hg, lvg⟩ := spine_tail_x he A big cr2 j2.pc (by rw [j2.mem, m1]; exact wLo') (by rw [j2.mem, m1]; exact wD)
      ⟨k, hk32, hdk, hlok⟩ hd
    exact Or.inl ⟨rfl, g, ((p1.trans s2).trans pg), hg, (LvSame.of_mem (by rw [j2.mem, m1])).trans lvg⟩
  · -- pass 1: the node
    obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i4276 (by rw [v14]; decide)
    have h2 := h1.step c2 (fun j _ => j2.regs j) j2.mem
    obtain ⟨u3, p3, c3, pc3, m3, g3⟩ := fstoreC_x A h2.ctx (k := 128) (by decide) i4280 rfl j2.pc (by omega) (by omega)
    obtain ⟨u4, p4, c4, pc4, m4, g4⟩ := fstoreC_x A c3 (k := 136) (by decide) i4284 rfl pc3 (by omega) (by omega)
    rw [h2.x10, hlw] at m3
    rw [g3, h2.x13] at m4
    have rg4 : ∀ j : BitVec 5, 19 ≤ j.toNat → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1' => by
      rw [g4, g3, j2.regs, r1.other j (ne _ (by decide) j h1')]
    have mem4 : u4.mem = ((u.mem.write64 (S0 e.state + BitVec.ofNat 64 128) (BitVec.ofNat 64 lo)).write64
        (S0 e.state + BitVec.ofNat 64 136) (BitVec.ofNat 64 d)) := by
      rw [m4, m3, j2.mem, m1]
    -- the node
    obtain ⟨u5, s5, c5, r5⟩ := hstep_subr (ret := ret e) c4 pc4 (by decide) i4288 (by decide) (by decide)
    have v12a : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used + 1)) := by
      rw [r5.val, rg4 27#5 (by decide), h.x27, rg4 26#5 (by decide), h.rg 26#5 (by decide) (by decide) (by decide), c0.x26, dW_val he A h0,
        ofNat_sub64 (by omega) (by omega)]
    obtain ⟨u6, s6, c6, r6⟩ := hstep_addl (ret := ret e) c5 r5.pc (by decide) i4292 (by decide) (by decide) (by decide)
    have v12b : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used + 1))) := by
      rw [r6.val, v12a, r5.other 22#5 (by decide), rg4 22#5 (by decide), h.rg 22#5 (by decide) (by decide) (by decide),
        c0.x22, reg4 A, shl5 (by omega), ofNat_add64]
    obtain ⟨u7, s7, c7, r7⟩ := hstep_addi (ret := ret e) c6 r6.pc (by decide) i4296 (by decide) (by decide)
    have v4 : u7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by
      rw [r7.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
        show a.branch + 32 * (dN m a - (used + 1)) + 24 = brNode m a used by unfold brNode; omega]
    obtain ⟨u8, s8, c8, r8⟩ := hstep_mov (ret := ret e) c7 r7.pc (by decide) i4300 (by decide) (by decide)
    obtain ⟨u9, s9, c9, r9⟩ := hstep_mov (ret := ret e) c8 r8.pc (by decide) i4304 (by decide) (by decide)
    obtain ⟨u10, s10, c10, r10⟩ := hstep_addi (ret := ret e) c9 r9.pc (by decide) i4308 (by decide) (by decide)
    obtain ⟨u11, s11, c11, r11⟩ := hstep_mov (ret := ret e) c10 r10.pc (by decide) i4312 (by decide) (by decide)
    have rg11 : ∀ j : BitVec 5, 19 ≤ j.toNat → u11.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := fun j h1' => by
      rw [r11.other j (ne _ (by decide) j h1'), r10.other j (ne _ (by decide) j h1'), r9.other j (ne _ (by decide) j h1'),
        r8.other j (ne _ (by decide) j h1'), r7.other j (ne _ (by decide) j h1'), r6.other j (ne _ (by decide) j h1'),
        r5.other j (ne _ (by decide) j h1')]
    have mem11 : u11.mem = u4.mem := by
      rw [r11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem]
    have hsp10 : u10.sp = S0 e.state := c10.sp
    have hst : Ssz.Contract.L0.SpineStart lo d := ⟨k, by omega, hdk, hlok⟩
    have hrs := Ssz.Proofs.Reference.CallSite.ProgressiveCall.rangeStart_of_spineStart hst
    have at11 : AtS e m a lv w i s used acc lo d t0 u11 := {
      cr := c0
      ctx := c11
      rg := fun j h1' h2' h27 => by rw [rg11 j h1', rg4 j h1', h.rg j h1' h2' h27]
      x27 := by rw [rg11 27#5 (by decide), rg4 27#5 (by decide), h.x27]
      x0 := by
        rw [r11.other 0#5 (by decide), r10.other 0#5 (by decide), r9.other 0#5 (by decide), r8.val,
          r7.other 19#5 (by decide), r6.other 19#5 (by decide), r5.other 19#5 (by decide), rg4 19#5 (by decide),
          h.rg 19#5 (by decide) (by decide) (by decide), c0.x19]
      x1 := by
        rw [r11.other 1#5 (by decide), r10.other 1#5 (by decide), r9.val, r8.other 20#5 (by decide),
          r7.other 20#5 (by decide), r6.other 20#5 (by decide), r5.other 20#5 (by decide), rg4 20#5 (by decide),
          h.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
      x2 := by
        rw [r11.other 2#5 (by decide), r10.val, show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
        show u9.sp + _ = _
        rw [c9.sp]
      x3 := by
        rw [r11.val, r10.other 28#5 (by decide), r9.other 28#5 (by decide), r8.other 28#5 (by decide),
          r7.other 28#5 (by decide), r6.other 28#5 (by decide), r5.other 28#5 (by decide), rg4 28#5 (by decide),
          h.rg 28#5 (by decide) (by decide) (by decide), c0.x28]
      x4 := by
        rw [r11.other 4#5 (by decide), r10.other 4#5 (by decide), r9.other 4#5 (by decide), r8.other 4#5 (by decide), v4]
      mem := fun p hp => by
        rw [mem11, mem4, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp),
          read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 128) (by omega) (by omega) hp), h.mem]
      loW := by
        rw [mem11, mem4, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), read64_write64_same]
      dpW := by rw [mem11, mem4, read64_write64_same]
      lof := lo64
      dpLe := by rw [hd]; exact hrs.1
      rs := by rw [hd]; exact hrs.2
      ult := dl }
    have sg := (((((((((p1.trans s2).trans p3).trans p4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11
    exact Or.inr ⟨rfl, u11, sg, at11, r11.pc, fun k' hk' hk2 => by
        rw [mem11, mem4, read64_write64_sep _ _ _ _ (fsep A (by omega) hk' (by omega)),
          read64_write64_sep _ _ _ _ (fsep A (by omega) hk' (by omega))],
      fun k hk => by
        rw [mem11]
        exact lvSame_wr2 he A big c0 (t := u) (k₁ := 128) (k₂ := 136) (by omega) (by omega) (by omega) (by omega) mem4 k hk⟩

/-- The left turn on a spine with exact events: to the end, or to the call of `ssz_progressive_root`. -/
theorem spine_zero_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P lv w i used : Nat} {s : SlotRef} {acc : List ByteArray}
    {lw lo d : Nat} {t0 u : State} (h : SpM e m a P lv w i s used acc lw lo d t0 u)
    (pc : u.pc = e.base + BitVec.ofNat 64 4176)
    (wLo : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wD : u.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (hk : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k)
    (hd : (refL m a i s).depth = Ssz.Layout.depthSpine) :
    (P = 0 ∧ ∃ g, Seg e.base e.sha (ret e) u g (zr0Tr e.base e.state) ∧
      Cr e m a P lv w i s (used + 1)
        (acc ++ [Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3828 ∧ g.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 d ∧
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo ∧ LvSame lv u g) ∨
    (P = 1 ∧ d < 64 ∧ ∃ g, Seg e.base e.sha (ret e) u g (zr1Tr e.base e.state) ∧
      AtP e m a lv w i s used acc (lo + 2 ^ d) (d + 2) t0 g ∧ g.pc = e.base + BitVec.ofNat 64 4256 ∧
      (∀ k', k' + 8 ≤ 208 → (k' + 8 ≤ 128 ∨ 144 ≤ k') →
        g.mem.read64 (S0 e.state + BitVec.ofNat 64 k') = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k')) ∧
      LvSame lv u g) ∨
    (P = 1 ∧ ¬d < 64 ∧ ∃ g, Seg e.base e.sha (ret e) u g (zr64Tr e.base e.state (brNode m a used)) ∧
      Cr e m a P lv w i s (used + 1)
        (acc ++ [Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3828 ∧ g.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 d ∧
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo ∧ LvSame lv u g) := by
  obtain ⟨hlw, hk⟩ := hk
  have wLo' : u.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo := by rw [wLo, hlw]
  have c0 := h.cr
  have dl : used < dN m a := h.ult
  have dl2 := dN_lt h0
  have hf := (scr_fit he).1
  have bf := br_fit he
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A h.ctx (k := 152) (by decide) i4176 rfl (by decide) (by decide) pc (by omega)
  have v14 : u1.readReg64 (.gpr 14#5) = BitVec.ofNat 64 P := by rw [r1.val, h.mem]; exact c0.pass
  have m1 : u1.mem = u.mem := r1.mem
  have h1 : SpM e m a P lv w i s used acc lw lo d t0 u1 :=
    h.step c1 (fun j hj => r1.other j (by
      rcases hj with rfl | rfl | hj
      · decide
      · decide
      · intro q; subst q; exact absurd hj (by decide))) m1
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 4260) c1 r1.pc (by decide) i4180 (by decide)
      (by rw [v14])
    have h2 := h1.step c2 (fun j _ => j2.regs j) j2.mem
    have cr2 := h2.cr0 he (acc ++ [Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)])
    obtain ⟨g, pg, cg, pcg, hw1, hw2, lvg⟩ := zero_tail_x he A big cr2 j2.pc (by rw [j2.mem, m1]; exact wLo')
      (by rw [j2.mem, m1]; exact wD)
    exact Or.inl ⟨rfl, g, (p1.trans s2).trans pg, cg, pcg, hw1, hw2, (LvSame.of_mem (by rw [j2.mem, m1])).trans lvg⟩
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i4180 (by rw [v14]; decide)
    have h2 := h1.step c2 (fun j _ => j2.regs j) j2.mem
    have m2 : u2.mem = u.mem := by rw [j2.mem, m1]
    -- the node address
    obtain ⟨u3, s3, c3, r3⟩ := hstep_subr (ret := ret e) h2.ctx j2.pc (by decide) i4184 (by decide) (by decide)
    have v12a : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used + 1)) := by
      rw [r3.val, h2.x27, h2.rg 26#5 (by decide) (by decide) (by decide), c0.x26, dW_val he A h0,
        ofNat_sub64 (by omega) (by omega)]
    obtain ⟨u4, s4, c4, r4⟩ := hstep_addl (ret := ret e) c3 r3.pc (by decide) i4188 (by decide) (by decide) (by decide)
    have v12b : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used + 1))) := by
      rw [r4.val, v12a, r3.other 22#5 (by decide), h2.rg 22#5 (by decide) (by decide) (by decide),
        c0.x22, reg4 A, shl5 (by omega), ofNat_add64]
    obtain ⟨u5, s5, c5, r5⟩ := hstep_addi (ret := ret e) c4 r4.pc (by decide) i4192 (by decide) (by decide)
    have v4 : u5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by
      rw [r5.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
        show a.branch + 32 * (dN m a - (used + 1)) + 24 = brNode m a used by unfold brNode; omega]
    obtain ⟨u6, s6, c6, f6⟩ := hstep_cmpi (ret := ret e) c5 r5.pc (by decide) i4196
    have n12 : ∀ j : BitVec 5, (j = 10#5 ∨ j = 13#5 ∨ 19 ≤ j.toNat) → j ≠ 12#5 ∧ j ≠ 4#5 := fun j hj =>
      ⟨fun q => by subst q; rcases hj with q | q | q <;> first | exact absurd q (by decide) | (simp at q),
       fun q => by subst q; rcases hj with q | q | q <;> first | exact absurd q (by decide) | (simp at q)⟩
    have h6 : SpM e m a 1 lv w i s used acc lw lo d t0 u6 :=
      h2.step c6 (fun j hj => by rw [f6.regs, r5.other j (n12 j hj).2, r4.other j (n12 j hj).1, r3.other j (n12 j hj).1]) 
        (by rw [f6.mem, r5.mem, r4.mem, r3.mem])
    have v13c5 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 d := by
      rw [r5.other 13#5 (by decide), r4.other 13#5 (by decide), r3.other 13#5 (by decide), h2.x13]
    have pcmp := ((((p1.trans s2).trans s3).trans s4).trans s5).trans s6
    have v4' : u6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by rw [f6.regs, v4]
    have hb64 : ∀ x, x ≠ 0 → True := fun _ _ => trivial
    by_cases hd64 : d < 64
    · -- d < 64: the call
      obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret e) (d := 4216) c6 f6.pc (by decide) i4200 (by decide)
        (by rw [f6.pstate, ConditionHolds, flags_c, v13c5, toNat_ofNat_lt (by omega),
              show ((0x040#12 : BitVec 12).zeroExtend 64).toNat = 64 from rfl]; simp; omega)
      have h7 : SpM e m a 1 lv w i s used acc lw lo d t0 u7 := h6.step c7 (fun j _ => j7.regs j) j7.mem
      have x4_7 : u7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by rw [j7.regs, v4']
      have hk31 : k ≤ 31 := by omega
      obtain ⟨n1, n2, n3, n4⟩ := spine_next k hk31
      have hs1 : lo + 2 ^ d = Ssz.Reference.spineLo (k + 1) := by rw [hlok, hdk]; exact n1
      obtain ⟨u8, s8, c8, r8⟩ := hstep_movz (ret := ret e) h7.ctx j7.pc (by decide) i4216 (by decide) (by decide)
      obtain ⟨u9, s9, c9, r9⟩ := hstep_lslv (ret := ret e) c8 r8.pc (by decide) i4220 (by decide) (by decide)
      have v15a : u9.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (2 ^ d) := by
        rw [r9.val, r8.val, r8.other 13#5 (by decide), h7.x13]
        exact one_shl d hd64
      obtain ⟨u10, s10, c10, r10⟩ := hstep_addr (ret := ret e) c9 r9.pc (by decide) i4224 (by decide) (by decide)
      have v15b : u10.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (lo + 2 ^ d) := by
        rw [r10.val, r9.other 10#5 (by decide), r8.other 10#5 (by decide), h7.x10, hlw, v15a, ofNat_add64, Nat.add_comm]
      obtain ⟨u11, p11, c11, pc11, m11, g11⟩ := fstoreC_x A c10 (k := 128) (by decide) i4228 rfl r10.pc (by omega) (by omega)
      obtain ⟨u12, s12, c12, r12⟩ := hstep_addi (ret := ret e) c11 pc11 (by decide) i4232 (by decide) (by decide)
      have v15c : u12.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (d + 2) := by
        rw [r12.val, g11, r10.other 13#5 (by decide), r9.other 13#5 (by decide), r8.other 13#5 (by decide), h7.x13,
          show ((0x002#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 2 from rfl, ofNat_add64]
      obtain ⟨u13, p13, c13, pc13, m13, g13⟩ := fstoreC_x A c12 (k := 136) (by decide) i4236 rfl r12.pc (by omega) (by omega)
      rw [v15b] at m11
      rw [v15c] at m13
      have rg13 : ∀ j : BitVec 5, 19 ≤ j.toNat → u13.readReg64 (.gpr j) = u7.readReg64 (.gpr j) := fun j h1' => by
        rw [g13, r12.other j (ne _ (by decide) j h1'), g11, r10.other j (ne _ (by decide) j h1'),
          r9.other j (ne _ (by decide) j h1'), r8.other j (ne _ (by decide) j h1')]
      have mem13 : u13.mem = ((u.mem.write64 (S0 e.state + BitVec.ofNat 64 128) (BitVec.ofNat 64 (lo + 2 ^ d))).write64
          (S0 e.state + BitVec.ofNat 64 136) (BitVec.ofNat 64 (d + 2))) := by
        rw [m13, r12.mem, m11, r10.mem, r9.mem, r8.mem, j7.mem, f6.mem, r5.mem, r4.mem, r3.mem, m2]
      obtain ⟨u14, s14, c14, r14⟩ := hstep_mov (ret := ret e) c13 pc13 (by decide) i4240 (by decide) (by decide)
      obtain ⟨u15, s15, c15, r15⟩ := hstep_mov (ret := ret e) c14 r14.pc (by decide) i4244 (by decide) (by decide)
      obtain ⟨u16, s16, c16, r16⟩ := hstep_addi (ret := ret e) c15 r15.pc (by decide) i4248 (by decide) (by decide)
      obtain ⟨u17, s17, c17, r17⟩ := hstep_mov (ret := ret e) c16 r16.pc (by decide) i4252 (by decide) (by decide)
      have rg17 : ∀ j : BitVec 5, 19 ≤ j.toNat → u17.readReg64 (.gpr j) = u7.readReg64 (.gpr j) := fun j h1' => by
        rw [r17.other j (ne _ (by decide) j h1'), r16.other j (ne _ (by decide) j h1'), r15.other j (ne _ (by decide) j h1'),
          r14.other j (ne _ (by decide) j h1'), rg13 j h1']
      have mem17 : u17.mem = u13.mem := by rw [r17.mem, r16.mem, r15.mem, r14.mem]
      have lo' : lo + 2 ^ d < 2 ^ 64 := by rw [hs1]; exact n4
      have hst : Ssz.Contract.L0.SpineStart (lo + 2 ^ d) (d + 2) := ⟨k + 1, by omega, by omega, hs1⟩
      have lo64 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
      have at17 : AtP e m a lv w i s used acc (lo + 2 ^ d) (d + 2) t0 u17 := {
        cr := c0
        ctx := c17
        rg := fun j h1' h2' h27 => by rw [rg17 j h1', h7.rg j h1' h2' h27]
        x27 := by rw [rg17 27#5 (by decide), h7.x27]
        x0 := by
          rw [r17.other 0#5 (by decide), r16.other 0#5 (by decide), r15.other 0#5 (by decide), r14.val,
            rg13 19#5 (by decide), h7.rg 19#5 (by decide) (by decide) (by decide), c0.x19]
        x1 := by
          rw [r17.other 1#5 (by decide), r16.other 1#5 (by decide), r15.val, r14.other 20#5 (by decide), rg13 20#5 (by decide),
            h7.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
        x2 := by
          rw [r17.other 2#5 (by decide), r16.val, show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
          show u15.sp + _ = _
          rw [c15.sp]
        x3 := by
          rw [r17.val, r16.other 28#5 (by decide), r15.other 28#5 (by decide), r14.other 28#5 (by decide), rg13 28#5 (by decide), h7.rg 28#5 (by decide) (by decide) (by decide), c0.x28]
        x4 := by
          rw [r17.other 4#5 (by decide), r16.other 4#5 (by decide), r15.other 4#5 (by decide), r14.other 4#5 (by decide),
            g13, r12.other 4#5 (by decide), g11, r10.other 4#5 (by decide), r9.other 4#5 (by decide),
            r8.other 4#5 (by decide), x4_7]
        mem := fun p hp => by
          rw [mem17, mem13, read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 136) (by omega) (by omega) hp),
            read8_write64_out _ _ _ _ (prot_fs he A big c0 (k := 128) (by omega) (by omega) hp), h.mem]
        loW := by
          rw [mem17, mem13, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), read64_write64_same]
        dpW := by rw [mem17, mem13, read64_write64_same]
        lof := lo'
        hd := hd
        hst := hst
        ult := dl }
      have sg := ((((((((pcmp.trans s7).trans s8).trans s9).trans s10).trans p11).trans s12).trans p13).trans s14).trans s15
      have sg2 := (sg.trans s16).trans s17
      exact Or.inr (Or.inl ⟨rfl, hd64, u17, sg2, at17, r17.pc, fun k' hk' hk2 => by
        rw [mem17, mem13, read64_write64_sep _ _ _ _ (fsep A (by omega) hk' (by omega)),
          read64_write64_sep _ _ _ _ (fsep A (by omega) hk' (by omega))],
        fun k hk => by
          rw [mem17]
          exact lvSame_wr2 he A big c0 (t := u) (k₁ := 128) (k₂ := 136) (by omega) (by omega) (by omega) (by omega) mem13 k hk⟩)
    · -- d = 64: the zero node, no call
      have d64 : d = 64 := by omega
      refine Or.inr (Or.inr ⟨rfl, hd64, ?_⟩)
      obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret e) c6 f6.pc (by decide) i4200
        (by rw [f6.pstate, ConditionHolds, flags_c, v13c5, toNat_ofNat_lt (by omega),
              show ((0x040#12 : BitVec 12).zeroExtend 64).toNat = 64 from rfl]; simp; omega)
      have x4_7 : u7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by rw [j7.regs, v4']
      obtain ⟨_, _, hb⟩ := c0.head rfl
      have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
      have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have bw := fun {k : Nat} (hk : k + 8 ≤ 32) => br_w he hb dl (used := used) hk
      have addK : ∀ k, BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 k = BitVec.ofNat 64 (brNode m a used + k) :=
        fun k => ofNat_add64 _ _
      have okW : ∀ (k : Nat) (o : Nat), k + 8 ≤ 32 →
          OK e m a (aev e.base o (S0 e.state) true (BitVec.ofNat 64 (brNode m a used + k))) := fun k o hk =>
        ok_wrw A (by omega) fun p hp => by
          left; unfold Ssz.Layout.Within at hp ⊢; omega
      have region : ∀ k, k + 8 ≤ 32 → ∀ p, Within (BitVec.ofNat 64 (brNode m a used + k)) 8 p → Wall e m a p :=
        fun k hk p hp => by
          rw [within_nat_iff (by omega)] at hp
          left; left; unfold Ssz.Layout.Within at hp ⊢; omega
      have e8 : BitVec.ofNat 64 (brNode m a used) + 0#64 + 8#64 = BitVec.ofNat 64 (brNode m a used + 8) := by
        rw [BitVec.add_zero]; exact addK 8
      obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := hstep_stp (ret := ret e) c7 j7.pc (by decide) i4204 rfl
        (by rw [x4_7, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]
            exact (perm8 A c7 (bw (k := 0) (by omega))).2)
        (by rw [x4_7, e8]; exact (perm8 A c7 (bw (k := 8) (by omega))).2)
        (by
          rw [x4_7]
          rintro p (hp | hp)
          · rw [show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK] at hp; exact region 0 (by omega) p hp
          · rw [e8] at hp; exact region 8 (by omega) p hp)
      have x4_8 : u8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g8, x4_7]
      have e24 : BitVec.ofNat 64 (brNode m a used) + 0x10#64 + 8#64 = BitVec.ofNat 64 (brNode m a used + 24) := by
        rw [BitVec.add_assoc, ← addK]; rfl
      obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := hstep_stp (ret := ret e) c8 pc8 (by decide) i4208 rfl
        (by rw [x4_8, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK]
            exact (perm8 A c8 (bw (k := 16) (by omega))).2)
        (by rw [x4_8, e24]; exact (perm8 A c8 (bw (k := 24) (by omega))).2)
        (by
          rw [x4_8]
          rintro p (hp | hp)
          · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK] at hp; exact region 16 (by omega) p hp
          · rw [e24] at hp; exact region 24 (by omega) p hp)
      obtain ⟨u10, s10, c10, j10⟩ := hstep_b (ret := ret e) (d := 4260) c9 pc9 (by decide) i4212 (by decide)
      have e24' : BitVec.ofNat 64 (brNode m a used) + 0x10#64 + 8#64 = BitVec.ofNat 64 (brNode m a used) + 24#64 := by
        rw [BitVec.add_assoc]; rfl
      have mu7 : u7.mem = u.mem := by rw [j7.mem, f6.mem, r5.mem, r4.mem, r3.mem, m2]
      have mfin : u10.mem = nodeMem u.mem (BitVec.ofNat 64 (brNode m a used)) (BitVec.ofNat 64 0) := by
        rw [j10.mem, m9, x4_8, m8, x4_7, mu7, e24', BitVec.add_zero]
        simp only [xzr0]
        rfl
      have mfin' : u10.mem = nodeMem t0.mem (BitVec.ofNat 64 (brNode m a used)) (BitVec.ofNat 64 0) := by
        rw [← h.mem]; exact mfin
      have hsP : ∀ p, Prot0 e m a 1 used p → u10.mem.read8 p = t0.mem.read8 p := by
        intro p hp
        rw [mfin', nodeMem_out _ (by omega) _ (fun q => prot0_sub he A big (c0.head rfl) dl l1 l2 l3 hp (Or.inl q))]
      have sb : ∀ x n, a.scratch + 160 ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
          SameBytes (fun p => t0.mem.read8 p) (fun p => u10.mem.read8 p) x n := by
        intro x n h1 h2
        obtain ⟨_, _, _, _, hBS, _⟩ := id he
        unfold Ssz.Layout.Apart at hBS
        refine sameBytes_of_agree (fun p hp => ?_) (by omega)
        rw [mfin']
        exact nodeMem_out _ (by omega) _ fun q => by unfold Ssz.Layout.Within at hp q; omega
      have hroot : rootAt (fun p => u10.mem.read8 p) (brNode m a used) = Ssz.Reference.zeroNode := by
        have q := rootAt_mixin u.mem (BitVec.ofNat 64 (brNode m a used)) 0 (by omega)
        rw [toNat_ofNat_lt (by omega)] at q
        rw [mfin, nodeMem]
        rw [q, mixinBytes_zero]
      have rg10 : ∀ j : BitVec 5, 19 ≤ j.toNat → u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1' => by
        rw [j10.regs, g9, g8, j7.regs, f6.regs, r5.other j (ne _ (by decide) j h1'), r4.other j (ne _ (by decide) j h1'),
          r3.other j (ne _ (by decide) j h1'), j2.regs, r1.other j (ne _ (by decide) j h1')]
      have cr10 : Cr e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.zeroNode]) u10 :=
        Cr.build he c0 c10
          (fun j h1' h2' _ => by
            rw [rg10 j h1', h.rg j h1' (by omega) (fun q => by subst q; simp at h2')])
          (by rw [rg10 20#5 (by decide), h.rg 20#5 (by decide) (by decide) (by decide), c0.x20])
          (by rw [rg10 27#5 (by decide), h.x27])
          (by rw [rg10 28#5 (by decide), h.rg 28#5 (by decide) (by decide) (by decide), c0.x28]) hsP
          (state_same c0.st (sb lv 80 (by omega) (by omega)) (sb w 8 (by omega) (by omega))) (by omega)
          (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
          (fun _ => written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hsP _ hroot)
      have fr : ∀ k', k' + 8 ≤ 208 →
          u10.mem.read64 (S0 e.state + BitVec.ofNat 64 k') = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k') := by
        intro k' hk'
        refine read64_congr fun j hj => ?_
        rw [mfin]
        refine nodeMem_out _ (by omega) _ (fun hw => ?_)
        have hst : stack e (S0 e.state + BitVec.ofNat 64 k' + BitVec.ofNat 64 j) :=
          frame_within A hk' (within_offset _ j 8 hj (by omega))
        exact notStack A (Or.inr (by left; unfold Ssz.Layout.Within at hw ⊢; omega)) hst
      have zr : Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2) =
          Ssz.Reference.zeroNode := by
        rw [d64]; exact spineRoot_zero _ _ _ _ (count_lt64 c0.st)
      rw [zr]
      obtain ⟨g, pg, cg, pcg, hw1, hw2, lvg⟩ := zero_tail_x he A big cr10 j10.pc (by rw [fr 192 (by omega)]; exact wLo')
        (by rw [fr 200 (by omega)]; exact wD)
      have lvu : LvSame lv u u10 := fun k hk => (sb lv 80 (by omega) (by omega) k hk).trans (by rw [h.mem])
      rw [x4_7] at s8
      rw [x4_8] at s9
      exact ⟨g, (((((pcmp.trans s7).trans s8).trans s9).trans s10).trans pg), cg, pcg, hw1, hw2, lvu.trans lvg⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The right turn on a spine of both runs. -/
theorem Pr.spineOne (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i used lw lo d : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : SpM e₁ m₁ a P lv w i s used acc₁ lw lo d t₁ u₁) (h₂ : SpM e₂ m₂ a P lv w i s used acc₂ lw lo d t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 4272) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 4272)
    (wLo₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wLo₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wD₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (wD₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (hk : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k)
    (hd : (refL m₁ a i s).depth = Ssz.Layout.depthSpine) (lv₀ : LvAll lv t₁ t₂) (lu : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      SpIn e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [sibF m₁ a i s lo d]) (min (lo + 2 ^ d) (2 ^ 64 - 1)) (lo + 2 ^ d)
        (d + 2) g₁ ∧
      SpIn e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [sibF m₁ a i s lo d]) (min (lo + 2 ^ d) (2 ^ 64 - 1)) (lo + 2 ^ d)
        (d + 2) g₂ ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hd₂ : (refL m₂ a i s).depth = Ssz.Layout.depthSpine := by rw [refL_two SA]; exact hd
  have T0 : so0Tr e₂.base e₂.state = so0Tr e₁.base e₁.state := by unfold so0Tr stTr; rw [V.base, V.S0]
  have T1 : so1Tr e₂.base e₂.state = so1Tr e₁.base e₁.state := by unfold so1Tr; rw [V.base, V.S0]
  rcases spine_one_x pr.he₁ pr.A₁ big₁ pr.b8₁ h0 h₁ pc₁ wLo₁ wD₁ hk hd with
    ⟨hp₁, g₁, q₁, n₁, l₁⟩ | ⟨hp₁, v₁, q₁, A₁, pv₁, fw₁, l₁⟩ <;>
  rcases spine_one_x pr.he₂ pr.A₂ big₂ pr.b8₂ h0₂ h₂ pc₂ wLo₂ wD₂ hk hd₂ with
    ⟨hp₂, g₂, q₂, n₂, l₂⟩ | ⟨hp₂, v₂, q₂, A₂, pv₂, fw₂, l₂⟩
  · rw [T0] at q₂
    rw [sibF_two SA] at n₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, n₁, n₂, lu.step l₁ l₂⟩
  · omega
  · omega
  · rw [T1] at q₂
    subst hp₁
    obtain ⟨c₁, c₂, tw, C₁, C₂, p₁, p₂, lvf, k₁, k₂⟩ := Pr.callSub pr big₁ big₂ (j := 4316) (by decide) i4316
      (by decide) SA A₁ A₂ pv₁ pv₂ lv₀
    obtain ⟨hlw, hk'⟩ := hk
    obtain ⟨z₁, r₁, N₁, lz₁⟩ := spine_tail_x pr.he₁ pr.A₁ big₁ C₁ p₁
      (by rw [k₁ 192 (by omega), fw₁ 192 (by omega) (by omega), wLo₁, hlw])
      (by rw [k₁ 200 (by omega), fw₁ 200 (by omega) (by omega), wD₁]) hk' hd
    obtain ⟨z₂, r₂, N₂, lz₂⟩ := spine_tail_x pr.he₂ pr.A₂ big₂ C₂ p₂
      (by rw [k₂ 192 (by omega), fw₂ 192 (by omega) (by omega), wLo₂, hlw])
      (by rw [k₂ 200 (by omega), fw₂ 200 (by omega) (by omega), wD₂]) hk' hd₂
    have T2 : stTr e₂.base e₂.state = stTr e₁.base e₁.state := by unfold stTr; rw [V.base, V.S0]
    rw [T2] at r₂
    exact ⟨z₁, z₂, ((Two.of_eq q₁ q₂).trans tw).trans (Two.of_eq r₁ r₂), N₁, N₂, lvf.step lz₁ lz₂⟩

/-- The statement the pair of `ssz_progressive_root` gives (its `PubP` with the level bytes). -/
theorem progLvEq : ProgLvEq := fun m a he n hn => (qp_all n).2.1 m a he hn

/-- The left turn on a spine of both runs. -/
theorem Pr.spineZero (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i used lw lo d : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : SpM e₁ m₁ a P lv w i s used acc₁ lw lo d t₁ u₁) (h₂ : SpM e₂ m₂ a P lv w i s used acc₂ lw lo d t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 4176) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 4176)
    (wLo₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wLo₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw)
    (wD₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (wD₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d)
    (hk : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k)
    (hd : (refL m₁ a i s).depth = Ssz.Layout.depthSpine) (lv₀ : LvAll lv t₁ t₂) (lu : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a P lv w i s (used + 1)
        (acc₁ ++ [Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d) (d + 2)]) g₁ ∧
      Cr e₂ m₂ a P lv w i s (used + 1)
        (acc₂ ++ [Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d) (d + 2)]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 3828 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 3828 ∧
      g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 d ∧
      g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 d ∧
      g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo ∧
      g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lo ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hd₂ : (refL m₂ a i s).depth = Ssz.Layout.depthSpine := by rw [refL_two SA]; exact hd
  have bn : brNode m₂ a used = brNode m₁ a used := by unfold brNode; rw [dN_same pr]
  have Z0 : zr0Tr e₂.base e₂.state = zr0Tr e₁.base e₁.state := by unfold zr0Tr ztTr; rw [V.base, V.S0]
  have Z1 : zr1Tr e₂.base e₂.state = zr1Tr e₁.base e₁.state := by unfold zr1Tr; rw [V.base, V.S0]
  have Z2 : zr64Tr e₂.base e₂.state (brNode m₂ a used) = zr64Tr e₁.base e₁.state (brNode m₁ a used) := by
    unfold zr64Tr ztTr; rw [bn, V.base, V.S0]
  have T3 : ztTr e₂.base e₂.state = ztTr e₁.base e₁.state := by unfold ztTr; rw [V.base, V.S0]
  obtain ⟨hlw, hk'⟩ := hk
  rcases spine_zero_x pr.he₁ pr.A₁ big₁ pr.b8₁ h0 h₁ pc₁ wLo₁ wD₁ ⟨hlw, hk'⟩ hd with
    ⟨hp₁, g₁, q₁, n₁, ng₁, w₁, w₁', l₁⟩ | ⟨hp₁, hd₁, v₁, q₁, A₁, pv₁, fw₁, l₁⟩ | ⟨hp₁, hd₁, g₁, q₁, n₁, ng₁, w₁, w₁', l₁⟩ <;>
  rcases spine_zero_x pr.he₂ pr.A₂ big₂ pr.b8₂ h0₂ h₂ pc₂ wLo₂ wD₂ ⟨hlw, hk'⟩ hd₂ with
    ⟨hp₂, g₂, q₂, n₂, ng₂, w₂, w₂', l₂⟩ | ⟨hp₂, hd₂', v₂, q₂, A₂, pv₂, fw₂, l₂⟩ | ⟨hp₂, hd₂', g₂, q₂, n₂, ng₂, w₂, w₂', l₂⟩
  · rw [Z0] at q₂
    rw [spRoot_two SA] at n₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, n₁, n₂, ng₁, ng₂, w₁, w₂, w₁', w₂', lu.step l₁ l₂⟩
  all_goals first | omega | skip
  · rw [Z1] at q₂
    subst hp₁
    obtain ⟨c₁, c₂, tw, C₁, C₂, p₁, p₂, lvf, k₁, k₂⟩ := Pr.callProg progLvEq pr big₁ big₂ (j := 4256) (by decide) i4256
      (by decide) A₁ A₂ pv₁ pv₂ lv₀
    obtain ⟨z₁, r₁, N₁, G₁, W₁, W₁', lz₁⟩ := zero_tail_x pr.he₁ pr.A₁ big₁ C₁ p₁
      (by rw [k₁ 192 (by omega), fw₁ 192 (by omega) (by omega), wLo₁, hlw])
      (by rw [k₁ 200 (by omega), fw₁ 200 (by omega) (by omega), wD₁])
    obtain ⟨z₂, r₂, N₂, G₂, W₂, W₂', lz₂⟩ := zero_tail_x pr.he₂ pr.A₂ big₂ C₂ p₂
      (by rw [k₂ 192 (by omega), fw₂ 192 (by omega) (by omega), wLo₂, hlw])
      (by rw [k₂ 200 (by omega), fw₂ 200 (by omega) (by omega), wD₂])
    rw [T3] at r₂
    rw [spRoot_two SA] at N₂
    exact ⟨z₁, z₂, ((Two.of_eq q₁ q₂).trans tw).trans (Two.of_eq r₁ r₂), N₁, N₂, G₁, G₂, W₁, W₂, W₁', W₂',
      lvf.step lz₁ lz₂⟩
  all_goals first | omega | skip
  · rw [Z2] at q₂
    rw [spRoot_two SA] at n₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, n₁, n₂, ng₁, ng₂, w₁, w₂, w₁', w₂', lu.step l₁ l₂⟩

end

end Ssz.ARM64.ssz_build_proof
