import SszProofs.ARM64.ssz_decode_value.PubGE4
import SszProofs.ARM64.ssz_decode_value.PathF47C
import SszProofs.ARM64.ssz_decode_value.PubGF0

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState fieldVariable)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def scanFixed (base sp : BitVec 64) (N field : Nat) : List Event :=
  [pev base (N + 8) sp, pev base (N + 12) sp, aev base (N + 16) sp false (BitVec.ofNat 64 field + 24#64),
    pev base (N + 20) sp, pev base (N + 24) sp, pev base (N + 28) sp]

def scanSkip (base sp : BitVec 64) (N : Nat) (addr : Nat → Nat) : Nat → Nat → List Event
  | _, 0 => []
  | i, k + 1 => scanFixed base sp N (addr i) ++ scanSkip base sp N addr (i + 1) k

def scanVar (base sp S : BitVec 64) (N field off : Nat) : List Event :=
  [pev base (N + 8) sp, pev base (N + 12) sp, aev base (N + 16) sp false (BitVec.ofNat 64 field + 24#64),
    pev base (N + 20) sp, aev base (N + 32) sp false (BitVec.ofNat 64 field + 16#64),
    aev base (N + 36) sp false (S + 168#64), bev base (N + 40) sp false (BitVec.ofNat 64 off) 4,
    pev base (N + 44) sp]

def scanLast (base sp : BitVec 64) (N : Nat) : List Event :=
  [pev base (N + 8) sp, pev base (N + 12) sp, pev base (N + 48) sp, pev base (N + 52) sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Scan fixed records and record the address of the next variable field's offset read. -/
theorem ne_scan_trace (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {N : Nat} (ne : NE N) {v w : Nat} {stf q1 st : DState} {V : List TypeField} {i k : Nat}
    (pf : PosF (fsl m a) V i k) (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    ∀ (n r : Nat) (u : State) (evs : List Event), (nd m a).length - r = n → i < r → r ≤ (nd m a).length →
      (∀ l (hl : l < (fsl m a).length), i < l → l < r → fieldVariable (fsl m a)[l] = false) →
      Core e m a u evs → u.pc = e.base + BitVec.ofNat 64 (N + 8) →
      u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) →
      u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) →
      LS e m a v stf q1 st w u →
      ∃ x L, Acc e m a u evs x L ∧ x.pc = e.base + BitVec.ofNat 64 (N + 56) ∧ x.mem = u.mem ∧
        (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
          x.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
        x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) V k) ∧
        ((∃ (j : Nat) (pj : PosF (fsl m a) V j (k + 1)), r ≤ j ∧ x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) ∧
            L = scanSkip e.base (T0 e).sp N (fa m a) r (j - r) ++
              scanVar e.base (T0 e).sp (S0 e.state) N (fa m a j) (stf.pos + ((fsl m a)[j]'pj.1).sszOffset)) ∨
         (k + 1 = V.length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧
            L = scanSkip e.base (T0 e).sp N (fa m a) r ((nd m a).length - r) ++ scanLast e.base (T0 e).sp N)) := by
  have hkl := fsl_len (m := m) (a := a)
  intro n
  induction n with
  | zero =>
    intro r u evs hn hir hrL hfix core pc x9 x11 p
    have acc := Acc.start core
    have hr : r = (nd m a).length := by omega
    subst hr
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (ne.p (k := 8) (by omega) (by omega)) ne.i8
    have hcs : ConditionHolds .CS u1.pstate = true := by
      rw [f1.pstate, cs_iffF, x9, x11]; simp
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := N + 48) c1 f1.pc (ne.p (k := 12) (by omega) (by omega))
      ne.i12 ne.d12 hcs
    obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret e) c2 j2.pc (ne.p (k := 48) (by omega) (by omega)) ne.i48
      rfl (by decide)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret e) c3 r3.pc (ne.p (k := 52) (by omega) (by omega)) ne.i52
      rfl (by decide)
    have core4 := (((acc.flagE s1 c1 (good_pev1 A _) f1).jumpE s2 c2 (good_pev1 A _) j2).regE s3 c3 (good_pev1 A _) r3).regE
      s4 c4 (good_pev1 A _) r4
    have m4 : u4.mem = u.mem := by rw [r4.mem, r3.mem, j2.mem, f1.mem]
    have k4 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a10 _ _ _ => by
      rw [r4.other _ a10, r3.other _ a9, j2.regs, f1.regs]
    have v10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (scope m a) := by
      rw [r4.val, r3.other _ (by decide), j2.regs, f1.regs, p.x25]
    have hlast := posF_last pf (fun l hl hil => hfix l hl hil (by omega))
    refine ⟨u4, _, core4, r4.pc, m4, k4, ?_, Or.inr ⟨hlast, ?_, ?_⟩⟩
    · rw [v10, stopOf_last (by omega)]
    · rw [r4.other _ (by decide), r3.val] <;> rfl
    · simp [scanSkip, scanLast, sp_T0]
  | succ n ih =>
    intro r u evs hn hir hrL hfix core pc x9 x11 p
    have acc := Acc.start core
    have hrl : r < (nd m a).length := by omega
    have hrl' : r < (fsl m a).length := by omega
    have hlt := fa_lt_end he hk hrl
    obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (ne.p (k := 8) (by omega) (by omega)) ne.i8
    have hcs : ConditionHolds .CS u1.pstate = false := by
      rw [f1.pstate, cs_iffF, x9, x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fend,
        Nat.mod_eq_of_lt (by omega)]
      simp only [decide_eq_false_iff_not]; omega
    obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (ne.p (k := 12) (by omega) (by omega)) ne.i12 hcs
    have core2 := (acc.flagE s1 c1 (good_pev1 A _) f1).jumpE s2 c2 (good_pev1 A _) j2
    have x9' : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) := by rw [j2.regs, f1.regs, x9]
    -- N + 16: the flags
    obtain ⟨ok3, val3, g3⟩ := frec he A hk hrl (c := 24) (by omega) (N + 16)
    rw [← ofNat_add] at ok3 val3 g3
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 j2.pc (ne.p (k := 16) (by omega) (by omega)) ne.i16 rfl
      (by decide) x9' ok3
    have core3 := core2.regE s3 c3 g3 r3
    have lsb : (u3.readReg64 (.gpr 12#5)).getLsbD 0 = fieldVariable (fsl m a)[r] :=
      lsb_of hrl' (by rw [r3.val, val3])
    have x9'' : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a r) := by rw [r3.other _ (by decide), x9']
    have m3 : u3.mem = u.mem := by rw [r3.mem, j2.mem, f1.mem]
    have k3 : ∀ j : BitVec 5, j ≠ 12#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [r3.other _ hj, j2.regs, f1.regs]
    by_cases hv : fieldVariable (fsl m a)[r] = true
    · -- a variable field
      obtain ⟨u4, s4, c4, j4⟩ := step_tbnz_taken (ret := ret e) (d := N + 32) c3 r3.pc (ne.p (k := 20) (by omega) (by omega))
        ne.i20 ne.d20 (by rw [lsb]; exact hv)
      have core4 := core3.jumpE s4 c4 (good_pev1 A _) j4
      -- N + 32: ssz_offset
      obtain ⟨ok5, val5, g5⟩ := frec he A hk hrl (c := 16) (by omega) (N + 32)
      rw [← ofNat_add] at ok5 val5 g5
      obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (ne.p (k := 32) (by omega) (by omega)) ne.i32 rfl
        (by decide) (by rw [j4.regs, x9'']) ok5
      have core5 := core4.regE s5 c5 g5 r5
      have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (fsl m a)[r].sszOffset := by
        rw [r5.val, val5, fsl_get hrl']; rfl
      -- N + 36: the start of the encoding
      obtain ⟨u6, s6, c6, r6⟩ := ld_loc A c5 r5.pc (ne.p (k := 36) (by omega) (by omega)) ne.i36 rfl
        (by decide) (k := 168) (by omega)
      have core6 := core5.regE s6 c6 (good_loc A (c := 168) (by omega) _ false) r6
      have v13 : u6.readReg64 (.gpr 13#5) = BitVec.ofNat 64 stf.pos := by
        rw [r6.val, r5.mem, j4.mem, m3]; exact p.l168
      -- N + 40: the offset word
      obtain ⟨hlo, hhi⟩ := off_in2 he p hrl' hv
      obtain ⟨cr, vr, gr⟩ := pe_word he A c6 hlo (by have := p.pe; omega) (N + 40)
      have ad : u6.readReg64 (.gpr 13#5) + (u6.readReg64 (.gpr 12#5) <<< 0) =
          BitVec.ofNat 64 (stf.pos + (fsl m a)[r].sszOffset) := by
        rw [r6.other 12#5 (by decide), v12, v13, BitVec.shiftLeft_zero, ofNat_add]
      obtain ⟨u7, s7, c7, r7⟩ := step_ldrw_reg (ret := ret e) c6 r6.pc (ne.p (k := 40) (by omega) (by omega)) ne.i40
        rfl (by decide) (by rw [ad]; exact cr)
      rw [ad] at s7
      have v10 : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (u32At m (stf.pos + (fsl m a)[r].sszOffset)) := by
        rw [r7.val, ad]; exact vr
      have core7 := core6.regE s7 c7 gr r7
      obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := N + 56) c7 r7.pc (ne.p (k := 44) (by omega) (by omega))
        ne.i44 ne.d44
      have core8 := core7.jumpE s8 c8 (good_pev1 A _) j8
      have m8 : u8.mem = u.mem := by
        rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem, m3]
      have k8 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
          u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a10 a11 a12 a13 => by
        rw [j8.regs, r7.other _ a10, r6.other _ a13, r5.other _ a12, j4.regs, k3 _ a12]
      have pfr : PosF (fsl m a) V r (k + 1) :=
        posF_next pf hrl' hir hv (fun l hl h1 h2 => hfix l hl h1 h2)
      have hpl := posF_lt pfr
      have hVr : V[k + 1] = (fsl m a)[r] := posF_get pfr hpl hrl'
      refine ⟨u8, _, core8, j8.pc, m8, k8, ?_, Or.inl ⟨r, pfr, le_refl _, ?_, ?_⟩⟩
      · rw [j8.regs, stopOf_lt hpl, hVr]; exact v10
      · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs, k3 _ (by decide), x9]
      · simp [scanSkip, scanVar, sp_T0]
    · -- a fixed field
      have hvf : fieldVariable (fsl m a)[r] = false := by simpa using hv
      obtain ⟨u4, s4, c4, j4⟩ := step_tbnz_next (ret := ret e) c3 r3.pc (ne.p (k := 20) (by omega) (by omega)) ne.i20
        (by rw [lsb, hvf])
      have core4 := core3.jumpE s4 c4 (good_pev1 A _) j4
      obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 j4.pc (ne.p (k := 24) (by omega) (by omega)) ne.i24
        rfl (by decide)
      have core5 := core4.regE s5 c5 (good_pev1 A _) r5
      have v9 : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a (r + 1)) := by
        rw [r5.val, j4.regs, x9'', ofNat_fa_succ]
      obtain ⟨u6, s6, c6, j6⟩ := step_b (ret := ret e) (d := N + 8) c5 r5.pc (ne.p (k := 28) (by omega) (by omega)) ne.i28
        ne.d28
      have core6 := core5.jumpE s6 c6 (good_pev1 A _) j6
      have m6 : u6.mem = u.mem := by rw [j6.mem, r5.mem, j4.mem, m3]
      have k6 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 12#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a12 => by
        rw [j6.regs, r5.other _ a9, j4.regs, k3 _ a12]
      have x11' : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by
        rw [k6 _ (by decide) (by decide), x11]
      have p6 : LS e m a v stf q1 st w u6 :=
        p.kp m6 (k6 _ (by decide) (by decide)) (k6 _ (by decide) (by decide))
      obtain ⟨x, L, cx, pcx, mx, kx, v10, hcase⟩ := ih (r + 1) u6 _ (by omega) (by omega) (by omega)
        (fun l hl h1 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact hfix l hl h1 h
          · subst h; exact hvf)
        core6.core j6.pc (by rw [j6.regs]; exact v9) x11' p6
      refine ⟨x, _, ⟨?_, core6.seg.trans cx.seg⟩, pcx, by rw [mx, m6], ?_, v10, ?_⟩
      · simpa only [List.append_assoc] using cx.core
      · intro j a9 a10 a11 a12 a13
        rw [kx j a9 a10 a11 a12 a13, k6 j a9 a12]
      · rcases hcase with ⟨j, pj, hj, x9j, hlen⟩ | ⟨hl, x90, hlen⟩
        · refine Or.inl ⟨j, pj, by omega, x9j, ?_⟩
          rw [hlen, show j - r = j - (r + 1) + 1 by omega]
          simp [scanSkip, scanFixed, sp_T0]
        · refine Or.inr ⟨hl, x90, ?_⟩
          rw [hlen, show (nd m a).length - r = (nd m a).length - (r + 1) + 1 by omega]
          simp [scanSkip, scanFixed, sp_T0]

def scanStart (base sp S : BitVec 64) (N : Nat) : List Event :=
  [aev base N sp false (S + 184#64), pev base (N + 4) sp]

theorem next_end_trace (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {N : Nat} (ne : NE N) {v w : Nat} {stf q1 st : DState} {V : List TypeField} {i k : Nat}
    (pf : PosF (fsl m a) V i k) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 N)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a i)) (p : LS e m a v stf q1 st w u) :
    ∃ x L, Acc e m a u evs x L ∧ x.pc = e.base + BitVec.ofNat 64 (N + 56) ∧ x.mem = u.mem ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        x.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      x.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m stf.pos (scope m a) V k) ∧
      ((∃ (j : Nat) (pj : PosF (fsl m a) V j (k + 1)), i < j ∧ x.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j) ∧
          L = scanStart e.base (T0 e).sp (S0 e.state) N ++ scanSkip e.base (T0 e).sp N (fa m a) (i + 1) (j - (i + 1)) ++
            scanVar e.base (T0 e).sp (S0 e.state) N (fa m a j) (stf.pos + ((fsl m a)[j]'pj.1).sszOffset)) ∨
       (k + 1 = V.length ∧ x.readReg64 (.gpr 9#5) = 0#64 ∧
          L = scanStart e.base (T0 e).sp (S0 e.state) N ++
            scanSkip e.base (T0 e).sp N (fa m a) (i + 1) ((nd m a).length - (i + 1)) ++ scanLast e.base (T0 e).sp N)) := by
  have acc := Acc.start core
  have hkl := fsl_len (m := m) (a := a)
  have hi : i < (fsl m a).length := pf.1
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (ne.p (k := 0) (by omega) (by omega)) ne.i0 rfl (by decide)
    (k := 184) (by omega)
  have core1 := acc.regE s1 c1 (good_loc A (c := 184) (by omega) _ false) r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by rw [r1.val]; exact p.l184
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 r1.pc (ne.p (k := 4) (by omega) (by omega)) ne.i4 rfl (by decide)
  have core2 := core1.regE s2 c2 (good_pev1 A _) r2
  have v9 : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a (i + 1)) := by
    rw [r2.val, r1.other _ (by decide), x28, ofNat_fa_succ]
  have m2 : u2.mem = u.mem := by rw [r2.mem, r1.mem]
  have k2 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 11#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a9 a11 => by
    rw [r2.other _ a9, r1.other _ a11]
  obtain ⟨x, L, cx, pcx, mx, kx, v10, hcase⟩ := ne_scan_trace he A fend ne pf hk _ (i + 1) u2 _ rfl (by omega) (by omega)
    (fun l hl h1 h2 => by omega) core2.core r2.pc v9 (by rw [r2.other _ (by decide)]; exact v11)
    (p.kp m2 (k2 _ (by decide) (by decide)) (k2 _ (by decide) (by decide)))
  refine ⟨x, _, ⟨?_, core2.seg.trans cx.seg⟩, pcx, by rw [mx, m2],
    fun j a9 a10 a11 a12 a13 => by rw [kx j a9 a10 a11 a12 a13, k2 j a9 a11], v10, ?_⟩
  · simpa only [List.append_assoc] using cx.core
  rcases hcase with ⟨j, pj, hj, x9j, hL⟩ | ⟨hl, x90, hL⟩
  · exact Or.inl ⟨j, pj, by omega, x9j, by rw [hL]; simp [scanStart, sp_T0]⟩
  · exact Or.inr ⟨hl, x90, by rw [hL]; simp [scanStart, sp_T0]⟩


end

private theorem posF_index_lt {fs V : List TypeField} {i j k : Nat}
    (p : PosF fs V i k) (q : PosF fs V j k) (hij : i < j) : False := by
  obtain ⟨hi, hv, h₁⟩ := p
  obtain ⟨hj, _, h₂⟩ := q
  rw [filter_drop_var hi hv] at h₁
  let tail := fs.drop (i + 1)
  let delta := j - (i + 1)
  have hd : tail.drop delta = fs.drop j := by
    dsimp [tail, delta]
    rw [List.drop_drop, show i + 1 + (j - (i + 1)) = j by omega]
  have hl : ((fs.drop j).filter fieldVariable).length ≤ (tail.filter fieldVariable).length := by
    rw [← hd]
    have hh := congrArg (fun t : List TypeField => (t.filter fieldVariable).length) (List.take_append_drop delta tail)
    simp only [List.filter_append, List.length_append] at hh
    omega
  rw [h₂] at hl
  have hh := congrArg List.length h₁
  simp only [List.length_cons] at hh
  change (tail.filter fieldVariable).length + 1 = (V.drop k).length at hh
  omega

theorem posF_index_same {fs V : List TypeField} {i j k : Nat}
    (p : PosF fs V i k) (q : PosF fs V j k) : i = j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (posF_index_lt p q h).elim
  · rfl
  · exact (posF_index_lt q p h).elim

/-- The two field scans stop at the same field and use the same encoded-offset address. -/
theorem next_end_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
    {N : Nat} (ne : NE N) {v w : Nat} {stf q1 st : DState} {V : List TypeField} {i k : Nat}
    (pf₁ : PosF (fsl m₁ a) V i k) (pf₂ : PosF (fsl m₂ a) V i k)
    (hk₁ : (nd m₁ a).kind = Ssz.Layout.kindContainer) (hk₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 N) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 N)
    (x28₁ : u₁.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₁ a i))
    (x28₂ : u₂.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₂ a i))
    (p₁ : LS e₁ m₁ a v stf q1 st w u₁) (p₂ : LS e₂ m₂ a v stf q1 st w u₂) :
    ∃ x₁ x₂ L₁ L₂, Acc e₁ m₁ a u₁ evs₁ x₁ L₁ ∧ Acc e₂ m₂ a u₂ evs₂ x₂ L₂ ∧ L₁ = L₂ ∧
      x₁.pc = e₁.base + BitVec.ofNat 64 (N + 56) ∧ x₂.pc = e₂.base + BitVec.ofNat 64 (N + 56) ∧
      x₁.mem = u₁.mem ∧ x₂.mem = u₂.mem ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        x₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j)) ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        x₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j)) ∧
      x₁.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m₁ stf.pos (scope m₁ a) V k) ∧
      x₂.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stopOf m₂ stf.pos (scope m₂ a) V k) ∧
      ((∃ j, PosF (fsl m₁ a) V j (k + 1) ∧ PosF (fsl m₂ a) V j (k + 1) ∧ i < j ∧
          x₁.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m₁ a j) ∧
          x₂.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m₂ a j)) ∨
        (k + 1 = V.length ∧ x₁.readReg64 (.gpr 9#5) = 0#64 ∧ x₂.readReg64 (.gpr 9#5) = 0#64)) := by
  have fend₁ := fend_of pr.he₁ hk₁
  have fend₂ := fend_of pr.he₂ hk₂
  obtain ⟨x₁, L₁, a₁, xpc₁, xm₁, regs₁, v10₁, out₁⟩ := next_end_trace pr.he₁ pr.A₁ fend₁ ne pf₁ hk₁ core₁ pc₁ x28₁ p₁
  obtain ⟨x₂, L₂, a₂, xpc₂, xm₂, regs₂, v10₂, out₂⟩ := next_end_trace pr.he₂ pr.A₂ fend₂ ne pf₂ hk₂ core₂ pc₂ x28₂ p₂
  refine ⟨x₁, x₂, L₁, L₂, a₁, a₂, ?_, xpc₁, xpc₂, xm₁, xm₂, regs₁, regs₂, v10₁, v10₂, ?_⟩
  all_goals
    rcases out₁ with ⟨j₁, h₁, hlt₁, x9₁, heq₁⟩ | ⟨hl₁, x9₁, heq₁⟩ <;>
      rcases out₂ with ⟨j₂, h₂, hlt₂, x9₂, heq₂⟩ | ⟨hl₂, x9₂, heq₂⟩
    · have hfs := PF.fsl_same pr hk₁
      have hj := posF_index_same h₁ (by rw [← hfs]; exact h₂)
      subst hj
      first
      | have hfa : fa m₂ a = fa m₁ a := funext (PF.fa_same pr)
        have hfield : (fsl m₂ a)[j₁]'h₂.1 = (fsl m₁ a)[j₁]'h₁.1 :=
          List.getElem_of_eq hfs h₂.1
        rw [heq₁, heq₂, pr.base, pge_T0 pr, pge_S0 pr, hfa, hfield]
      | exact Or.inl ⟨j₁, h₁, h₂, hlt₁, x9₁, x9₂⟩
    · have := posF_lt h₁
      omega
    · have := posF_lt h₂
      omega
    · first
      | have hfa : fa m₂ a = fa m₁ a := funext (PF.fa_same pr)
        rw [heq₁, heq₂, pr.base, pge_T0 pr, pge_S0 pr, hfa, (refAgree_of_pr pr).nd]
      | exact Or.inr ⟨hl₁, x9₁, x9₂⟩

end Ssz.ARM64.ssz_decode_value.Pub
