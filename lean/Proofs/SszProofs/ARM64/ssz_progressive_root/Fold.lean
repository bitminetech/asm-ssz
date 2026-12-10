import SszProofs.ARM64.ssz_progressive_root.HashCall
import SszProofs.ARM64.ssz_progressive_root.PubBase

/-!
One turn of the second loop of `ssz_progressive_root` (2036 to 2088): the range `(lo', d')` is
stored at SP + 96, `ssz_subtree_root` runs on it into SP + 112, `ssz_hash_pair` sets
`out := hash(t, out)`.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem rootAt_congr {m₁ m₂ : Bytes} {x : Nat} (h : ∀ i, i < 32 → m₁ (addr (x + i)) = m₂ (addr (x + i))) :
    rootAt m₁ x = rootAt m₂ x := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  unfold byteAt; rw [h i hi]

/-- The leaves of the level. -/
abbrev leafR (m : Bytes) (a : ProgressiveRoot.Args) : Nat → ByteArray :=
  leafRoot (ProgressiveRoot.D m a) m (valueFuel (ProgressiveRoot.D m a)) (ProgressiveRoot.L m a)

/-- A state of the second loop. -/
structure FS (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (s1 t : State) (pcv lo' d' : Nat) (acc : ByteArray) :
    Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 pcv
  sp : t.sp = S0 e.state
  x21 : t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo'
  x22 : t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d'
  inv : Inv e m a t
  out : rootAt (fun p => t.mem.read8 p) a.out = acc

def itA (base S : BitVec 64) : List Event :=
  [aev base 2036 S true (S + 96#64), aev base 2040 S true (S + 104#64), pev base 2044 S, pev base 2048 S,
    pev base 2052 S, pev base 2056 S, pev base 2060 S]

def itB (base S : BitVec 64) : List Event := [pev base 2068 S, pev base 2072 S, pev base 2076 S, pev base 2080 S]

def itC (base S : BitVec 64) : List Event := [pev base 2088 S, pev base 2092 S]

def itD (base S : BitVec 64) : List Event :=
  [pev base 2096 S, pev base 2100 S, pev base 2104 S, pev base 2108 S, pev base 2112 S]

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem perm_st_wr (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {p : BitVec 64}
    (h : stack e p) : M.canWrite p 1 = true := by
  rw [(k p).2]; exact (A.stackPerm p h).2

theorem frame_wr (he : ProgressiveRoot.entry m a) (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {c : Nat}
    (hc : c + 8 ≤ 144) : M.canWrite (S0 e.state + BitVec.ofNat 64 c) 8 = true := by
  apply caller_write_of_bytes
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact perm_st_wr A k (frame_within he A (c := c + i) (k := 1) (by omega) (by unfold Ssz.ARM64.Within; simp))

theorem good_itA (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
      (itA e.base (S0 e.state)) := by
  apply good_of_own
  have d := S0_dist he A
  intro ev hev
  simp only [itA, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_aev d (fun p hp => Or.inl (frame_within he A (c := 96) (k := 8) (by omega) hp))
  · exact ownOk_aev d (fun p hp => Or.inl (frame_within he A (c := 104) (k := 8) (by omega) (by
      have h : S0 e.state + 104#64 = S0 e.state + BitVec.ofNat 64 104 := rfl
      rw [← h]; exact hp)))
  all_goals exact ownOk_pev d

theorem good_pev_list (he : ProgressiveRoot.entry m a) (A : Adm e m a) {evs : List Event}
    (h : ∀ ev ∈ evs, ∃ o, ev = pev e.base o (S0 e.state)) :
    Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) evs := by
  apply good_of_own
  intro ev hev
  obtain ⟨o, rfl⟩ := h ev hev
  exact ownOk_pev (S0_dist he A)

theorem fold_iter (he : ProgressiveRoot.entry m a) (A : Adm e m a) (ih : IHSub m a) {s1 t : State}
    (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1) {lo' d' : Nat} {acc : ByteArray}
    (S : FS e m a s1 t 2036 lo' d' acc) (hsp : SpineStart lo' d') (hlo : lo' < cnt m a) :
    ∃ g evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t g evs ∧
      FS e m a s1 g 2088 lo' d' (hashPair (subtreeWith (leafR m a) (cnt m a) lo' d') acc) ∧
      Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) evs ∧
      evs.length ≤ 13 + subStepsP cst K (progLv m a) + 6293 ∧
      ∃ (u7 gS v4 : State) (evsS evsH : List Event),
        evs = itA e.base (S0 e.state) ++ (mkEvent e.sha (.bl 0xfffffffffffffd80#64) u7 :: evsS ++
          (itB e.base (S0 e.state) ++ (mkEvent e.sha (.bl 0xfffffffffffff7dc#64) v4 :: evsH))) ∧
        SubOut e m a s1 u7 gS lo' d' evsS ∧ HashOut e m a s1 v4 g evsH ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u7 ∧ u7.pc = e.base + BitVec.ofNat 64 2064 ∧
        u7.sp = S0 e.state ∧ u7.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 lo' ∧
        u7.mem.read64 (S0 e.state + 104#64) = BitVec.ofNat 64 d' ∧ LvK a t.mem u7.mem ∧
        Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v4 ∧ v4.pc = e.base + BitVec.ofNat 64 2084 ∧
        v4.sp = S0 e.state ∧ LvK a gS.mem v4.mem := by
  have r := room he A
  have al := A.spAligned
  have hc := cnt_lt m a
  have hd64 : d' ≤ 64 := by obtain ⟨k, hk, hd, _⟩ := hsp; omega
  have R := regs_of so S.ctx
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t := Ctx.trans c1 S.ctx fl18
  have keep0 : Keep e.state.mem t.mem := (enter_keep _).trans c0.keep
  have alT : t.sp.toNat % 16 = 0 := by rw [S.sp]; exact S0_aligned al r.1
  have S0N := S0_toNat r.1
  have hret := (e.state.readReg64 (x 30))
  -- the two stores
  obtain ⟨u1, s1', c1', p1, m1, rg1, sp1⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) S.ctx S.pc (by decide) i2036 alT
    (by rw [S.sp]; exact frame_wr he A keep0 (c := 96) (by omega))
    (fun p hp => by
      rw [S.sp] at hp
      exact Or.inr (Or.inr (local_within' (c := 96) (k := 8) (by omega) (by omega) hp)))
  have keep1 : Keep e.state.mem u1.mem := by rw [m1]; exact keep0.trans (keep_write64 _ _ _)
  obtain ⟨u2, s2, c2, p2, m2, rg2, sp2⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c1' p1 (by decide) i2040
    (by rw [sp1]; exact alT)
    (by rw [sp1, S.sp]; exact frame_wr he A keep1 (c := 104) (by omega))
    (fun p hp => by
      rw [sp1, S.sp] at hp
      exact Or.inr (Or.inr (local_within' (c := 104) (k := 8) (by omega) (by omega) hp)))
  have sp2' : u2.sp = S0 e.state := by rw [sp2, sp1, S.sp]
  rw [S.sp] at m1 s1'
  rw [sp1, S.sp] at m2 s2
  have x22' : u1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d' := by rw [rg1, S.x22]
  have x21' : t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo' := S.x21
  rw [x22'] at m2
  rw [x21'] at m1
  -- the argument registers
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := e.state.readReg64 (x 30)) c2 p2 (by decide) i2044 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i2048 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i2052 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i2056 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_addi (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i2060 (by decide) (by decide)
  have sp4 : u4.sp = S0 e.state := c4.sp.trans so.sp
  have sp6 : u6.sp = S0 e.state := c6.sp.trans so.sp
  have chain : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 →
      u7.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h4
    rw [r7.other _ h4, r6.other _ h3, r5.other _ h2, r4.other _ h1, r3.other _ h0, rg2, rg1]
  have y0 : u7.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val,
      rg2, rg1, R.x19]
  have y1 : u7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val, r3.other _ (by decide),
      rg2, rg1, R.x20]
  have y2 : u7.readReg64 (.gpr 2#5) = S0 e.state + 96#64 := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.val]
    show u4.sp + _ = _
    rw [sp4]; congr 1
  have y3 : u7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.work := by
    rw [r7.other _ (by decide), r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      rg2, rg1, R.x23]
  have y4 : u7.readReg64 (.gpr 4#5) = S0 e.state + 112#64 := by
    rw [r7.val]
    show u6.sp + _ = _
    rw [sp6]; congr 1
  have mU : u7.mem = (t.mem.write64 (S0 e.state + 96#64) (BitVec.ofNat 64 lo')).write64 (S0 e.state + 104#64)
      (BitVec.ofNat 64 d') := by
    rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, m2, m1]
  have hr0 : u7.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 lo' := by
    rw [mU, read64_write64_sep _ _ _ _ (sep8_offsets (S0 e.state) 104 96 (Or.inr (by omega)) (by omega) (by omega)),
      read64_write64_same]
  have hr1 : u7.mem.read64 (S0 e.state + 104#64) = BitVec.ofNat 64 d' := by
    rw [mU, read64_write64_same]
  have I1 : Inv e m a u1 := inv_local he A S.inv (c := 96) (Or.inl rfl) (by rw [m1])
  have I2 : Inv e m a u2 := inv_local he A I1 (c := 104) (Or.inr rfl) (by rw [m2])
  have I7 : Inv e m a u7 := by
    have h : u7.mem = u2.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem]
    exact ⟨by rw [h]; exact I2.walk, by rw [h]; exact I2.wsz⟩
  obtain ⟨g, evsS, sgS, SO⟩ := sub_call he A ih (ret := e.state.readReg64 (x 30)) c1 c7 r7.pc hsp hlo y0 y1 y2 y3 y4
    hr0 hr1 I7
  have gk : ∀ j : BitVec 5, Kept j → j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 →
      g.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j hj h0 h1 h2 h3 h4 =>
    (SO.regs j hj).trans (chain j h0 h1 h2 h3 h4)
  have spg : g.sp = S0 e.state := SO.ctx.sp.trans so.sp
  obtain ⟨v1, q1, d1, w1⟩ := step_mov (ret := e.state.readReg64 (x 30)) SO.ctx SO.pc (by decide) i2068 (by decide)
    (by decide)
  obtain ⟨v2, q2, d2, w2⟩ := step_addi (ret := e.state.readReg64 (x 30)) d1 w1.pc (by decide) i2072 (by decide)
    (by decide)
  obtain ⟨v3, q3, d3, w3⟩ := step_mov (ret := e.state.readReg64 (x 30)) d2 w2.pc (by decide) i2076 (by decide)
    (by decide)
  obtain ⟨v4, q4, d4, w4⟩ := step_mov (ret := e.state.readReg64 (x 30)) d3 w3.pc (by decide) i2080 (by decide)
    (by decide)
  have sp2v : v2.sp = S0 e.state := d2.sp.trans so.sp
  have z0 : v4.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by
    rw [w4.other _ (by decide), w3.other _ (by decide), w2.other _ (by decide), w1.val,
      gk 19#5 (fl_kept _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), R.x19]
  have z1 : v4.readReg64 (.gpr 1#5) = S0 e.state + 112#64 := by
    rw [w4.other _ (by decide), w3.other _ (by decide), w2.val]
    show v1.sp + _ = _
    rw [show v1.sp = S0 e.state from d1.sp.trans so.sp]; congr 1
  have z2 : v4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.out := by
    rw [w4.other _ (by decide), w3.val, w2.other _ (by decide), w1.other _ (by decide),
      gk 24#5 (fl_kept _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), R.x24]
  have z3 : v4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.out := by
    rw [w4.val, w3.other _ (by decide), w2.other _ (by decide), w1.other _ (by decide),
      gk 24#5 (fl_kept _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), R.x24]
  have vm : v4.mem = g.mem := by rw [w4.mem, w3.mem, w2.mem, w1.mem]
  have Ig : Inv e m a v4 := ⟨by rw [vm]; exact SO.inv.walk, by rw [vm]; exact SO.inv.wsz⟩
  obtain ⟨g', evsH, sgH, HO⟩ := hash_call he A (ret := e.state.readReg64 (x 30)) c1 d4 w4.pc z0 z1 z2 z3 Ig
  have xk21 : g'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo' := by
    rw [HO.regs 21#5 (by unfold Kept; decide), w4.other _ (by decide), w3.other _ (by decide),
      w2.other _ (by decide), w1.other _ (by decide),
      gk 21#5 (by unfold Kept; decide) (by decide) (by decide) (by decide) (by decide) (by decide), S.x21]
  have xk22 : g'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d' := by
    rw [HO.regs 22#5 (by unfold Kept; decide), w4.other _ (by decide), w3.other _ (by decide),
      w2.other _ (by decide), w1.other _ (by decide),
      gk 22#5 (by unfold Kept; decide) (by decide) (by decide) (by decide) (by decide) (by decide), S.x22]
  have outk : rootAt (fun p => g.mem.read8 p) a.out = acc := by
    rw [← S.out]
    apply rootAt_congr
    intro i hi
    have hb : Ssz.Layout.Within a.out 32 (addr (a.out + i)) := byte_addr hi he.2.2.2.2.2.2.2.2.2.1.2
    show g.mem.read8 _ = t.mem.read8 _
    rw [SO.outk _ hb]
    show u7.mem.read8 _ = t.mem.read8 _
    have ns := ns_out A _ hb
    rw [mU, read8_write64_out _ _ _ _ (fun h => ns (frame_within he A (c := 104) (k := 8) (by omega) h)),
      read8_write64_out _ _ _ _ (fun h => ns (frame_within he A (c := 96) (k := 8) (by omega) h))]
  refine ⟨g', itA e.base (S0 e.state) ++ (mkEvent e.sha (.bl 0xfffffffffffffd80#64) u7 :: evsS ++
    (itB e.base (S0 e.state) ++ (mkEvent e.sha (.bl 0xfffffffffffff7dc#64) v4 :: evsH))), ?_, ⟨HO.ctx, HO.pc,
    HO.ctx.sp.trans so.sp, xk21, xk22, HO.inv, ?_⟩, ?_, ?_, ?_⟩
  · have h := s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (sgS.trans
      (q1.trans (q2.trans (q3.trans (q4.trans sgH)))))))))))
    rw [so.sp] at h
    simpa only [itA, itB, List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [HO.res, vm, SO.res, outk]
  · refine (good_itA he A).append (SO.good.append ((good_pev_list he A (evs := itB e.base (S0 e.state)) ?_).append HO.good))
    intro ev hev
    simp only [itB, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · have h1 := SO.steps
    have h2 := HO.steps
    simp only [itA, itB, List.length_append, List.length_cons, List.length_nil]
    omega
  · refine ⟨u7, g, v4, evsS, evsH, rfl, SO, HO, Ctx.trans c1 c7 fl18, r7.pc, c7.sp.trans so.sp, hr0, hr1, ?_,
      Ctx.trans c1 d4 fl18, w4.pc, d4.sp.trans so.sp, LvK.of_eq vm⟩
    intro i hi
    have hpl : Ssz.Layout.Within a.level levelSize (addr (a.level + i)) :=
      byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega)
        (by have : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1; exact this)
    have nsl := notStack A (Or.inl (Or.inr (Or.inl hpl)) : ProgressiveRoot.readable m a _ ∨ _)
    rw [mU, read8_write64_out _ _ _ _ (fun h => nsl (frame_within he A (c := 104) (k := 8) (by omega) h)),
      read8_write64_out _ _ _ _ (fun h => nsl (frame_within he A (c := 96) (k := 8) (by omega) h))]

end

end Ssz.ARM64.ssz_progressive_root
