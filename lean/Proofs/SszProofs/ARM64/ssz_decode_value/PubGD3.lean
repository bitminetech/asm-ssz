import SszProofs.ARM64.ssz_decode_value.PubGD2
import SszProofs.ARM64.ssz_decode_value.PubGB0

/-!
Public trace, group D, one run after the call: 5624 to label 288 (accepted) or label 280 (refused)
with the events written out.

- `dErrEv`, `d_post_err`: the child refused: 5624 to 7212 (`DoneErrN`).
- `dWriteEv`, `d_write_x`: write mode, 5640 to 5652 (the `PartRef` stores), to `At288`.
- `dOkEv`, `d_post_ok`: the child accepted: 5624 to 7052 (`At288`), the walk's state is the
  child's state with the `PartRef` store.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of 5624 when the child refused. -/
def dErrEv (b sp : BitVec 64) : List Event := [pev b 5624 sp]

/-- The events of 5640 to 5652 (write mode). -/
def dWriteEv (b sp : BitVec 64) (r : Nat) : List Event :=
  [pev b 5640 sp, aev b 5644 sp true (BitVec.ofNat 64 r + 0#64), aev b 5648 sp true (BitVec.ofNat 64 r + 8#64),
    pev b 5652 sp]

/-- The events of 5624 to 5652 when the child accepted. -/
def dOkEv (b sp : BitVec 64) (ctx r : Nat) (w : Bool) : List Event :=
  pev b 5624 sp :: pev b 5628 sp :: aev b 5632 sp false (BitVec.ofNat 64 ctx + 16#64) :: pev b 5636 sp ::
    (if w then dWriteEv b sp r else [pev b 5652 sp])

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The child refused (5624, `cbnz x0`): to label 280. -/
theorem d_post_err (he : entry m a) (A : Adm e m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hs0 : (nd m a).sszSize = 0) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {g : State} {evs : List Event} {c : Nat} (core : Core e m a g evs) (pc : g.pc = e.base + BitVec.ofNat 64 5624)
    (h0 : (g.readReg64 (x 0)).toNat = c) (hc : c ≠ 0)
    (hk' : kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) = .error c) :
    ∃ v, Seg e.base e.sha (ret e) g v (dErrEv e.base (T0 e).sp) ∧
      DoneErrN e m a v (evs ++ dErrEv e.base (T0 e).sp) c := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 7212) core.ctx pc (by decide) i5624 (by decide)
    (by rw [d_rr]; intro hz; apply hc; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
  have core1 := core.ext q1 c1 (good_pev1 A 5624) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  have hw : wv m a = .error c := by
    rw [wv_eq, d_step he hpl hs0 hk, hk'] <;> rfl
  exact ⟨u1, q1, core1.seg, core1.ctx, j1.pc, core1.good, hw, by rw [x, j1.regs]; exact h0, core1.x21, core1.saved⟩

/-- Write mode, 5640 to 5652: the `PartRef` stores, to label 288. -/
theorem d_write_x (bl : BaseLe) (he : entry m a) (A : Adm e m a) (hw : writes m a = true)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    {g : State} {evs : List Event} {st1 : DState} (core : Core e m a g evs)
    (pc : g.pc = e.base + BitVec.ofNat 64 5640)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (x27 : g.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1)
    (cur : CurAt m a g st1) (si : StoresIn m a st1) :
    ∃ v, Seg e.base e.sha (ret e) g v (dWriteEv e.base (T0 e).sp (slotRef m a).p) ∧
      At288 e m a v (evs ++ dWriteEv e.base (T0 e).sp (slotRef m a).p)
        (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1)) := by
  have hbn := bl m a he hw hpl hs0
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  obtain ⟨hr16, vr⟩ := pr_region he hw hpl hs0
  generalize hP : (slotRef m a).p = r at hr16 vr x22 ⊢
  have vf := fun k (hk : k < 16) => g_vr he A hw (vr k hk)
  -- 5640: next - b
  obtain ⟨u1, q1, c1, r1⟩ := step_subr (ret := ret e) core.ctx pc (by decide) i5640 (by decide) (by decide)
  have x16 : u1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (next m a - (slotRef m a).b) := by
    rw [r1.val, x26, x23, g_sub_ofN hbn hn64]
  have core1 := core.ext q1 c1 (good_pev1 A 5640)
    (fun j hj => r1.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  have y22 : u1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [r1.other _ (by decide), x22]
  have y27 : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [r1.other _ (by decide), x27]
  have inW : ∀ (c : Nat), c + 8 ≤ 16 → ∀ q, Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8 q →
      ∃ k, k < 16 ∧ q = BitVec.ofNat 64 (r + k) := by
    intro c hc q hq
    refine ⟨(q - BitVec.ofNat 64 r).toNat, ?_, ?_⟩
    · unfold Within at hq; bv_omega
    · rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have cw : ∀ (u : State), Ctx e.base e.sha (T0 e) F18 (WS e m a) u → ∀ k, k < 16 →
      u.mem.canWrite (BitVec.ofNat 64 r + BitVec.ofNat 64 k) 1 = true := fun u cu k hk => by
    rw [(cu.keep _).2, ofNat_add]; exact (vf k hk).2.2.1
  -- 5644: str x16, [x22]
  obtain ⟨u2, q2, c2, pc2, m2, k2, _⟩ := step_str (ret := ret e) core1.ctx r1.pc (by decide) i5644
    (by rw [y22]; exact canWrite_range _ _ 16 0 8 (by omega) (cw _ core1.ctx))
    (fun q hq => by
      rw [y22] at hq
      obtain ⟨k, hk, rfl⟩ := inW 0 (by omega) q hq
      exact (vf k hk).2.1)
  rw [y22, x16] at m2
  rw [y22] at q2
  have nst : ∀ (c : Nat), c + 8 ≤ 16 → ∀ q, Contract.stack e q →
      ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8 q := by
    intro c hc q hs hq
    obtain ⟨k, hk, rfl⟩ := inW c hc q hq
    exact (vf k hk).2.2.2.1 hs
  have frs : ∀ q, Within (S0 e.state + 128#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have core2 := core1.ext q2 c2 (wr_good A hw (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := inW 0 (by omega) p hp; exact vr k hk) 5644) (fun j _ => k2 j)
    (fun q hq => by rw [m2]; exact read8_write64_out _ _ _ _ (nst 0 (by omega) q (frs q hq)))
  -- 5648: str x27, [x22, #8]
  have z22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [k2, y22]
  have z27 : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [k2, y27]
  obtain ⟨u3, q3, c3, pc3, m3, k3, _⟩ := step_str (ret := ret e) c2 pc2 (by decide) i5648
    (by rw [z22]; exact canWrite_range _ _ 16 8 8 (by omega) (cw _ c2))
    (fun q hq => by
      rw [z22] at hq
      obtain ⟨k, hk, rfl⟩ := inW 8 (by omega) q hq
      exact (vf k hk).2.1)
  rw [z22, z27] at m3
  rw [z22] at q3
  have core3 := core2.ext q3 c3 (wr_good A hw (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := inW 8 (by omega) p hp; exact vr k hk) 5648) (fun j _ => k3 j)
    (fun q hq => by rw [m3]; exact read8_write64_out _ _ _ _ (nst 8 (by omega) q (frs q hq)))
  -- 5652: b 7052
  obtain ⟨u4, q4, c4, j4⟩ := step_b (ret := ret e) (d := 7052) c3 pc3 (by decide) i5652 (by decide)
  have core4 := core3.ext q4 c4 (good_pev1 A 5652) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  have mem4 : u4.mem = (((g.mem.write64 (BitVec.ofNat 64 r + 0#64)
      (BitVec.ofNat 64 (next m a - (slotRef m a).b))).write64 (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 1))) := by
    rw [j4.mem, m3, m2, r1.mem]
  have curb : ∀ i, i < 16 → ∀ c, c + 8 ≤ 16 → ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8
      (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi c hc hq
    obtain ⟨k, hk, he'⟩ := inW c hc _ hq
    apply (vf k hk).2.2.2.2
    rw [← he']
    have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
    unfold Ssz.Layout.Within Ssz.Layout.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have cb : ∀ i, i < 16 → u4.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = g.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    rw [mem4, read8_write64_out _ _ _ _ (curb i hi 8 (by omega)),
      read8_write64_out _ _ _ _ (by have := curb i hi 0 (by omega); rwa [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl])]
  have sg : Seg e.base e.sha (ret e) g u4 (dWriteEv e.base (T0 e).sp r) := q1.trans (q2.trans (q3.trans q4))
  refine ⟨u4, sg, by simpa only [dWriteEv, List.append_assoc, List.cons_append, List.nil_append] using core4,
    j4.pc, ⟨?_, ?_, fun _ => ?_⟩⟩
  · show u64At (fun q => u4.mem.read8 q) a.cursor = st1.pos
    rw [← cur.pos]
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => cb i (by omega)
  · show u64At (fun q => u4.mem.read8 q) (a.cursor + 8) = st1.next % 2 ^ 64
    rw [← cur.next]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    rw [show a.cursor + 8 + i = a.cursor + (8 + i) by omega]
    exact cb (8 + i) (by omega)
  · rw [mem4]
    exact pr_stores hr16 hbn hn64 (by decide) (fun x y h => (si hw x y h).1) (cur.stores hw)

/-- The child accepted: 5624 to label 288. -/
theorem d_post_ok (bl : BaseLe) (he : entry m a) (A : Adm e m a)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    {g : State} {evs : List Event} {st1 : DState} (core : Core e m a g evs)
    (pc : g.pc = e.base + BitVec.ofNat 64 5624)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (h0 : g.readReg64 (x 0) = 0#64) (cur : CurAt m a g st1) (si : StoresIn m a st1) :
    ∃ v, Seg e.base e.sha (ret e) g v (dOkEv e.base (T0 e).sp a.ctx (slotRef m a).p (writes m a)) ∧
      At288 e m a v (evs ++ dOkEv e.base (T0 e).sp a.ctx (slotRef m a).p (writes m a))
        (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1)) := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i5624 (by rw [d_rr]; exact h0)
  have core1 := core.ext q1 c1 (good_pev1 A 5624) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  obtain ⟨u2, q2, c2, r2⟩ := step_movz (ret := ret e) c1 j1.pc (by decide) i5628 (by decide) (by decide)
  have core2 := core1.ext q2 c2 (good_pev1 A 5628)
    (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
  obtain ⟨ok, v, h01, gw⟩ := ctx_word he A 5632
  obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i5632 (by decide) (by decide)
    core2.x19 ok
  have core3 := core2.ext q3 c3 gw (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r3.mem])
  have x16 : u3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r3.val, v]
  have kk : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := by
    intro j h16 h27
    rw [r3.other _ h16, r2.other _ h27, j1.regs]
  have m3 : u3.mem = g.mem := by rw [r3.mem, r2.mem, j1.mem]
  have y27 : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [r3.other _ (by decide), r2.val]; rfl
  by_cases hw : writes m a = true
  · have hw1 : ctxWrite m a.ctx = 1 := (g_wr_iff he).mp hw
    obtain ⟨u4, q4, c4, j4⟩ := step_cbz_next (ret := ret e) c3 r3.pc (by decide) i5636 (by rw [x16, hw1]; decide)
    have core4 := core3.ext q4 c4 (good_pev1 A 5636) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    obtain ⟨w, sgw, A288⟩ := d_write_x bl he A hw hpl hs0 core4 j4.pc
      (by rw [j4.regs, kk _ (by decide) (by decide), x22]) (by rw [j4.regs, kk _ (by decide) (by decide), x23])
      (by rw [j4.regs, kk _ (by decide) (by decide), x26]) (by rw [j4.regs, y27])
      (g_cur cur (by rw [j4.mem, m3])) si
    refine ⟨w, ?_, ?_⟩
    · have := q1.trans (q2.trans (q3.trans (q4.trans sgw)))
      simpa only [sp_T0, Bool.false_eq_true, List.cons_append, List.nil_append, dOkEv, hw, if_true] using this
    · simpa only [sp_T0, Bool.false_eq_true, List.cons_append, List.nil_append, dOkEv, hw, if_true, List.append_assoc, List.cons_append, List.nil_append] using A288
  · have hw0 : ctxWrite m a.ctx = 0 := by
      rcases h01 with h | h
      · exact h
      · exact absurd ((g_wr_iff he).mpr h) hw
    obtain ⟨u4, q4, c4, j4⟩ := step_cbz_taken (ret := ret e) (d := 5652) c3 r3.pc (by decide) i5636 (by decide)
      (by rw [x16, hw0])
    have core4 := core3.ext q4 c4 (good_pev1 A 5636) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    obtain ⟨u5, q5, c5, j5⟩ := step_b (ret := ret e) (d := 7052) c4 j4.pc (by decide) i5652 (by decide)
    have core5 := core4.ext q5 c5 (good_pev1 A 5652) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
    have m5 : u5.mem = g.mem := by rw [j5.mem, j4.mem, m3]
    refine ⟨u5, ?_, ?_⟩
    · have := q1.trans (q2.trans (q3.trans (q4.trans q5)))
      simpa only [sp_T0, Bool.false_eq_true, List.cons_append, List.nil_append, dOkEv, hw, if_false] using this
    · refine ⟨by simpa only [sp_T0, Bool.false_eq_true, List.cons_append, List.nil_append, dOkEv, hw, if_false, List.append_assoc, List.cons_append, List.nil_append] using core5,
        j5.pc, ⟨?_, ?_, fun h => absurd h hw⟩⟩
      · rw [m5]; exact cur.pos
      · rw [m5]; exact cur.next

end

end Ssz.ARM64.ssz_decode_value.Pub
