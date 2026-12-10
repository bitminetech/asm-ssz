import SszProofs.ARM64.ssz_decode_value.PathE6
import SszProofs.ARM64.ssz_decode_value.PubGB2
import SszProofs.ARM64.ssz_decode_value.PathB5
import SszProofs.ARM64.ssz_decode_value.PathB1

/-!
Public trace, group B, one run: the tools.

- `Acc e m a u₀ evs₀ u L`: `Core` at `u` with the events `evs₀ ++ L` and the segment `u₀ → u` with the
  events `L`. `Acc.ext` is `Core.ext` that also keeps the segment, so the lemmas of group B can be
  stated with their events written out.
- `ErrOut`, `AtOut`: the ends of a stretch: a refusal at 8460 (`DoneErrN`), or the state at 7052.
- `done_err_ev`: a refusal exit of the table, with its two events.
- `prEv`, `partref_dec_ev`: `WRITE_PARTREF` with its events.
- `copy_dec_ev`: `COPY_IN` with its events (`cinTr`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes partRefBytes)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of `WRITE_PARTREF` at `c`. -/
def prEv (base sp : BitVec 64) (c ctx r : Nat) (w : Bool) : List Event :=
  aev base c sp false (BitVec.ofNat 64 ctx + 16#64) :: pev base (c + 4) sp ::
    (if w then [pev base (c + 8) sp, aev base (c + 12) sp true (BitVec.ofNat 64 r + BitVec.ofNat 64 0),
      aev base (c + 16) sp true (BitVec.ofNat 64 r + BitVec.ofNat 64 8)] else [])

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `Core` at `u` after the events `evs₀ ++ L`, and the segment from `u₀` with the events `L`. -/
structure Acc (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ : List Event) (u : State) (L : List Event) : Prop where
  core : Core e m a u (evs₀ ++ L)
  seg : Seg e.base e.sha (ret e) u₀ u L

theorem Acc.start {u : State} {evs : List Event} (core : Core e m a u evs) : Acc e m a u evs u [] :=
  ⟨by rw [List.append_nil]; exact core, Seg.nil u⟩

theorem Acc.of_eq {u₀ u : State} {evs₀ L L' : List Event} (h : L = L') (c : Acc e m a u₀ evs₀ u L) :
    Acc e m a u₀ evs₀ u L' := by subst h; exact c

theorem Acc.ext {u₀ u v : State} {evs₀ L evs' : List Event} (h : Acc e m a u₀ evs₀ u L)
    (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ p, Within (S0 e.state + 128#64) 32 p → v.mem.read8 p = u.mem.read8 p) :
    Acc e m a u₀ evs₀ v (L ++ evs') :=
  ⟨by rw [← List.append_assoc]; exact h.core.ext sg c g r fr, h.seg.trans sg⟩

theorem Acc.ctx {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    Ctx e.base e.sha (T0 e) F18 (WS e m a) u := h.core.ctx
theorem Acc.x19 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := h.core.x19
theorem Acc.x20 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.node := h.core.x20
theorem Acc.x21 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := h.core.x21

/-- A refusal at 8460 reached by a segment with the events `L` from `u₀`. -/
def ErrOut (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ L : List Event) (c : Nat) : Prop :=
  ∃ v, Seg e.base e.sha (ret e) u₀ v L ∧ DoneErrN e m a v (evs₀ ++ L) c

/-- The state at 8300 with the walk state `st`, reached by a segment with the events `L` from `u₀`. -/
def AtOut (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ L : List Event) (st : DState) : Prop :=
  ∃ v, Seg e.base e.sha (ret e) u₀ v L ∧ At288 e m a v (evs₀ ++ L) st

/-- A refusal exit of the table (`pev o`, `pev (o + 4)`). -/
theorem done_err_ev {u₀ u : State} {evs₀ L : List Event} {o c : Nat} (A : Adm e m a)
    (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 o) (hr : (o, c) ∈ refusals)
    (hw : wv m a = .error c) :
    ErrOut e m a u₀ evs₀ (L ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) c := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse (ret := ret e) hr core.ctx pc rfl
  have core' : Core e m a v ((evs₀ ++ L) ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) :=
    { seg := core.core.seg.trans sg, ctx := cv, good := core.core.good.append (good_pev2 A o (o + 4)),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.core.saved k hk,
      slotP := by rw [mv]; exact core.core.slotP, slotForm := by rw [mv]; exact core.core.slotForm }
  refine ⟨v, core.seg.trans sg, ?_⟩
  rw [← List.append_assoc]
  exact ⟨core'.seg, core'.ctx, pv, core'.good, hw, x0v, core'.x21, core'.saved⟩

/-- From 8456 (`OFFSET_UNORDERED`). -/
theorem done_unordered_ev {u₀ u : State} {evs₀ L : List Event} (A : Adm e m a)
    (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 8456) (hw : wv m a = .error 8) :
    ErrOut e m a u₀ evs₀ (L ++ [pev e.base 8456 (T0 e).sp]) 8 := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse_unordered (ret := ret e) core.ctx pc rfl
  have core' : Core e m a v ((evs₀ ++ L) ++ [pev e.base 8456 (T0 e).sp]) :=
    { seg := core.core.seg.trans sg, ctx := cv, good := core.core.good.append (good_pev1 A 8456),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.core.saved k hk,
      slotP := by rw [mv]; exact core.core.slotP, slotForm := by rw [mv]; exact core.core.slotForm }
  refine ⟨v, core.seg.trans sg, ?_⟩
  rw [← List.append_assoc]
  exact ⟨core'.seg, core'.ctx, pv, core'.good, hw, x0v, core'.x21, core'.saved⟩

/-- `WRITE_PARTREF` at `c` from `Core`: the `PartRef` at `r` of a part at `cc`, offsets from
`b`, `cnt` entries. -/
theorem partref_reg_ev (he : entry m a) (A : Adm e m a) {c : Nat} {rc : BitVec 5} {rn : Reg} (pcode : PECode c rc rn)
    (hrc : rc ≠ 16#5) {u₀ u : State} {evs₀ L : List Event} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 c) {r b cc cnt : Nat}
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (xc : u.readReg64 (.gpr rc) = BitVec.ofNat 64 cc) (xn : ∀ t : State, (∀ j, j ≠ 16#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      t.readReg64 rn = BitVec.ofNat 64 cnt)
    (hbc : writes m a = true → b ≤ cc) (hcc : cc < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j))) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ prEv e.base (T0 e).sp c a.ctx r (writes m a)) ∧ v.pc = e.base + BitVec.ofNat 64 (c + 20) ∧
      (∀ j, j ≠ 16#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (writes m a = true → ∀ j, j < 16 →
        Ssz.Layout.byteAt (fun p => v.mem.read8 p) (r + j) = (partRefBytes (cc - b) cnt)[j]!) ∧
      (∀ p, (writes m a = true → ∀ j, j < 16 → p ≠ BitVec.ofNat 64 (r + j)) → v.mem.read8 p = u.mem.read8 p) := by
  obtain ⟨rX, vX, _⟩ := ctxw he A core.ctx
  have hiff := wv_ne_iff he (m := m) (a := a)
  obtain ⟨hx, hX⟩ := ctx_rdv he
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (pe_plain pcode (d := 0) (by omega) (by omega))
    pcode.w0 (by decide) (by decide) (by rw [core.x19]; exact rX)
  rw [core.x19] at s1
  have v1 : u1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r1.val, core.x19, vX]
  have g1 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base c (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
    have := good_rd A hx hX c; rw [← ofNat_add] at this; exact this
  have core1 := core.ext s1 c1 g1 (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r1.mem])
  have k1 : ∀ j, j ≠ 16#5 → u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => r1.other _ hj
  by_cases hw : writes m a = true
  · obtain ⟨u2, s2, c2, j2⟩ := step_cbz_next (ret := ret e) c1 r1.pc (pe_plain pcode (d := 4) (by omega) (by omega))
      pcode.w1 (by rw [v1]; exact hiff.mpr hw)
    have core2 := core1.ext s2 c2 (good_pev1 A (c + 4)) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    obtain ⟨u3, s3, c3, r3⟩ := step_subr (ret := ret e) c2 j2.pc (pe_plain pcode (d := 8) (by omega) (by omega))
      pcode.w2 (by decide) (by decide)
    have core3 := core2.ext s3 c3 (good_pev1 A (c + 8))
      (fun j hj => r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
    have v3 : u3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (cc - b) := by
      rw [r3.val, j2.regs, j2.regs, k1 _ hrc, k1 _ (by decide), xc, x23, b_sub_ofN (hbc hw) hcc]
    have k3 : ∀ j, j ≠ 16#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [r3.other _ hj, j2.regs, k1 _ hj]
    obtain ⟨hfit, hvr⟩ := hr hw
    have byte : ∀ k, k < 16 → writable m a (BitVec.ofNat 64 (r + k)) ∧ WS e m a (BitVec.ofNat 64 (r + k)) ∧
        (T0 e).mem.canWrite (BitVec.ofNat 64 (r + k)) 1 = true ∧ ¬Contract.stack e (BitVec.ofNat 64 (r + k)) := by
      intro k hk
      obtain ⟨w1, w2, w3, w4, _, _⟩ := vr_facts he A hw (hvr k hk)
      exact ⟨w1, w2, w3, w4⟩
    have cw : ∀ (t : State), Ctx e.base e.sha (T0 e) F18 (WS e m a) t → ∀ k, k < 16 →
        t.mem.canWrite (BitVec.ofNat 64 r + BitVec.ofNat 64 k) 1 = true := fun t ct k hk => by
      rw [(ct.keep _).2, ofNat_add]; exact (byte k hk).2.2.1
    have reg : ∀ off, off + 8 ≤ 16 → ∀ p, Within (BitVec.ofNat 64 r + BitVec.ofNat 64 off) 8 p →
        writable m a p ∧ WS e m a p ∧ ¬Contract.stack e p := by
      intro off ho p hp
      obtain ⟨k, hk, rfl⟩ := b_within (by omega) hp
      rw [Nat.add_assoc]
      obtain ⟨w1, w2, _, w4⟩ := byte (off + k) (by omega)
      exact ⟨w1, w2, w4⟩
    have x22' : u3.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [k3 _ (by decide)]; exact x22
    obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := step_str (ret := ret e) c3 r3.pc
      (pe_plain pcode (d := 12) (by omega) (by omega)) pcode.w3
      (by rw [x22']; exact canWrite_range _ _ 16 0 8 (by omega) (cw u3 c3))
      (by rw [x22']; intro p hp; exact (reg 0 (by omega) p hp).2.1)
    rw [x22', v3] at m4
    rw [x22'] at s4
    have gw : ∀ off o, off + 8 ≤ 16 → Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp true (BitVec.ofNat 64 r + BitVec.ofNat 64 off)] := by
      intro off o ho
      apply good_of_own
      rw [sp_T0]
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ownOk_aev (low0 A) fun p hp => Or.inr (Or.inr ⟨fun _ => (reg off ho p hp).1, fun h => absurd h (by decide)⟩)
    have frw : ∀ off, off + 8 ≤ 16 → ∀ p, Within (S0 e.state + 128#64) 32 p →
        ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 off) 8 p := fun off ho p hp hw' =>
      (reg off ho p hw').2.2 (in_frame A (by unfold Within at hp; bv_omega))
    have core4 := core3.ext s4 c4 (gw 0 (c + 12) (by omega)) (fun j _ => g4 j)
      (fun p hp => by rw [m4]; exact read8_write64_out _ _ _ _ (frw 0 (by omega) p hp))
    have x22'' : u4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [g4]; exact x22'
    obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := step_str (ret := ret e) c4 pc4
      (pe_plain pcode (d := 16) (by omega) (by omega)) pcode.w4
      (by rw [x22'']; exact canWrite_range _ _ 16 8 8 (by omega) (cw u4 c4))
      (by rw [x22'']; intro p hp; exact (reg 8 (by omega) p hp).2.1)
    have vn := xn u4 (fun j hj => by rw [g4, k3 _ hj])
    rw [x22'', vn] at m5
    rw [x22''] at s5
    have core5 := core4.ext s5 c5 (gw 8 (c + 16) (by omega)) (fun j _ => g5 j)
      (fun p hp => by rw [m5]; exact read8_write64_out _ _ _ _ (frw 8 (by omega) p hp))
    have mem5 : u5.mem = (u.mem.write64 (BitVec.ofNat 64 r + 0#64) (BitVec.ofNat 64 (cc - b))).write64
        (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 cnt) := by
      rw [m5, m4, r3.mem, j2.mem, r1.mem]
    refine ⟨u5, core5.of_eq (by simp [prEv, hw]), by rw [pc5], fun j hj => by
      rw [g5, g4, k3 _ hj], fun _ j hj => ?_, fun p hp => ?_⟩
    · apply UInt8.toBitVec_inj.mp
      rw [pr_get _ _ _ hj]
      show u5.mem.read8 (BitVec.ofNat 64 (r + j)) = _
      rw [mem5]
      by_cases h8 : j < 8
      · have nw : ¬Within (BitVec.ofNat 64 r + 8#64) 8 (BitVec.ofNat 64 (r + j)) := by
          rw [ofNat_add, within_nat_iff (by omega)]; unfold Ssz.Layout.Within
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [if_pos h8, read8_write64_out _ _ _ _ nw]
        have ea : BitVec.ofNat 64 (r + j) = BitVec.ofNat 64 r + 0#64 + BitVec.ofNat 64 j := by
          rw [BitVec.add_zero, ofNat_add]
        rw [ea, read8_write64_at _ _ _ _ h8, b_extract_ofN _ _ (by omega)]
      · rw [if_neg h8]
        have ea : BitVec.ofNat 64 (r + j) = BitVec.ofNat 64 r + 8#64 + BitVec.ofNat 64 (j - 8) := by
          rw [ofNat_add, ofNat_add, show r + 8 + (j - 8) = r + j by omega]
        rw [ea, read8_write64_at _ _ _ _ (by omega), b_extract_ofN _ _ hcnt]
    · have n8 : ¬Within (BitVec.ofNat 64 r + 8#64) 8 p := fun hp' => by
        obtain ⟨k, hk, rfl⟩ := b_within (off := 8) (by omega) hp'
        exact hp hw (8 + k) (by omega) (congrArg (BitVec.ofNat 64) (Nat.add_assoc r 8 k))
      have n0 : ¬Within (BitVec.ofNat 64 r + 0#64) 8 p := fun hp' => by
        obtain ⟨k, hk, rfl⟩ := b_within (off := 0) (by omega) hp'
        exact hp hw k (by omega) (congrArg (BitVec.ofNat 64) (by rw [Nat.add_zero]))
      rw [mem5, read8_write64_out _ _ _ _ n8, read8_write64_out _ _ _ _ n0]
  · have h0 : ctxWrite m a.ctx = 0 := by
      unfold writes at hw; obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
      rcases h01 with h | h
      · exact h
      · exact absurd (by simp [h]) hw
    obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (ret := ret e) (d := c + 20) c1 r1.pc
      (pe_plain pcode (d := 4) (by omega) (by omega)) pcode.w1 (by rw [← BitVec.ofNat_add]) (by rw [v1, h0])
    have core2 := core1.ext s2 c2 (good_pev1 A (c + 4)) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    exact ⟨u2, core2.of_eq (by simp [prEv, hw]), j2.pc,
      fun j hj => by rw [j2.regs, k1 _ hj], fun h => absurd h hw, fun p _ => by rw [j2.mem, r1.mem]⟩


theorem partref_dec_ev (he : entry m a) (A : Adm e m a) {c : Nat} {rc rn : BitVec 5} (pcode : PartRefCode c rc rn)
    (hrc : rc ≠ 16#5) (hrn : rn ≠ 16#5) {u₀ u : State} {evs₀ L : List Event} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 c) {r b cc cnt : Nat}
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (xc : u.readReg64 (.gpr rc) = BitVec.ofNat 64 cc) (xn : u.readReg64 (.gpr rn) = BitVec.ofNat 64 cnt)
    (hbc : writes m a = true → b ≤ cc) (hcc : cc < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j))) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ prEv e.base (T0 e).sp c a.ctx r (writes m a)) ∧ v.pc = e.base + BitVec.ofNat 64 (c + 20) ∧
      (∀ j, j ≠ 16#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (writes m a = true → ∀ j, j < 16 →
        Ssz.Layout.byteAt (fun p => v.mem.read8 p) (r + j) = (partRefBytes (cc - b) cnt)[j]!) ∧
      (∀ p, (writes m a = true → ∀ j, j < 16 → p ≠ BitVec.ofNat 64 (r + j)) → v.mem.read8 p = u.mem.read8 p) :=
  partref_reg_ev he A ⟨pcode.plain, pcode.w0, pcode.w1, pcode.w2, pcode.w3, pcode.w4⟩ hrc core pc
    x22 x23 xc (fun t ht => (ht rn hrn).trans xn) hbc hcc hcnt hr

/-- `COPY_IN` at `c` from `Core`: `k` bytes from `src` (in the encoding) to `dst`. -/
theorem copy_dec_ev (he : entry m a) (A : Adm e m a) {c : Nat} {r n : BitVec 5} (cc : CopyIn c r n)
    (hr : r ≠ 15#5 ∧ r ≠ 16#5) (hn : n ≠ 15#5 ∧ n ≠ 16#5) {u₀ u : State} {evs₀ L : List Event}
    (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 c) {src dst k : Nat}
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 src) (xr : u.readReg64 (.gpr r) = BitVec.ofNat 64 dst)
    (xn : u.readReg64 (.gpr n) = BitVec.ofNat 64 k) (hs1 : pos m a ≤ src) (hs2 : src + k ≤ endAddr m a)
    (hd : writes m a = true → dst + k ≤ 2 ^ 64 ∧ ∀ j, j < k → valueRegion m a (BitVec.ofNat 64 (dst + j))) :
    ∃ v, Acc e m a u₀ evs₀ v (L ++ cinTr e.base c (T0 e).sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 src)
        (BitVec.ofNat 64 dst) k (BitVec.ofNat 64 (ctxWrite m a.ctx) != 0#64)) ∧
      v.pc = e.base + BitVec.ofNat 64 (c + 40) ∧
      (writes m a = true → ∀ j, j < k → v.mem.read8 (BitVec.ofNat 64 (dst + j)) = m (BitVec.ofNat 64 (src + j))) ∧
      (∀ p, (writes m a = true → ∀ j, j < k → p ≠ BitVec.ofNat 64 (dst + j)) → v.mem.read8 p = u.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  obtain ⟨rX, vX, _⟩ := ctxw he A core.ctx
  have hiff := wv_ne_iff he (m := m) (a := a)
  have srcj : ∀ j, j < k → RdV m a (BitVec.ofNat 64 (src + j)) := fun j hj =>
    enc_rdv (by omega) (by omega) (by omega)
  have dstj : writes m a = true → ∀ j, j < k → writable m a (BitVec.ofNat 64 (dst + j)) ∧
      WS e m a (BitVec.ofNat 64 (dst + j)) ∧ (T0 e).mem.canWrite (BitVec.ofNat 64 (dst + j)) 1 = true ∧
      ¬Contract.stack e (BitVec.ofNat 64 (dst + j)) := by
    intro hw j hj
    obtain ⟨w1, w2, w3, w4, _, _⟩ := vr_facts he A hw ((hd hw).2 j hj)
    exact ⟨w1, w2, w3, w4⟩
  obtain ⟨v, sg, cv, pcv, cop, oth, regs⟩ := copy_in (ret := ret e) cc hr hn (by decide) (by decide) (by decide)
    (by decide) core.ctx pc core.x19 rX vX x11 xr xn (by omega)
    (fun hw j hj => by
      obtain ⟨_, _, w3, _⟩ := dstj (hiff.mp hw) j hj
      rw [ofNat_add, ofNat_add]
      exact ⟨(enc_byte he A core.ctx (srcj j hj)).2, w3, (dstj (hiff.mp hw) j hj).2.1⟩)
    (fun hw j j' hj hj' h => by
      rw [ofNat_add, ofNat_add] at h
      have r1 := srcj j hj
      rw [h] at r1
      exact rdv_not_writable he r1 (dstj (hiff.mp hw) j' hj').1)
  have g := good_cin A (c := c) (k := k) (src := BitVec.ofNat 64 src) (dst := BitVec.ofNat 64 dst)
    (w := (BitVec.ofNat 64 (ctxWrite m a.ctx) != 0#64)) (ctx_rdv he).2 (ctx_rdv he).1 (fun hw j hj => by
      have hw' : BitVec.ofNat 64 (ctxWrite m a.ctx) ≠ 0#64 := by simpa using hw
      rw [ofNat_add, ofNat_add]
      exact ⟨srcj j hj, (dstj (hiff.mp hw') j hj).1⟩)
  have core' := core.ext sg cv g
    (fun j hj => regs j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p hp => oth p (fun hw j hj h => by
      rw [ofNat_add] at h
      subst h
      exact (dstj (hiff.mp hw) j hj).2.2.2 (in_frame A (by unfold Within at hp; bv_omega))))
  refine ⟨v, core', pcv, fun hw j hj => ?_, fun p hp => ?_, regs⟩
  · have := cop (hiff.mpr hw) j hj
    rw [ofNat_add, ofNat_add] at this
    rw [this]; exact (enc_byte he A core.ctx (srcj j hj)).1
  · exact oth p (fun hw j hj => by rw [ofNat_add]; exact hp (hiff.mp hw) j hj)


end

end Ssz.ARM64.ssz_decode_value.Pub
