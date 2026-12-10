import SszProofs.ARM64.ssz_decode_value.PubGE0
import SszProofs.ARM64.ssz_decode_value.PathE14

/-!
Public trace, group E, part 1: the loop over the fixed size entries of a part (label 52, 7864 to 7928)
for two runs.

- `kid_agree_e`: the walk of a child call is the same for two agreeing memories.
- `pge_err_two`, `pge_here_two`: two runs that refuse end alike (`TailErrN`).
- `EIP`: `EInv` without the step count.
- `e_pre`, `e_post_ok`, `e_post_err`, `e_exit_x`: the segments of one run with their events named.
- `pge_e_loop`: the loop for two runs.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The walk of a child call is the same for two agreeing memories. -/
theorem kid_agree_e (pr : Pr e₁ e₂ m₁ m₂ a) {j : Nat} {t : SlotRef} {sc : Nat} {st : DState}
    (h : TopCall m₁ a j t sc st) : kid m₂ a j t sc st = kid m₁ a j t sc st := by
  have ha : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend, hw⟩ := nums_frame_narrow pr.he₁ ha
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk pr.he₁ h
  unfold kid
  have hcf : Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D m₂ a) =
      Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D m₁ a) := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel; rw [hS.nodesCount]
  rw [hend, hcf]
  exact Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := m₁) (m' := m₂) (d := a.desc)
    (e := endAddr m₁ a) (pos0 := pos m₁ a) pr.he₁.1.1
    (fun q hq => ha q (Or.inl hq)) (fun q hq => ha q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))) hco

/-- Two runs at label 280 with the same refusal code end alike. -/
theorem pge_here_two (pr : Pr e₁ e₂ m₁ m₂ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event} {c : Nat}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 8460) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 8460)
    (h₁ : (u₁.readReg64 (x 0)).toNat = c) (h₂ : (u₂.readReg64 (x 0)).toNat = c)
    (hw₁ : wv m₁ a = .error c) (hw₂ : wv m₂ a = .error c) : RestTwo e₁ e₂ u₁ u₂ :=
  tail_err_n e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ c
    ⟨core₁.seg, core₁.ctx, pc₁, core₁.good, hw₁, h₁, core₁.x21, core₁.saved⟩
    ⟨core₂.seg, core₂.ctx, pc₂, core₂.good, hw₂, h₂, core₂.x21, core₂.saved⟩

end

/-- `EInv` without the step count: the state at 7864 after `k` entries. -/
structure EIP (e : Env) (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (k : Nat) (u : State)
    (evs : List Event) (stk : DState) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 7864
  kle : k ≤ cnt m a
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k)
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : decFixedEntries (kid m a) (nd m a).element k stp.next (en m a).memSize b (en m a).sszSize
    (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok stk

section
variable {e : Env} {m : Bytes} {a : Args}

/-- 7864 (not the last entry) and 7868: X24 = the element's `ssz_size`; then 7872, the `DE_CHILD`. -/
theorem e_pre (he : entry m a) (A : Adm e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat}
    {u : State} {evs : List Event} {stk : DState} (I : EIP e m a r b stp k u evs stk) (hkl : k < cnt m a) :
    ∃ v, Seg e.base e.sha (ret e) u v
        [pev e.base 7864 (T0 e).sp,
          aev e.base (7864 + 4) (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) + 24#64)] ∧
      Core e m a v (evs ++ [pev e.base 7864 (T0 e).sp,
          aev e.base (7864 + 4) (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) + 24#64)]) ∧
      v.pc = e.base + BitVec.ofNat 64 7872 ∧
      (∀ j : BitVec 5, j ≠ 24#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      v.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (en m a).sszSize ∧ v.mem = u.mem := by
  have cl := e_cnt_lt F
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i7864
    (by rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 7864) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 7868
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i7868 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  refine ⟨u2, q1.trans q2, by simpa [List.append_assoc] using core2, r2.pc, fun j hj => by rw [r2.other _ hj, j1.regs], ?_, by rw [r2.mem, j1.mem]⟩
  rw [r2.val, v]; rfl

/-- After the call of entry `k` that refused: 7912 to 7212. -/
theorem e_post_err {u : State} {evs : List Event} (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7912) {c : Nat} (h0 : (u.readReg64 (x 0)).toNat = c) (hc : c ≠ 0) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 7912 (T0 e).sp] ∧
      Core e m a v (evs ++ [pev e.base 7912 (T0 e).sp]) ∧ v.pc = e.base + BitVec.ofNat 64 8460 ∧
      (v.readReg64 (x 0)).toNat = c := by
  obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 8460) core.ctx pc (by decide) i7912 (by decide)
    (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (u.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
  have core4 := core.ext q4 c4 (good_pev1 A 7912) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  exact ⟨u4, q4, core4, j4.pc, by rw [x, j4.regs]; exact h0⟩


/-- After the call of entry `k` that was accepted: 7912 to 7928, back at 7864 with `k + 1` entries. -/
theorem e_post_ok (he : entry m a) (A : Adm e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat}
    {g : State} {evs3 : List Event} {st'' : DState} (core : Core e m a g evs3)
    (pc : g.pc = e.base + BitVec.ofNat 64 7912) (h0 : g.readReg64 (x 0) = 0#64) (hkl : k < cnt m a)
    (y26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element))
    (y27 : g.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k))
    (y28 : g.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize))
    (y23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (cur : CurAt m a g st'') (si : StoresIn m a st'')
    (hw : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (en m a).memSize b (en m a).sszSize
      (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok st'') :
    ∃ w, Seg e.base e.sha (ret e) g w
        [pev e.base 7912 (T0 e).sp,
          aev e.base (7912 + 4) (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) + 32#64),
          pev e.base (7912 + 4 + 4) (T0 e).sp, pev e.base (7912 + 4 + 4 + 4) (T0 e).sp,
          pev e.base (7912 + 4 + 4 + 4 + 4) (T0 e).sp] ∧
      EIP e m a r b stp (k + 1) w (evs3 ++ [pev e.base 7912 (T0 e).sp,
          aev e.base (7912 + 4) (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) + 32#64),
          pev e.base (7912 + 4 + 4) (T0 e).sp, pev e.base (7912 + 4 + 4 + 4) (T0 e).sp,
          pev e.base (7912 + 4 + 4 + 4 + 4) (T0 e).sp]) st'' := by
  have cl := e_cnt_lt F
  obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i7912 (by rw [e_rr]; exact h0)
  have core4 := core.ext q4 c4 (good_pev1 A 7912) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
  have ok5 := rdok he A nf5 nr5
  have v5 := rd_val0 A nf5 nr5
  have g5 := good_rd A nf5 nr5 7916
  rw [← ofNat_add] at ok5 v5 g5
  obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i7916 (by decide) (by decide)
    (by rw [j4.regs]; exact y26) ok5
  have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r5.mem])
  have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r5.val, v5]; rfl
  obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i7920 (by decide) (by decide)
  have core6 := core5.ext q6 c6 (good_pev1 A 7920)
    (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
  obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i7924 (by decide) (by decide)
  have core7 := core6.ext q7 c7 (good_pev1 A 7924)
    (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
  obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 7864) c7 r7.pc (by decide) i7928 (by decide)
  have core8 := core7.ext q8 c8 (good_pev1 A 7928) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
  have m8 : u8.mem = g.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
  have y28' : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize) := by
    rw [r5.other _ (by decide), j4.regs, y28]
  have y27' : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k) := by
    rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, y27]
  refine ⟨u8, ((((q4.trans q5).trans q6).trans q7).trans q8), ⟨by simpa [List.append_assoc] using core8, j8.pc, by omega, ?_, ?_, ?_, ?_, g_cur cur m8, si, hw⟩⟩
  · rw [j8.regs, r7.val, y27']
    rw [show ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      g_sub_ofN (by omega) (by omega), Nat.sub_sub]
  · rw [j8.regs, r7.other _ (by decide), r6.val, y28', x10, ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs]
    exact y26
  · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs]
    exact y23

/-- The end of the loop: 7864 to label 288. -/
theorem e_exit_x (A : Adm e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp)
    {u : State} {evs : List Event} {stk : DState} (I : EIP e m a r b stp (cnt m a) u evs stk) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 7864 (T0 e).sp] ∧
      At288 e m a v (evs ++ [pev e.base 7864 (T0 e).sp]) stk ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok stk) := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 8300) I.core.ctx I.pc (by decide) i7864 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 7864) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  refine ⟨u1, q1, ⟨core1, j1.pc, g_cur I.cur j1.mem⟩, ?_⟩
  rw [F.walk, pe_elems_fixed F.hes F.h0 F.hdiv F.hlen, I.walk]

end

end Ssz.ARM64.ssz_decode_value.Pub
