import SszProofs.ARM64.ssz_decode_value.LeafA2

/-!
`COPY_IN` from `Core` (see `LeafA2`):

- `ctxw`: the `ctx.write` word at any label.
- `vr_facts`: a byte of the value region in write mode.
- `enc_byte`: a byte of the encoding keeps its entry value at any label.
- `copy_dec`: the macro from `Core` at `c` to `Core` at `c + 40`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem ctx_rdv (he : entry m a) : a.ctx + 16 + 8 ≤ 2 ^ 64 ∧
    ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  exact ⟨by omega, fun q hq => Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))⟩

/-- The `ctx.write` word at a label. -/
theorem ctxw (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool}
    (c : Ctx e.base e.sha (T0 e) F (WS e m a) u) :
    u.mem.canRead (BitVec.ofNat 64 a.ctx + 16#64) 8 = true ∧
      u.mem.read64 (BitVec.ofNat 64 a.ctx + 16#64) = BitVec.ofNat 64 (ctxWrite m a.ctx) ∧
      (ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1) := by
  obtain ⟨hx, hX⟩ := ctx_rdv he
  have ok := rdok he A hx hX
  have v := rd_val0 A hx hX
  rw [← ofNat_add] at ok v
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  exact ⟨rd_perm c ok, by rw [rd_val c ok, v]; rfl, h01⟩

theorem wv_ne_iff (he : entry m a) :
    BitVec.ofNat 64 (ctxWrite m a.ctx) ≠ 0#64 ↔ writes m a = true := by
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  unfold writes
  rcases h01 with h | h <;> rw [h] <;> decide

/-- A byte of the value region in write mode. -/
theorem vr_facts (he : entry m a) (A : Adm e m a) (hw : writes m a = true) {q : Address}
    (hv : valueRegion m a q) :
    writable m a q ∧ WS e m a q ∧ (T0 e).mem.canWrite q 1 = true ∧ ¬Contract.stack e q ∧
      ¬Ssz.Layout.Within a.cursor 16 q ∧ ¬Ssz.Layout.Within (pos m a) (endAddr m a - pos m a) q := by
  have wq : writable m a q := Or.inr ⟨hw, hv⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
  obtain ⟨_, hap, _⟩ := (writeRegion_iff m a).mp wr hw
  obtain ⟨n1, _, n3, _⟩ := hap q hv
  refine ⟨wq, Or.inl wq, ?_, fun hs => (A.stackApart q hs).2.2 wq, n1, n3⟩
  rw [(enter_regs e.state 192).2.2.2.2.2, enter_canWrite]
  exact (A.writePerm _ wq).2

/-- A byte of the encoding at a label is its entry byte, and readable. -/
theorem enc_byte (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool}
    (c : Ctx e.base e.sha (T0 e) F (WS e m a) u) {q : Address} (hq : RdV m a q) :
    u.mem.read8 q = m q ∧ (T0 e).mem.canRead q 1 = true := by
  refine ⟨by rw [c.same q (rdv_not_w he A hq), read8_T0' A (rdv_not_stack A hq)], ?_⟩
  rw [(enter_regs e.state 192).2.2.2.2.2]
  exact enter_canRead _ _ _ _ 1 (A.readPerm _ (rdv_readable hq))

theorem enc_rdv {x : Nat} (hx : x < 2 ^ 64) (h1 : pos m a ≤ x) (h2 : x < endAddr m a) :
    RdV m a (BitVec.ofNat 64 x) :=
  Or.inr (Or.inr (by unfold Ssz.Layout.Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; omega))

/-- `COPY_IN` at `c` from `Core`: `k` bytes from `src` (in the encoding) to `dst`. -/
theorem copy_dec (he : entry m a) (A : Adm e m a) {c : Nat} {r n : BitVec 5} (cc : CopyIn c r n)
    (hr : r ≠ 15#5 ∧ r ≠ 16#5) (hn : n ≠ 15#5 ∧ n ≠ 16#5) {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 c) {src dst k : Nat}
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 src) (xr : u.readReg64 (.gpr r) = BitVec.ofNat 64 dst)
    (xn : u.readReg64 (.gpr n) = BitVec.ofNat 64 k) (hs1 : pos m a ≤ src) (hs2 : src + k ≤ endAddr m a)
    (hd : writes m a = true → dst + k ≤ 2 ^ 64 ∧ ∀ j, j < k → valueRegion m a (BitVec.ofNat 64 (dst + j))) :
    ∃ v evs', Core e m a v (evs ++ evs') ∧ evs'.length ≤ 5 * k + 6 ∧ v.pc = e.base + BitVec.ofNat 64 (c + 40) ∧
      (writes m a = true → ∀ j, j < k → v.mem.read8 (BitVec.ofNat 64 (dst + j)) = m (BitVec.ofNat 64 (src + j))) ∧
      (∀ p, (writes m a = true → ∀ j, j < k → p ≠ BitVec.ofNat 64 (dst + j)) → v.mem.read8 p = u.mem.read8 p) ∧
      (∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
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
  have hlen := cinTr_length e.base c (T0 e).sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)
    k (BitVec.ofNat 64 (ctxWrite m a.ctx) != 0#64)
  have core' := core.ext sg cv g
    (fun j hj => regs j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p hp => oth p (fun hw j hj h => by
      rw [ofNat_add] at h
      subst h
      exact (dstj (hiff.mp hw) j hj).2.2.2 (in_frame A (by unfold Within at hp; bv_omega))))
  refine ⟨v, _, core', hlen, pcv, fun hw j hj => ?_, fun p hp => ?_, regs⟩
  · have := cop (hiff.mpr hw) j hj
    rw [ofNat_add, ofNat_add] at this
    rw [this]; exact (enc_byte he A core.ctx (srcj j hj)).1
  · exact oth p (fun hw j hj => by rw [ofNat_add]; exact hp (hiff.mp hw) j hj)

end

end Ssz.ARM64.ssz_decode_value
