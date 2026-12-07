import SszProofs.ARM64.ssz_decode_value.PubALeaf2

/-!
Piece `PathAP`, the end of the fixed size leaf (5424 to 7052) of one run, with the events named:
`cursor.pos := pos + ssz_size`, `COPY_IN` of the encoding bytes to `slot.p` (write mode), `b 288`.

- `copy_dec'`: `copy_dec` with the segment and its events (`cinTr`) in the statement.
- `leaf_end`: from 5424 to the state at 7052 with the walk state `leafSt`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

theorem wr_bool (he : entry m a) : (BitVec.ofNat 64 (ctxWrite m a.ctx) != 0#64) = writes m a := by
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  unfold writes
  rcases h01 with h | h <;> rw [h] <;> decide

/-- `COPY_IN` at `c` from `Core`, with the segment: `k` bytes from `src` (in the encoding) to `dst`. -/
theorem copy_dec' (he : entry m a) (A : Adm e m a) {c : Nat} {r n : BitVec 5} (cc : CopyIn c r n)
    (hr : r ≠ 15#5 ∧ r ≠ 16#5) (hn : n ≠ 15#5 ∧ n ≠ 16#5)
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 c) {src dst k : Nat}
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 src) (xr : u.readReg64 (.gpr r) = BitVec.ofNat 64 dst)
    (xn : u.readReg64 (.gpr n) = BitVec.ofNat 64 k) (hs1 : pos m a ≤ src) (hs2 : src + k ≤ endAddr m a)
    (hd : writes m a = true → dst + k ≤ 2 ^ 64 ∧ ∀ j, j < k → valueRegion m a (BitVec.ofNat 64 (dst + j))) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (cinTr e.base c (T0 e).sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst) k (writes m a)) ∧
      Core e m a v (evs ++ cinTr e.base c (T0 e).sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 src)
        (BitVec.ofNat 64 dst) k (writes m a)) ∧ v.pc = e.base + BitVec.ofNat 64 (c + 40) ∧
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
  rw [wr_bool he] at sg core'
  refine ⟨v, sg, core', pcv, fun hw j hj => ?_, fun p hp => ?_, regs⟩
  · have := cop (hiff.mpr hw) j hj
    rw [ofNat_add, ofNat_add] at this
    rw [this]; exact (enc_byte he A core.ctx (srcj j hj)).1
  · exact oth p (fun hw j hj => by rw [ofNat_add]; exact hp (hiff.mp hw) j hj)

/-- The events of the end of the leaf: `cursor.pos := ..` (5424), `COPY_IN` (5428), `b 288` (5468). -/
def lE (b S C X src dst : BitVec 64) (k : Nat) (w : Bool) : List Event :=
  aev b 5424 S true (C + 0#64) :: (cinTr b 5428 S X src dst k w ++ [pev b 5468 S])

/-- From 5424 with every check passed: the state at 7052 with the walk state `leafSt`. -/
theorem leaf_end (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 5424)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lE e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 (pos m a))
          (BitVec.ofNat 64 (slotRef m a).p) (nd m a).sszSize (writes m a)) ∧
      At288 e m a v (evs ++ lE e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx)
          (BitVec.ofNat 64 (pos m a)) (BitVec.ofNat 64 (slotRef m a).p) (nd m a).sszSize (writes m a))
        (leafSt m a) := by
  have core := d.pl.core
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have sslt := ssz_lt he
  obtain ⟨u1, s1, c1, pc1, m1, g1, _⟩ := step_str (ret := ret e) core.ctx d.pl.pc (by decide) i5424
    (by rw [core.x21]; exact canWrite_range _ _ 16 0 8 (by omega) (fun k hk => cur_wr_u A hc core.ctx hk))
    (by rw [core.x21]; intro p hp; refine Or.inl (Or.inl ?_)
        rw [ofNat_add, within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega)
  rw [core.x21, d.x12] at m1
  rw [core.x21] at s1
  have cur1 : CurAt m a u1 { st0 m a with pos := pos m a + (nd m a).sszSize } :=
    cur_pos he d.pl.cur rfl m1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have core1 := core.ext s1 c1 (good_cur he A (c := 0) (by omega) 5424 true)
    (fun j _ => g1 j)
    (fun p hp => by
      rw [m1]
      apply read8_write64_out
      intro hw
      apply cur_not_fr A (p := p) _ (by rw [sp_T0]; exact hp)
      rw [ofNat_add, within_nat_iff (by omega)] at hw; unfold Ssz.Layout.Within at hw ⊢; omega)
  obtain ⟨u2, s2, core2, pc2, cop, oth, regs2⟩ := copy_dec' he A copyIn5428 (by decide) (by decide) core1 pc1
    (src := pos m a) (dst := (slotRef m a).p) (k := (nd m a).sszSize)
    (by rw [g1]; exact d.x11) (by rw [g1]; exact d.pl.regs.x22) (by rw [g1]; exact d.pl.x10) (Nat.le_refl _) hfit
    (fun hw => leaf_vr he hw hpl hz hk9 hk7)
  obtain ⟨u3, s3, c3, j3⟩ := step_b (ret := ret e) (d := 7052) core2.ctx pc2 (by decide) i5468 (by decide)
  have core3 := core2.ext s3 c3 (good_pev1 A 5468) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
  have curb : ∀ i, i < 16 → u3.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u1.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    rw [j3.mem]
    apply oth
    intro hw j hj h
    have hv := (leaf_vr he hw hpl hz hk9 hk7).2 j hj
    rw [← h] at hv
    exact (vr_facts he A hw hv).2.2.2.2.1 (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have cur3 := cur_keep cur1 rfl curb
  have cur' : CurAt m a u3 (leafSt m a) := by
    refine ⟨cur3.pos, cur3.next, fun hw q x h => ?_⟩
    simp only [leafSt, st0, Ssz.Reference.DState.store, List.nil_append, lastStore] at h
    split at h
    · rename_i hq
      simp only [Option.some.injEq] at h
      subst h
      rw [Ssz.Layout.bytesAt_size] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hj : q - (slotRef m a).p < (nd m a).sszSize := by omega
      rw [Ssz.Proofs.Reference.DecodeStores.bytesAt_get! _ _ _ hj]
      have cp := cop hw _ hj
      rw [show (slotRef m a).p + (q - (slotRef m a).p) = q by omega, ← j3.mem] at cp
      unfold Ssz.Layout.byteAt
      exact congrArg (fun b => (⟨b⟩ : UInt8)) cp
    · exact absurd h (by simp)
  have hL : ∀ (x p : Event) (C : List Event), ((evs ++ [x]) ++ C) ++ [p] = evs ++ (x :: (C ++ [p])) := by
    intros; simp
  rw [hL] at core3
  exact ⟨u3, s1.trans (s2.trans s3), core3, j3.pc, cur'⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
