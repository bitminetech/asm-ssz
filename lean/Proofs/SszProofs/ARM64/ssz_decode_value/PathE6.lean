import SszProofs.ARM64.ssz_decode_value.PathE5
import SszProofs.ARM64.ssz_decode_value.LeafA3
import SszProofs.Reference.DecodeRequests

/-!
Group (e), the `WRITE_PARTREF` macro with any count register (2864, 2980 with `xzr`, 3212),
and its effect on the walk state.

The macro proof follows group B's `partref_dec` (PathB1.lean), with the count register any
`Reg` (2996 stores `xzr`); the names here carry the prefix `pe_` so that both files can be
imported together.

- `PECode c rc rn`: the five words at `c` (part address X`rc`, count `rn`).
- `pe_partref`: from `Core` at `c` to `Core` at `c + 20`; in write mode the 16 bytes at `r`
  are `partRefBytes (part − b) count`, every other byte is kept.
- `pe_holds_snoc`: the stores of a walk state after one more store.
- `PartBase`: Reference request (a place slot of a variable size node has `b ≤ next` in write
  mode); `pe_base`: `b ≤ next` of the part.
- `pe_final`: the walk's final state from an accepted part state; `pe_region`: in write mode the
  16 bytes of the `PartRef` lie in the value region and every stored address is below 2^64.
- `pe_cur_store`: `CurAt` after the macro.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes partRefBytes)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pe_u64Bytes_get (v k : Nat) (hk : k < 8) : ((u64Bytes v)[k]!).toBitVec = BitVec.ofNat 8 (v / 256 ^ k) := by
  simp [u64Bytes, hk]
  rfl

theorem pe_extract (n k : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).extractLsb' (8 * k) 8 = BitVec.ofNat 8 (n / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

theorem pe_sub {x y : Nat} (hab : y ≤ x) (ha : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x - y < 2 ^ 64)]
  omega

theorem pe_holds_snoc {M : Crypto.Baseline.Memory} {ws : List (Nat × ByteArray)} {x : Nat} {B : ByteArray}
    (h1 : ∀ j, j < B.size → Ssz.Layout.byteAt M (x + j) = B[j]!)
    (h2 : ∀ q y, lastStore ws q = some y → ¬(x ≤ q ∧ q < x + B.size) → Ssz.Layout.byteAt M q = y) :
    HoldsStores M (ws ++ [(x, B)]) := by
  intro q y h
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append] at h
  by_cases hin : x ≤ q ∧ q < x + B.size
  · simp only [lastStore, if_pos hin, Option.some_or, Option.some.injEq] at h
    subst h
    have := h1 (q - x) (by omega)
    rwa [show x + (q - x) = q by omega] at this
  · simp only [lastStore, if_neg hin, Option.none_or] at h
    exact h2 q y h hin

theorem pe_pr_get (o c j : Nat) (hj : j < 16) :
    ((partRefBytes o c)[j]!).toBitVec =
      if j < 8 then BitVec.ofNat 8 (o / 256 ^ j) else BitVec.ofNat 8 (c / 256 ^ (j - 8)) := by
  unfold partRefBytes
  rw [Ssz.Proofs.Reference.DecodeStores.ba_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
  by_cases h8 : j < 8
  · rw [if_pos h8, if_pos h8, pe_u64Bytes_get _ _ h8]
  · rw [if_neg h8, if_neg h8, pe_u64Bytes_get _ _ (by omega)]

theorem pe_pr_size (o c : Nat) : (partRefBytes o c).size = 16 := by
  unfold partRefBytes
  rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]

/-- The five words of `WRITE_PARTREF` at `c`: part address X`rc`, count `rn`. -/
structure PECode (c : Nat) (rc : BitVec 5) (rn : Reg) : Prop where
  plain : 1504 ≤ c ∧ c + 20 ≤ 3540 ∧ c % 4 = 0
  w0 : instrAt c = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 19#5) 16#64))
  w1 : instrAt (c + 4) = some (.cbz .W64 false (.gpr 16#5) 16#64)
  w2 : instrAt (c + 8) = some (.addSubShift .W64 .SUB (.gpr 16#5) (.gpr rc) (.gpr 23#5) .LSL 0)
  w3 : instrAt (c + 12) = some (.str .X64 (.gpr 16#5) (.Offset (.gpr 22#5) 0#64))
  w4 : instrAt (c + 16) = some (.str .X64 rn (.Offset (.gpr 22#5) 8#64))

theorem peCode2864 : PECode 2864 28#5 (.gpr 27#5) := ⟨by decide, i2864, i2868, i2872, i2876, i2880⟩
theorem peCode2980 : PECode 2980 28#5 .xzr := ⟨by decide, i2980, i2984, i2988, i2992, i2996⟩
theorem peCode3212 : PECode 3212 28#5 (.gpr 27#5) := ⟨by decide, i3212, i3216, i3220, i3224, i3228⟩

theorem pe_plain {c d : Nat} {rc : BitVec 5} {rn : Reg} (cc : PECode c rc rn) (hd : d ≤ 16) (h4 : d % 4 = 0) :
    Plain (c + d) :=
  ⟨by have := cc.plain.1; omega, by have := cc.plain.2.1; omega, by have := cc.plain.2.2; omega⟩

theorem pe_within8 {r off : Nat} (hr : r + off + 8 ≤ 2 ^ 64) {q : BitVec 64}
    (h : Within (BitVec.ofNat 64 r + BitVec.ofNat 64 off) 8 q) : ∃ k, k < 8 ∧ q = BitVec.ofNat 64 (r + off + k) := by
  rw [ofNat_add, within_nat_iff hr] at h
  unfold Ssz.Layout.Within at h
  refine ⟨q.toNat - (r + off), by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- `WRITE_PARTREF` at `c` from `Core`: the `PartRef` at `r` of a part at `cc`, offsets from
`b`, `cnt` entries (`rn` any register that holds `cnt` while only X16 changes). -/
theorem pe_partref (he : entry m a) (A : Adm e m a) {c : Nat} {rc : BitVec 5} {rn : Reg} (pcode : PECode c rc rn)
    (hrc : rc ≠ 16#5) {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 c) {r b cc cnt : Nat}
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (xc : u.readReg64 (.gpr rc) = BitVec.ofNat 64 cc)
    (xn : ∀ t : State, (∀ j, j ≠ 16#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) →
      t.readReg64 rn = BitVec.ofNat 64 cnt)
    (hbc : writes m a = true → b ≤ cc) (hcc : cc < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j))) :
    ∃ v evs', Core e m a v (evs ++ evs') ∧ evs'.length ≤ 5 ∧ v.pc = e.base + BitVec.ofNat 64 (c + 20) ∧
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
      rw [r3.val, j2.regs, j2.regs, k1 _ hrc, k1 _ (by decide), xc, x23, pe_sub (hbc hw) hcc]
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
      obtain ⟨k, hk, rfl⟩ := pe_within8 (by omega) hp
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
    have vn : u4.readReg64 rn = BitVec.ofNat 64 cnt := xn u4 (fun j hj => by rw [g4, k3 _ hj])
    rw [x22'', vn] at m5
    rw [x22''] at s5
    have core5 := core4.ext s5 c5 (gw 8 (c + 16) (by omega)) (fun j _ => g5 j)
      (fun p hp => by rw [m5]; exact read8_write64_out _ _ _ _ (frw 8 (by omega) p hp))
    have mem5 : u5.mem = (u.mem.write64 (BitVec.ofNat 64 r + 0#64) (BitVec.ofNat 64 (cc - b))).write64
        (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 cnt) := by
      rw [m5, m4, r3.mem, j2.mem, r1.mem]
    refine ⟨u5, _, by simpa only [List.append_assoc] using core5, by simp, by rw [pc5], fun j hj => by
      rw [g5, g4, k3 _ hj], fun _ j hj => ?_, fun p hp => ?_⟩
    · apply UInt8.toBitVec_inj.mp
      rw [pe_pr_get _ _ _ hj]
      show u5.mem.read8 (BitVec.ofNat 64 (r + j)) = _
      rw [mem5]
      by_cases h8 : j < 8
      · rw [if_pos h8, read8_write64_out _ _ _ _ (by
          unfold Within; rw [← ofNat_add]; bv_omega)]
        have ea : BitVec.ofNat 64 (r + j) = BitVec.ofNat 64 r + 0#64 + BitVec.ofNat 64 j := by
          rw [BitVec.add_zero, ofNat_add]
        rw [ea, read8_write64_at _ _ _ _ h8, pe_extract _ _ (by omega)]
      · rw [if_neg h8]
        have ea : BitVec.ofNat 64 (r + j) = BitVec.ofNat 64 r + 8#64 + BitVec.ofNat 64 (j - 8) := by
          rw [ofNat_add, ofNat_add, show r + 8 + (j - 8) = r + j by omega]
        rw [ea, read8_write64_at _ _ _ _ (by omega), pe_extract _ _ hcnt]
    · rw [mem5, read8_write64_out, read8_write64_out]
      · intro hp'
        obtain ⟨k, hk, rfl⟩ := pe_within8 (off := 0) (by omega) (by simpa using hp')
        exact hp hw k (by omega) rfl
      · intro hp'
        obtain ⟨k, hk, rfl⟩ := pe_within8 (off := 8) (by omega) hp'
        exact hp hw (8 + k) (by omega) (by rw [Nat.add_assoc])
  · have h0 : ctxWrite m a.ctx = 0 := by
      unfold writes at hw; obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
      rcases h01 with h | h
      · exact h
      · exact absurd (by simp [h]) hw
    obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (ret := ret e) (d := c + 20) c1 r1.pc
      (pe_plain pcode (d := 4) (by omega) (by omega)) pcode.w1 (by rw [← BitVec.ofNat_add]) (by rw [v1, h0])
    have core2 := core1.ext s2 c2 (good_pev1 A (c + 4)) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    exact ⟨u2, _, by simpa only [List.append_assoc] using core2, by simp, j2.pc,
      fun j hj => by rw [j2.regs, k1 _ hj], fun h => absurd h hw, fun p _ => by rw [j2.mem, r1.mem]⟩

end

end Ssz.ARM64.ssz_decode_value
