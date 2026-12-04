import SszProofs.ARM64.ssz_decode_value.PathB2

/-!
Group (b), the end of a `ByteList` part (2004 to 2084): `WRITE_PARTREF`, `COPY_IN` of the
`scope` encoding bytes to `cursor.next`, `cursor.next := next + round8 scope`, `b 288`.

- `blSt`: the walk state of an accepted `ByteList` part.
- `cur_rd8`, `vr_not_cur`: cursor reads; a byte of the value region is not a cursor byte.
- `bl_tail`: from the state at 2004, `Done` by `J288`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes partRefBytes bytesAt roundUp8)
open Ssz.Reference (DState DecChild decStep decFinish decPart nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk state of an accepted `ByteList` part. -/
def blSt (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : DState :=
  { (({ stp with pos := stp.pos + scope m a }.store (partRefWrite r stp.next b (scope m a))).store
      (stp.next, bytesAt m stp.pos (scope m a))) with next := stp.next + roundUp8 (scope m a) }

theorem blSt_writes (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (h : stp.writes = []) :
    (blSt m a r b stp).writes =
      [] ++ [(r, partRefBytes (stp.next - b) (scope m a))] ++ [(stp.next, bytesAt m stp.pos (scope m a))] := by
  simp only [blSt, Ssz.Reference.DState.store, h, partRefWrite]; rfl

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem cur_rd8 (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (c : Ctx e.base e.sha (T0 e) F W u) (off : Nat) (ho : off + 8 ≤ 16) :
    u.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 off) 8 = true := by
  have h : ∀ k, k < 16 → u.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (c.keep _).1 (cur_rd_T0 he A hk); simpa using this
  exact canRead_range _ _ 16 off 8 ho h

theorem vr_not_cur (he : entry m a) (A : Adm e m a) (hw : writes m a = true) {q : Address}
    (hv : valueRegion m a q) (off : Nat) (ho : off + 8 ≤ 16) :
    ¬Within (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 off) 8 q := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro h
  apply (vr_facts he A hw hv).2.2.2.2.1
  rw [ofNat_add, within_nat_iff (by omega)] at h; unfold Ssz.Layout.Within at h ⊢; omega

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := (ofNat_eq_iff hx hy).mp h

/-- The end of a `ByteList` part, from 2004. -/
theorem bl_tail (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a) (hB : 2 ^ 70 ≤ stB m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs) (hl : evs.length ≤ 100)
    (pc : u.pc = e.base + BitVec.ofNat 64 2004)
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r b stp)))
    (hsw : stp.writes = []) (hbc : writes m a = true → b ≤ stp.next) (nlt : stp.next < 2 ^ 64)
    (sclt : scope m a < 2 ^ 32) (hpe : pos m a ≤ stp.pos) (hfit : stp.pos + scope m a ≤ endAddr m a)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 stp.next)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos)
    (cur : CurAt m a u { stp with pos := stp.pos + scope m a }) : Done e m a stB := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have hwr := blSt_writes m a r b stp hsw
  have mPR : (r, partRefBytes (stp.next - b) (scope m a)) ∈ (blSt m a r b stp).writes := by
    rw [hwr]; simp
  have mD : (stp.next, bytesAt m stp.pos (scope m a)) ∈ (blSt m a r b stp).writes := by
    rw [hwr]; simp
  have rPR := store_region he hst mPR
    (fun h => absurd h (by rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size]; decide))
  have rD := store_region he hst mD (fun _ => by omega)
  rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at rPR
  rw [Ssz.Layout.bytesAt_size] at rD
  have nxt : stp.next + roundUp8 (scope m a) < 2 ^ 64 := (walk_ok_facts he hst).1
  -- 2004: WRITE_PARTREF
  obtain ⟨u1, evs1, core1, hl1, pc1, rg1, pb1, po1⟩ := partref_dec he A partRef2004 (by decide) (by decide) core pc
    x22 x23 x26 x25 hbc nlt (by omega) rPR
  -- 2024: COPY_IN
  obtain ⟨u2, evs2, core2, hl2, pc2, cop2, oth2, rg2⟩ := copy_dec he A copyIn2024 (by decide) (by decide) core1 pc1
    (by rw [rg1 _ (by decide)]; exact x11) (by rw [rg1 _ (by decide)]; exact x26)
    (by rw [rg1 _ (by decide)]; exact x25) hpe hfit rD
  -- 2064 .. 2076: next + round8 scope
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret e) core2.ctx pc2 (by decide) i2064 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := ret e) c3 r3.pc (by decide) i2068 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_andi (ret := ret e) c4 r4.pc (by decide) i2072 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i2076 (by decide) (by decide)
  have k2 : ∀ j, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a1 a2 a3 a4 => by rw [rg2 j a1 a2 a3 a4, rg1 j a3]
  have v4 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (scope m a + 7) := by
    rw [r4.val, r3.val, k2 _ (by decide) (by decide) (by decide) (by decide), x25]
    rw [show ((7#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 7 by decide, ofNat_add]
  have v5 : (u5.readReg64 (.gpr 10#5)).toNat = roundUp8 (scope m a) := by
    rw [r5.val, v4, toNat_m8 _ (by omega)]; rfl
  have v6 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stp.next + roundUp8 (scope m a)) := by
    rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      k2 _ (by decide) (by decide) (by decide) (by decide), x26]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, v5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nlt]
  have m6 : u6.mem = u2.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem]
  have x21 : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide)]
    exact core2.x21
  have core6 := core2.ext (s3.trans (s4.trans (s5.trans s6))) c6
    ((good_pev1 A 2064).append ((good_pev1 A 2068).append ((good_pev1 A 2072).append (good_pev1 A 2076))))
    (fun j hj => by
      rw [r6.other _ (by rcases hj with rfl | rfl | rfl <;> decide), r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide),
        r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide), r3.other _ (by rcases hj with rfl | rfl | rfl <;> decide)])
    (fun p _ => by rw [m6])
  -- 2080: cursor.next
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := step_str (ret := ret e) c6 r6.pc (by decide) i2080
    (by rw [x21]; exact cur_wr8 he A c6 8 (by omega)) (by rw [x21]; exact cur_ws he 8 (by omega))
  rw [x21, v6, m6] at m7
  rw [x21] at s7
  have core7 := core6.ext s7 c7 (good_cur he A (c := 8) (by omega) 2080 true) (fun j _ => g7 j)
    (fun p hp => by rw [m7, m6.symm]; exact read8_write64_out _ _ _ _ (cur_fr he A 8 (by omega) p hp))
  -- 2084: b 288
  obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret e) (d := 3344) c7 pc7 (by decide) i2084 (by decide)
  have core8 := core7.ext s8 c8 (good_pev1 A 2084) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
  have m8 : u8.mem = u2.mem.write64 (BitVec.ofNat 64 a.cursor + 8#64)
      (BitVec.ofNat 64 (stp.next + roundUp8 (scope m a))) := by rw [j8.mem, m7]
  -- bytes of the value region keep their values through 2080
  have keepV : writes m a = true → ∀ q, valueRegion m a q → u8.mem.read8 q = u2.mem.read8 q := by
    intro hw q hq
    rw [m8]; exact read8_write64_out _ _ _ _ (vr_not_cur he A hw hq 8 (by omega))
  -- the cursor
  have curb : ∀ i, i < 8 → u2.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    have hcq : Ssz.Layout.Within a.cursor 16 (Ssz.Layout.addr (a.cursor + i)) := by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [oth2, po1]
    · intro hw j hj h
      have := (vr_facts he A hw ((rPR hw).2 j hj)).2.2.2.2.1
      rw [← h] at this; exact this hcq
    · intro hw j hj h
      have := (vr_facts he A hw ((rD hw).2 j hj)).2.2.2.2.1
      rw [← h] at this; exact this hcq
  have cur' : CurAt m a u8 (blSt m a r b stp) := by
    refine ⟨?_, ?_, ?_⟩
    · refine Eq.trans ?_ cur.pos
      apply Ssz.ARM64.Contract.u64At_congr
      intro i hi
      rw [m8, read8_write64_out _ _ _ _ (by unfold Within Ssz.Layout.addr; bv_omega)]
      exact curb i hi
    · show u64At (fun p => u8.mem.read8 p) (a.cursor + 8) = stp.next + roundUp8 (scope m a)
      rw [u64At_read64 _ u8.mem (fun _ => rfl), ← ofNat_add, m8, read64_write64_same, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt nxt]
    · intro hw
      rw [hwr]
      apply holds_snoc
      · intro j hj
        rw [Ssz.Layout.bytesAt_size] at hj
        rw [Ssz.Proofs.Reference.DecodeStores.bytesAt_get! _ _ _ hj]
        unfold Ssz.Layout.byteAt
        have hv := (rD hw).2 j hj
        show (⟨u8.mem.read8 (BitVec.ofNat 64 (stp.next + j))⟩ : UInt8) = ⟨m (BitVec.ofNat 64 (stp.pos + j))⟩
        rw [keepV hw _ hv, cop2 hw j hj]
      · intro q y hq hn
        simp only [List.nil_append, lastStore] at hq
        split at hq
        · rename_i hin
          simp only [Option.some.injEq] at hq
          subst hq
          rw [Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at hin
          obtain ⟨hq1, hq2⟩ := hin
          obtain ⟨hf16, hvr⟩ := rPR hw
          have hv := hvr (q - r) (by omega)
          rw [show r + (q - r) = q by omega] at hv
          unfold Ssz.Layout.byteAt
          show (⟨u8.mem.read8 (BitVec.ofNat 64 q)⟩ : UInt8) = _
          rw [keepV hw _ hv, oth2]
          · have := pb1 hw (q - r) (by omega)
            rw [show r + (q - r) = q by omega] at this
            exact this
          · intro _ j hj h
            rw [Ssz.Layout.bytesAt_size] at hn
            have hjf := (rD hw).1
            have := ofNat_inj (by omega) (by omega) h
            exact hn ⟨by omega, by omega⟩
        · exact absurd hq (by simp)
  refine j288 u8 _ _ core8 ?_ j8.pc hst cur'
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end

end Ssz.ARM64.ssz_decode_value
