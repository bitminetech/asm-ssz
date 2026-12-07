import SszProofs.ARM64.ssz_decode_value.PathJ6
import SszProofs.ARM64.ssz_decode_value.KeepBitFin

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt bytesAt roundUp8 ctxWrite)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem bits_mid_keeping (he : entry m a) (A : Adm e m a) (j288 : J288K stB e m a) (hB : 2 ^ 70 ≤ stB m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} {d data : Nat}
    (core : Core e m a u evs) (hl : evs.length ≤ 2 ^ 60) (pc : u.pc = e.base + BitVec.ofNat 64 5968)
    (hsw : stp.writes = []) (hd : d < 8) (hdata : data ≤ 2 ^ 56) (hdd : d ≠ 0 → data = scope m a)
    (h0 : scope m a ≠ 0)
    (hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bitSt m a r b stp d data)))
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next)
    (hcw : u64At (fun p => u.mem.read8 p) a.cursor = stp.pos + scope m a)
    (hhold : writes m a = true → HoldsStores (fun p => u.mem.read8 p)
      ([] ++ [partRefWrite r stp.next b (d + 8 * (scope m a - 1))] ++ [(stp.next, bytesAt m stp.pos data)]))
    (hcop : writes m a = true → ∀ j, j < data →
      u.mem.read8 (BitVec.ofNat 64 (stp.next + j)) = m (BitVec.ofNat 64 (stp.pos + j)))
    (before : KeepsUnstored m a u
      ((({ stp with pos := stp.pos + scope m a }).store (partRefWrite r stp.next b (d + 8 * (scope m a - 1)))).store
        (stp.next, bytesAt m stp.pos data))) :
    DoneKeeping e m a stB := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have nxt : (bitSt m a r b stp d data).next < 2 ^ 64 := (walk_ok_facts he hst).1
  have hnext := bitSt_next m a r b stp d data
  have hnr : stp.next + roundUp8 data < 2 ^ 64 := by rw [← hnext]; exact nxt
  have hr8 : data ≤ roundUp8 data := by unfold roundUp8; omega
  have hnd : stp.next + data < 2 ^ 64 := by omega
  have hl' : evs.length + 40 + 9 ≤ stB m a := by omega
  by_cases hd0 : d = 0
  · -- no clear
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 6004) core.ctx pc (by decide) i5968 (by decide)
      (by rw [x24, hd0])
    have core1 := core.ext s1 c1 (good_pev1 A 5968) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    refine bits_fin_keeping he A j288 core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j1.pc hst (data := data) (c := stp.next) (by rw [j1.regs]; exact x27) (by rw [j1.regs]; exact x28)
      hnext hdata (by rw [j1.mem, bitSt_pos]; exact hcw)
      (fun hw => by
        rw [j1.mem, bitSt_writes m a r b stp d data hsw, if_pos hd0, List.append_nil]; exact hhold hw) ?_
    apply (before.mem_eq j1.mem).stores_eq
    simp only [bitSt, if_pos hd0]
  · have hds : data = scope m a := hdd hd0
    have hd1 : 1 ≤ data := by omega
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i5968
      (by rw [x24]; exact (toNat_ne0 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).mpr hd0)
    have core1 := core.ext s1 c1 (good_pev1 A 5968) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    -- 5972: ctx.write
    obtain ⟨rX, vX, _⟩ := ctxw he A c1
    obtain ⟨hx, hX⟩ := ctx_rdv he
    obtain ⟨u2, s2, c2, r2⟩ := step_ldr (ret := ret e) c1 j1.pc (by decide) i5972 (by decide) (by decide)
      (by rw [core1.x19]; exact rX)
    rw [core1.x19] at s2
    have v16 : u2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r2.val, core1.x19, vX]
    have g2 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base 5972 (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
      have := good_rd A hx hX 5972; rw [← ofNat_add] at this; exact this
    have core2 := core1.ext s2 c2 g2
      (fun j hj => r2.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
    have k2 : ∀ j, j ≠ 16#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [r2.other _ hj, j1.regs]
    by_cases hw : writes m a = true
    · -- 5976: write mode, 5980 .. 6000: the clear
      obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) c2 r2.pc (by decide) i5976
        (by rw [v16]; exact (wv_ne_iff he).mpr hw)
      have core3 := core2.ext s3 c3 (good_pev1 A 5976) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
      have mD : (stp.next, bytesAt m stp.pos data) ∈ (bitSt m a r b stp d data).writes := by
        rw [bitSt_writes m a r b stp d data hsw]; simp
      have rD := store_region he hst mD (fun _ => by omega) hw
      rw [Ssz.Layout.bytesAt_size] at rD
      have hv := rD.2 (data - 1) (by omega)
      rw [show stp.next + (data - 1) = stp.next + data - 1 by omega] at hv
      have x24' : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d := by
        rw [j3.regs, k2 _ (by decide)]; exact x24
      have x27' : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
        rw [j3.regs, k2 _ (by decide)]; exact x27
      have x28' : u3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next := by
        rw [j3.regs, k2 _ (by decide)]; exact x28
      obtain ⟨u4, evs4, core4, hl4, pc4, rg4, mem4⟩ := clr_run he A hw core3 j3.pc (x := stp.next + data - 1)
        (c := stp.next) (data := data) (d := d) hd (by omega) hnd hv x24' x27' x28'
      have m3 : u3.mem = u.mem := by rw [j3.mem, r2.mem, j1.mem]
      rw [m3] at mem4
      have x27'' : u4.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data := by
        rw [rg4 _ (by decide) (by decide) (by decide)]; exact x27'
      have x28'' : u4.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stp.next := by
        rw [rg4 _ (by decide) (by decide) (by decide)]; exact x28'
      have hwf := (walk_ok_facts he hst).2 hw
      have hwr := bitSt_writes m a r b stp d data hsw
      have hxv : valueRegion m a (BitVec.ofNat 64 (stp.next + data - 1)) := hv
      obtain ⟨_, _, _, _, vc, _⟩ := vr_facts he A hw hxv
      let stored := ((({ stp with pos := stp.pos + scope m a }).store
          (partRefWrite r stp.next b (d + 8 * (scope m a - 1)))).store (stp.next, bytesAt m stp.pos data))
      have cleared : KeepsUnstored m a u4 (stored.store (clrW m stp d data)) := by
        apply KeepsUnstored.snoc before
        · intro _
          change stp.next + data - 1 + 1 ≤ 2 ^ 64
          omega
        · intro p exclude
          rw [mem4, read8_write8, if_neg]
          intro address
          have hit : p = BitVec.ofNat 64 (stp.next + data - 1) := address
          exact exclude hw 0 (show 0 < 1 by decide) (by simpa only [Nat.add_zero] using hit)
      have keep : KeepsUnstored m a u4 (bitSt m a r b stp d data) := by
        apply cleared.stores_eq
        unfold bitSt
        simp only [if_neg hd0]
        rfl
      refine bits_fin_keeping he A j288 (by simpa only [List.append_assoc] using core4) ?_
        pc4 hst (data := data) (c := stp.next) x27'' x28'' hnext hdata ?_ ?_ keep
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [bitSt_pos, ← hcw]
        apply Ssz.ARM64.Contract.u64At_congr
        intro i hi
        rw [mem4, read8_write8, if_neg]
        intro h
        have := ofNat_inj (by omega) (by omega) h
        apply vc
        unfold Ssz.Layout.Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro hw'
        rw [hwr, if_neg hd0]
        have h2 : (clrW m stp d data) = (stp.next + data - 1, ⟨#[byteAt m (stp.pos + data - 1) &&&
            ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩) := rfl
        rw [h2]
        refine hold_clr (M := fun p => u.mem.read8 p) (x := stp.next + data - 1) (by omega) ?_ ?_ ?_ (hhold hw')
        · show u4.mem.read8 (BitVec.ofNat 64 (stp.next + data - 1)) = _
          rw [mem4, read8_write8, if_pos rfl]
          have hb := hcop hw (data - 1) (by omega)
          rw [show stp.next + (data - 1) = stp.next + data - 1 by omega,
            show stp.pos + (data - 1) = stp.pos + data - 1 by omega] at hb
          rw [hb, clr_eq _ hd]
          rfl
        · intro p hp
          show u4.mem.read8 p = u.mem.read8 p
          rw [mem4, read8_write8, if_neg hp]
        · intro q z hq
          obtain ⟨w, hwm, h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem _ q z hq
          have hwm' : w ∈ (bitSt m a r b stp d data).writes := by
            rw [hwr, if_neg hd0]; exact List.mem_append_left _ hwm
          obtain ⟨hf, _⟩ := hwf w hwm'
          have := hf (show 0 < w.2.size by omega)
          omega
    · -- read mode: nothing to clear
      have hz : BitVec.ofNat 64 (ctxWrite m a.ctx) = 0#64 := by
        by_contra hne; exact hw ((wv_ne_iff he).mp hne)
      obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (ret := ret e) (d := 6004) c2 r2.pc (by decide) i5976 (by decide)
        (by rw [v16, hz])
      have core3 := core2.ext s3 c3 (good_pev1 A 5976) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
      exact bits_fin_keeping he A j288 core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        j3.pc hst (data := data) (c := stp.next) (by rw [j3.regs, k2 _ (by decide)]; exact x27)
        (by rw [j3.regs, k2 _ (by decide)]; exact x28) hnext hdata
        (by rw [j3.mem, r2.mem, j1.mem, bitSt_pos]; exact hcw) (fun hw' => absurd hw' hw) (fun hw' => absurd hw' hw)

end
end Ssz.ARM64.ssz_decode_value
