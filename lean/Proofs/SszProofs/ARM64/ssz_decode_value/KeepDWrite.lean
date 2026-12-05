import SszProofs.ARM64.ssz_decode_value.PathD2
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem d_write_keeping (bl : BaseLe) (he : entry m a) (A : Adm e m a) (hw : writes m a = true)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (j288 : J288K stB e m a) {g : State} {evs : List Event} {st1 : DState} (core : Core e m a g evs)
    (hl : evs.length + 40 ≤ stB m a) (pc : g.pc = e.base + BitVec.ofNat 64 5640)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (x27 : g.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1))))
    (cur : CurAt m a g st1) (si : StoresIn m a st1) (before : KeepsUnstored m a g st1) : DoneKeeping e m a stB := by
  have hbn := bl m a he hw hpl hs0
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  obtain ⟨hr16, vr⟩ := pr_region he hw hpl hs0
  generalize hP : (slotRef m a).p = r at hr16 vr x22 hstep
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
  have kept : KeepsUnstored m a u4 (st1.store (partRefWrite r (next m a) (slotRef m a).b 1)) := by
    apply before.snoc
    · intro _
      change r + (u64Bytes (next m a - (slotRef m a).b) ++ u64Bytes 1).size ≤ 2 ^ 64
      rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
        Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
      exact hr16
    · intro p outside
      have miss (c : Nat) (hc : c + 8 ≤ 16) : ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8 p := by
        intro hit
        obtain ⟨k, hk, eq⟩ := inW c hc p hit
        apply outside hw k ?_ eq
        rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
          Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
        exact hk
      rw [mem4, read8_write64_out _ _ _ _ (miss 8 (by decide)),
        read8_write64_out _ _ _ _ (miss 0 (by decide))]
  refine j288 u4 _ _ core4 ?_ j4.pc hstep ⟨?_, ?_, fun _ => ?_⟩ kept
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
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

end
end Ssz.ARM64.ssz_decode_value
