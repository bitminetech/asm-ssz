import SszProofs.ARM64.ssz_decode_value.PathB3
import SszProofs.ARM64.ssz_decode_value.PathE11
import SszProofs.ARM64.ssz_decode_value.KeepEDefs
import SszProofs.ARM64.ssz_decode_value.KeepELoopE

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem pe6568_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keeps : KeepIH m a)
    (j288 : J288K stB e m a) : PE6568K stB e m a := by
  intro u evs r b stp core hl pc pe hes h0 hdiv hlen x27
  have hlen' : cnt m a ≤ (nd m a).length := hlen
  have hs := pe.seq
  have hel := pe_elem he hs
  have scl := pe_scope_lt he pe.part
  have mw2 := pe_start_lt he hs hes
  have F : EF m a r b stp := ⟨pe.part, pe.walk, hs, hes, h0, hdiv, hlen', hel, scl, pe_ess_lt he hs⟩
  have cl := e_cnt_lt F
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  have hst := stB_big m a
  have hpw : (partRefWrite r stp.next b (cnt m a)).2.size = 16 := pe_pr_size _ _
  have hes1 : (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp).writes =
      [partRefWrite r stp.next b (cnt m a)] := by
    show stp.writes ++ [partRefWrite r stp.next b (cnt m a)] = _
    rw [pe_nil pe.part]; rfl
  have hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
    intro hw
    have hstep : wv m a = decFinish (slotRef m a) (decFixedEntries (kid m a) (nd m a).element (cnt m a) stp.next
        (en m a).memSize b (en m a).sszSize (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp)) := by
      rw [wv_eq, pe.walk, pe_elems_fixed hes h0 hdiv hlen']
    obtain ⟨h1, h2⟩ := pe_final_mem he hw hstep
      (fun s h => by unfold decFixedEntries at h; exact fold_prefix _ (fun _ _ _ h' => kid_prefix h') _ _ _ h)
      (w := partRefWrite r stp.next b (cnt m a)) (by rw [hes1]; exact List.mem_singleton_self _)
    rw [hpw] at h1 h2
    exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
      fun j hj => h2 j hj⟩
  -- 6568: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A core pe.cur pc (by decide) i6568 rfl (by decide)
  have core1 := core.reg s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 6572 to 6588: the `PartRef`
  obtain ⟨v, evs', core', hl', pcv, regs, bytes, keep⟩ := pe_partref he A peCode6572 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (cnt := cnt m a)
    (fun t ht => by rw [ht _ (by decide), r1.other _ (by decide), x27])
    (fun hw => pe_base partBase he hw pe.part) nlt (by omega) hr
  have keepPart : KeepsUnstored m a v (stp.store (partRefWrite r stp.next b (cnt m a))) :=
    pe1.kept.snoc (fun hw => by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact (hr hw).1)
      (fun p outside => keep p (fun hw j hj => outside hw j (by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact hj)))
  have cur2 : CurAt m a v (stp.store (partRefWrite r stp.next b (cnt m a))) :=
    pe_cur_store he A hpw pe1.cur hr (fun _ q y hl => by rw [pe_nil pe.part] at hl; simp [lastStore] at hl)
      bytes keep
  have kv : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 28#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 => by
    rw [regs j h1, r1.other _ h2]
  -- 6592: X11 = the element's mem_size
  obtain ⟨nf3, nr3⟩ := node_bytes he _ hel 32 (by omega)
  have ok3 := rdok he A nf3 nr3
  have v3 := rd_val0 A nf3 nr3
  have g3 := good_rd A nf3 nr3 6592
  rw [← ofNat_add] at ok3 v3 g3
  obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) core'.ctx pcv (by decide) i6592 (by decide) (by decide)
    (by rw [kv _ (by decide) (by decide)]; exact pe.x26) ok3
  have core3 := core'.reg q3 c3 g3 r3
  have x11a : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r3.val, v3]; rfl
  -- 6596: X11 = mem_size × count
  obtain ⟨u4, q4, c4, r4⟩ := step_madd (ret := ret e) c3 r3.pc (by decide) i6596 (by decide) (by decide)
  have core4 := core3.reg q4 c4 (good_pev1 A 6596) r4
  have x11b : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a) := by
    rw [r4.val, pe_hz, BitVec.zero_add, x11a, r3.other _ (by decide), regs _ (by decide), r1.other _ (by decide), x27,
      ← BitVec.ofNat_mul]
  -- 6600, 6604: ROUND8
  obtain ⟨u5, q5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i6600 (by decide) (by decide)
  have core5 := core4.reg q5 c5 (good_pev1 A 6600) r5
  have x11c : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a + 7) := by
    rw [r5.val, x11b, show ((7#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ofNat_add]
  obtain ⟨u6, q6, c6, r6⟩ := step_andi (ret := ret e) c5 r5.pc (by decide) i6604 (by decide) (by decide)
  have core6 := core5.reg q6 c6 (good_pev1 A 6604) r6
  have x11d : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (((en m a).memSize * cnt m a + 7) % 2 ^ 64 / 8 * 8) := by
    rw [r6.val, x11c]; exact pe_round8w _ _ (by decide)
  -- 6608: X11 = next + ROUND8
  obtain ⟨u7, q7, c7, r7⟩ := step_addr (ret := ret e) c6 r6.pc (by decide) i6608 (by decide) (by decide)
  have core7 := core6.reg q7 c7 (good_pev1 A 6608) r7
  have k7 : ∀ j : BitVec 5, j ≠ 11#5 → u7.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j hj => by
    rw [r7.other _ hj, r6.other _ hj, r5.other _ hj, r4.other _ hj, r3.other _ hj]
  have x11e : u7.readReg64 (.gpr 11#5) =
      BitVec.ofNat 64 (stp.next + roundUp8 ((en m a).memSize * cnt m a)) := by
    rw [r7.val, x11d, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), regs _ (by decide), r1.val, ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    unfold roundUp8
    omega
  -- 6612: cursor.next := X11
  have x21 : u7.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core7.x21
  obtain ⟨u8, s8, c8, pc8, m8, rg8, _⟩ := step_str (ret := ret e) core7.ctx r7.pc (by decide) i6612
    (by rw [x21]; exact cur_wr8E he A core7.ctx) (by rw [x21]; exact cur_ws8 he)
  rw [x21] at s8 m8
  have hc16 : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have core8 := core7.ext s8 c8 (good_cur he A (c := 8) (by omega) 6612 true) (fun j _ => rg8 j) (fun p hp => by
    rw [m8, read8_write64_out]
    intro hw
    have hs1 : Contract.stack e p := in_frame A (by unfold Within at hp; unfold S0 at hp ⊢; bv_omega)
    exact cur_not_stack A (by unfold Ssz.Layout.Within; unfold Within at hw; bv_omega) hs1)
  have m7 : u7.mem = v.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem]
  have si2 : StoresIn m a (stp.store (partRefWrite r stp.next b (cnt m a))) :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have cur8 : CurAt m a u8 (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) :=
    pe_next_store he A (g_cur cur2 m7) si2 (by rw [m8, x11e])
  have k8 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 16#5 → j ≠ 28#5 → u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [rg8, k7 _ h1, kv _ h2 h3]
  have keep8' : KeepsUnstored m a u8 (stp.store (partRefWrite r stp.next b (cnt m a))) := by
    intro hw p hp absent
    rw [m8, m7, read8_write64_out _ _ _ _ (vr_not_cur he A hw hp 8 (by omega))]
    exact keepPart hw p hp absent
  have keep8 : KeepsUnstored m a u8 (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) := by
    apply keep8'.stores_eq
    rfl
  refine e_loop_keeping en' cs he A ih keeps j288 F _ 0 u8 _ _ rfl ⟨core8, ?_, by rw [pc8], Nat.zero_le _, ?_, ?_, ?_, ?_, cur8,
    pe_storesIn_one hpw hes1 hr, rfl⟩ keep8
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [k8 _ (by decide) (by decide) (by decide), x27, Nat.sub_zero]
  · rw [rg8, k7 _ (by decide), regs _ (by decide), r1.val, Nat.zero_mul, Nat.add_zero]
  · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.x26
  · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.regs.x23

end
end Ssz.ARM64.ssz_decode_value
