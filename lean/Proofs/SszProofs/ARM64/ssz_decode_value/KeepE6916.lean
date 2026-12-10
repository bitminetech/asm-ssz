import SszProofs.ARM64.ssz_decode_value.PathB3
import SszProofs.ARM64.ssz_decode_value.PathE14
import SszProofs.ARM64.ssz_decode_value.KeepEDefs
import SszProofs.ARM64.ssz_decode_value.KeepELoopN

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState u32At decStep decFinish DecChild nodeRec partRefWrite checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem pe6916_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keeps : KeepIH m a)
    (j288 : J288K stB e m a) : PE6916K stB e m a := by
  intro u evs r b stp count core hl pc pe hes hne htab hchk x27 x11
  have hs := pe.seq
  have scl := pe_scope_lt he pe.part
  obtain ⟨fit, fsc⟩ := pe_tab_fit htab
  have F : NF m a r b stp count := ⟨pe.part, pe.walk, hs, hes, hne, htab, hchk, scl, fit, fsc⟩
  have e63 := pe_e63 he
  have hpp : stp.pos = pos m a := pe_pos pe.part
  have hr := pe_nested_hr he pe.part pe.walk hes hne htab hchk
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  have hpw : (partRefWrite r stp.next b count).2.size = 16 := pe_pr_size _ _
  have hc16 : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  -- 8164: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A core pe.cur pc (by decide) i8164 rfl (by decide)
  have core1 := core.reg s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 8168 to 8184: the `PartRef`
  obtain ⟨v, evs', core', hl', pcv, regs, bytes, keep⟩ := pe_partref he A peCode6920 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (cnt := count)
    (fun t ht => by rw [ht _ (by decide), r1.other _ (by decide), x27])
    (fun hw => pe_base partBase he hw pe.part) nlt (by omega) hr
  have keepPart : KeepsUnstored m a v (stp.store (partRefWrite r stp.next b (count))) :=
    pe1.kept.snoc (fun hw => by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact (hr hw).1)
      (fun p outside => keep p (fun hw j hj => outside hw j (by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact hj)))
  have cur2 : CurAt m a v (stp.store (partRefWrite r stp.next b count)) :=
    pe_cur_store he A hpw pe1.cur hr (fun _ q y hl => by rw [pe_nil pe.part] at hl; simp [lastStore] at hl)
      bytes keep
  have si2 : StoresIn m a (stp.store (partRefWrite r stp.next b count)) :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have kv : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 28#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 => by
    rw [regs j h1, r1.other _ h2]
  -- 8188: X12 = t + 4 × count
  obtain ⟨u3, q3, c3, r3⟩ := step_addl (ret := ret e) core'.ctx pcv (by decide) i8188 (by decide) (by decide)
    (by decide)
  have core3 := core'.reg q3 c3 (good_pev1 A 8188) r3
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + 4 * count) := by
    rw [r3.val, kv _ (by decide) (by decide), kv _ (by decide) (by decide), x11, x27]
    exact pe_reg4 (by omega)
  -- 8192: cursor.pos := X12
  have x21 : u3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core3.x21
  obtain ⟨u4, s4, c4, pc4, m4, rg4, _⟩ := step_str (ret := ret e) core3.ctx r3.pc (by decide) i8192
    (by rw [x21]; exact cur_wr he A core3.ctx) (by rw [x21]; exact cur_wsF he)
  rw [x21] at s4 m4
  have core4 := core3.ext s4 c4 (good_cur he A (c := 0) (by omega) 8192 true) (fun j _ => rg4 j) (fun p hp => by
    rw [m4, read8_write64_out]
    intro hw
    have hs1 : Contract.stack e p := in_frame A (by unfold Within at hp; unfold S0 at hp ⊢; bv_omega)
    exact cur_not_stack A (by unfold Ssz.Layout.Within; unfold Within at hw; bv_omega) hs1)
  have cur4 : CurAt m a u4 { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } :=
    pe_pos_store he A (by omega) (g_cur cur2 r3.mem) si2 (by rw [m4, v12])
  -- 8196: str X11, [sp, #168]
  obtain ⟨u5, s5, c5, pc5, m5, rg5⟩ := st_loc A c4 pc4 (by decide) i8196 (k := 168) (by omega) (by omega)
  have core5 := core4.ext s5 c5 (fr_good A (c := 168) (by omega) 8196 true) (fun j _ => rg5 j) (fun p hp => by
    rw [m5, read8_write64_out]
    intro hw; unfold Within at hp hw; unfold S0 at hp hw; bv_omega)
  have si5 : StoresIn m a { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have cur5 := curAt_keep he A cur4 si5 (frame_out A (c := 168) (by omega) m5)
  have w168 : u5.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (pos m a) := by
    rw [m5, read64_write64_same, rg4, r3.other _ (by decide), kv _ (by decide) (by decide), x11]
  -- 8200: X24 = 0
  obtain ⟨u6, q6, c6, r6⟩ := step_movz (ret := ret e) c5 pc5 (by decide) i8200 (by decide) (by decide)
  have core6 := core5.reg q6 c6 (good_pev1 A 8200) r6
  have k6 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 16#5 → j ≠ 24#5 → j ≠ 28#5 →
      u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h12 h16 h24 h28 => by
    rw [r6.other _ h24, rg5, rg4, r3.other _ h12, kv _ h16 h28]
  have hns : nestedStart r b stp count =
      { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } := by
    unfold nestedStart; rw [← hpp]; rfl
  have keep4 : KeepsUnstored m a u4 (stp.store (partRefWrite r stp.next b count)) := by
    intro hw p hp absent
    rw [m4, r3.mem, read8_write64_out _ _ _ _ (vr_not_cur he A hw hp 0 (by omega))]
    exact keepPart hw p hp absent
  have keep5 : KeepsUnstored m a u5 (stp.store (partRefWrite r stp.next b count)) :=
    keep4.outside he A (fun p h _ => frame_out A (c := 168) (by omega) m5 p h)
  have keep6 : KeepsUnstored m a u6 (nestedStart r b stp count) := by
    rw [hns]
    exact (keep5.mem_eq r6.mem).stores_eq rfl
  refine n_loop_keeping en' cs he A ih keeps j288 F _ 0 u6 _ _ rfl ⟨core6, ?_, by rw [r6.pc], Nat.zero_le _, ?_, ?_, ?_, ?_, ?_,
    by rw [hns]; exact g_cur cur5 r6.mem, by rw [hns]; exact si5, rfl⟩ keep6
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [r6.val]; rfl
  · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact pe.regs.x25
  · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact pe.x26
  · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact x27
  · rw [r6.mem]; exact w168

end
end Ssz.ARM64.ssz_decode_value
