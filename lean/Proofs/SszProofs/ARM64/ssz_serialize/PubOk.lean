import SszProofs.ARM64.ssz_serialize.Ok
import SszProofs.ARM64.ssz_serialize_size.PubMain

/-!
`ssz_serialize` with its events exposed after the scratch check passed (`ok_x`): SETUP_CTX,
the measuring call, the CBNZ on its status, and then the refusal path, the BUFFER_TOO_SMALL
path or the header stores and the writing call. A copy of `ok_path` that keeps the events and
the facts the two-run proof needs (the call memories' facts, the callees' walks) instead of
the guarantees.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.constructorNameAsVariable false

section
variable {e : Env} {m : Bytes} {a : Args}

theorem ok_x (hEnc : EncEqual) (he : entry m a) (A : SAdm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut 6128 e.base e.state u) :
    ∃ (ok : Bool) (bytes : ByteArray) (u2 f : State) (evs : List Event),
      SetOut 6128 e.base e.state u2 ∧
      Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes ∧
      Ssz.Reference.encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes ∧
      COut e (readable m a) (writable m a) (6128 + 200) (blO 6128) (mB e) (encA m a.type a.scratch e) u2 f evs ∧
      (∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
        f.mem.read8 p = (memF e.base e.state).read8 p) ∧
      (ok = false → ∃ fn, Walk e.base e.sha (ret e) u fn
        ((pev e.base (6128 + 72) (S0 e.state) :: setTr 6128 e.base e.state) ++
          ((mkEvent e.sha (.bl (blO 6128)) u2 :: evs) ++
            (pev e.base 6332 (S0 e.state) :: leaveTrace e.base (6128 + lvO 6128) (S0 e.state) 144)))) ∧
      (ok = true → (outSize m a < 24 + bytes.size → ∃ fn, Walk e.base e.sha (ret e) u fn
        ((pev e.base (6128 + 72) (S0 e.state) :: setTr 6128 e.base e.state) ++
          ((mkEvent e.sha (.bl (blO 6128)) u2 :: evs) ++
            (pev e.base 6332 (S0 e.state) :: (cmpTr e.base e.state ++
              (pev e.base 6352 (S0 e.state) :: pev e.base (6128 + smO 6128) (S0 e.state) ::
                leaveTrace e.base (6128 + lvO 6128) (S0 e.state) 144)))))) ∧
        (¬outSize m a < 24 + bytes.size → ∃ (t f2 : State) (evs2 : List Event),
          SetOut2 e.base e.state t f.mem bytes.size ∧
          COut e (readable m a) (writable m a) 6400 0xfffffffffffffa10#64 (mW2 e f.mem bytes.size)
            (encA m a.type a.scratch e) t f2 evs2 ∧
          ∃ fn, Walk e.base e.sha (ret e) u fn
            ((pev e.base (6128 + 72) (S0 e.state) :: setTr 6128 e.base e.state) ++
              ((mkEvent e.sha (.bl (blO 6128)) u2 :: evs) ++
                (pev e.base 6332 (S0 e.state) :: (cmpTr e.base e.state ++
                  (pev e.base 6352 (S0 e.state) :: (setTr2 e.base e.state ++
                    ((mkEvent e.sha (.bl 0xfffffffffffffa10#64) t :: evs2) ++
                      (pev e.base 6404 (S0 e.state) :: pev e.base 6408 (S0 e.state) ::
                        leaveTrace e.base (6128 + lvO 6128) (S0 e.state) 144)))))))))) := by
  have h : Off 6128 := Or.inr rfl
  have L := sIn he
  have ho64 := out_fit he
  have hge := out_ge he
  have r := room A
  have al := al0 A
  have hsp := e.state.sp.isLt
  have S0N := S0_toNat r.1
  have hf := (scr_fit L).1
  have b := big_size L big
  obtain ⟨u2, s2, c2, so⟩ := to_call h L A big c0 ho
  obtain ⟨bytes, ok, f, evs, hb0, hwalk, hwc0, hlt, sg, co, steps, hok, hbad, kept⟩ :=
    call1 hEnc h L A big c2 so (out := a.serialized) (outN := outSize m a) (by omega) (by omega) (fun p hp => Or.inl hp)
  have pcf : f.pc = e.base + BitVec.ofNat 64 6332 := co.pc
  have fo : ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬Wall e (writable m a) p :=
    frame_out A (fun p hp => notStack A (Or.inr hp))
  refine ⟨ok, bytes, u2, f, evs, so, hwc0, hwalk, co, kept, ?_, ?_⟩
  · intro hok'
    subst hok'
    have x0 := hbad rfl
    have nz : f.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro h0; rw [h0] at x0; revert x0; decide
    obtain ⟨u3, s3, c3, j3⟩ := zstep_cbnz_taken (ret := ret e) (d := 6416) co.ctx pcf (by decide) i6332 (by decide) nz
    obtain ⟨fn, w, out⟩ := tail_end h c3 (by rw [j3.pc]; rfl) al fo (frame_perm A)
    exact ⟨fn, by
      simpa only [List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
        using s2.walk (sg.walk (s3.walk w))⟩
  · intro hok'
    subst hok'
    have hb : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes := hb0
    obtain ⟨x0, hcur⟩ := hok rfl
    have z : f.readReg64 (.gpr 0#5) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [x0]; rfl
    obtain ⟨ua, sa, ca, ja⟩ := zstep_cbnz_next (ret := ret e) co.ctx pcf (by decide) i6332 z
    have k2 : Keep2 e.state ua :=
      ⟨by rw [ja.regs, co.regs _ (Or.inr ⟨by decide, by decide⟩), so.x19],
        by rw [ja.regs, co.regs _ (Or.inr ⟨by decide, by decide⟩), so.x20],
        by rw [ja.regs, co.regs _ (Or.inr ⟨by decide, by decide⟩), so.x22], ca.sp⟩
    have r2 : ua.mem.canRead (rX e.state + 0#64) 8 = true := by
      rw [ja.mem, reg3 A]
      exact cr_in A co.ctx (N := a.serialized) (n := 8) (j := 0) (by omega) (by omega)
        (fun p hp => Or.inr (Or.inr (Or.inr hp)))
    obtain ⟨u4, s4, c4, pc4, mem4, k4, x24, ps4⟩ := mid_cmp (ret := ret e) ca ja.pc k2 al
      (by rw [ja.mem]; exact cr_frame A co.ctx (j := 128) (by omega)) r2
    rw [ja.mem] at mem4 x24 ps4
    have hn : f.mem.read64 (S0 e.state + 0x80#64) = BitVec.ofNat 64 bytes.size := cur_read hcur
    have hsz : f.mem.read64 (rX e.state + 0#64) = BitVec.ofNat 64 (outSize m a) := by
      rw [reg3 A, BitVec.add_zero]
      exact word_m (by omega) (fun p hp => by
        obtain ⟨n1, n2⟩ := ser_ns he A (p := p) (by unfold Ssz.Layout.Within at hp ⊢; omega)
        exact f_m he A big kept n1 n2)
    have cc : ConditionHolds .CC u4.pstate = decide (outSize m a < bytes.size + 24) := by
      rw [ps4, hsz, hn, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64]
      exact Ssz.ARM64.ssz_subtree_root.cc_ofNat (by omega) (by omega)
    refine ⟨fun sm2 => ?_, fun sm2 => ?_⟩
    · obtain ⟨u5, s5, c5, j5⟩ := zstep_bcond_taken (ret := ret e) (d := 6412) c4 pc4 (by decide) i6352 rfl
        (by rw [cc]; exact decide_eq_true (by omega))
      obtain ⟨fn, w, out⟩ := tail_small h c5 (by rw [j5.pc]; rfl) al fo (frame_perm A)
      exact ⟨fn, by
        simpa only [List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
          using s2.walk (sg.walk (sa.walk (s4.walk (s5.walk w))))⟩
    · obtain ⟨u5, s5, c5, j5⟩ := zstep_bcond_next (ret := ret e) c4 pc4 (by decide) i6352
        (by rw [cc]; exact decide_eq_false (by omega))
      have k5 : Keep2 e.state u5 := ⟨by rw [j5.regs, k4.x19], by rw [j5.regs, k4.x20], by rw [j5.regs, k4.x22],
        by rw [c5.sp]⟩
      have x24_5 : u5.readReg64 (.gpr 24#5) = BitVec.ofNat 64 bytes.size := by rw [j5.regs, x24, hn]
      have hs24 : 24 ≤ outSize m a := by omega
      have serW : ∀ {k : Nat}, k + 8 ≤ 24 → ∀ p, Within (rX e.state + BitVec.ofNat 64 k) 8 p → Wall e (writable m a) p := by
        intro k hk p hp
        rw [rX8 A, within_nat_iff (by omega)] at hp
        exact Or.inl (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))
      obtain ⟨t, s6, c6, so2⟩ := mid_set (ret := ret e) (n := bytes.size) c5 j5.pc k5 x24_5 al
        (fun k hk => cw0 A (Or.inl (Or.inl (by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rX8 A, ofNat_add64]
          unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))))
        (fun k hk => cw0 A (Or.inl (Or.inl (by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rX8 A, ofNat_add64]
          unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))))
        (fun k hk => cw0 A (Or.inl (Or.inr (by
          rw [cA16 A, ofNat_add64]
          unfold scratchBytes Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))))
        (fun k hk => cw0 A (Or.inr (by
          rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.add_assoc, ofNat_add64]
          exact frame_k A (by omega))))
        (serW (k := 8) (by omega)) (serW (k := 16) (by omega))
        (fun p hp => by
          rw [cA16 A, within_nat_iff (by omega)] at hp
          exact Or.inl (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))
        (fun p hp => by
          rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl] at hp
          rw [within_S0 A (c := 128) (n := 8) (by omega)] at hp
          right; right
          rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, within_S0 A (c := 96) (n := 48) (by omega)]
          omega)
      have so2' : SetOut2 e.base e.state t f.mem bytes.size := by rw [j5.mem, mem4] at so2; exact so2
      obtain ⟨f2, evs2, sg2, co2, steps2, hby, kept2⟩ := call2 hEnc he A big hb hwalk hlt (by omega) kept c6 so2'
      obtain ⟨u7, s7, c7, r7⟩ := zstep_movz (ret := ret e) co2.ctx co2.pc (by decide) i6404 (by decide) (by decide)
      obtain ⟨u8, s8, c8, j8⟩ := zstep_b (ret := ret e) (d := 6416) c7 r7.pc (by decide) i6408 rfl
      obtain ⟨fn, w, out⟩ := tail_end h c8 (by rw [j8.pc]; rfl) al fo (frame_perm A)
      exact ⟨t, f2, evs2, so2', co2, fn, by
        simpa only [List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
          using s2.walk (sg.walk (sa.walk (s4.walk (s5.walk (s6.walk (sg2.walk (s7.walk (s8.walk w))))))))⟩

end

end Ssz.ARM64.ssz_serialize
