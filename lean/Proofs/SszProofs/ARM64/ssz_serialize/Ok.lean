import SszProofs.ARM64.ssz_serialize.Paths

/-!
`ssz_serialize` after the scratch check passed (`ok_path`), to the RET: the two paths of the
size check at 5104.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Writable after ENTER: a writable or stack byte. -/
theorem cw0 (A : SAdm e m a) {p : BitVec 64} (hp : writable m a p ∨ stack e p) :
    (s0 e.state).mem.canWrite p 1 = true := by
  rw [m0_eq, enter_canWrite]
  rcases hp with h | h
  · exact (A.writePerm _ h).2
  · exact (A.stackPerm _ h).2

theorem ofNat_within {x n k : Nat} (hx : x + n ≤ 2 ^ 64) (hk : k < n) :
    Ssz.Layout.Within x n (BitVec.ofNat 64 (x + k)) := by
  unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem good_cmp (he : entry m a) (A : SAdm e m a) :
    GoodH e (readable m a) (writable m a) (cmpTr e.base e.state) := by
  have ho := out_fit he
  have h8 := out_ge he
  apply good_of_own
  intro ev hev
  simp only [cmpTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl
  · exact ok_frame A (c := 128) (by omega)
  · rw [BitVec.add_zero, reg3 A]
    exact ok_rd A (by omega) (fun p hp => Or.inr (Or.inr (Or.inr hp)))
  · exact ok_pev A
  · exact ok_pev A

theorem good_set2 (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hs : 24 ≤ outSize m a) : GoodH e (readable m a) (writable m a) (setTr2 e.base e.state) := by
  have ho := out_fit he
  have L := sIn he
  apply good_of_own
  intro ev hev
  simp only [setTr2, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rX8 A]
    exact ok_wr A (by omega) (fun p hp => Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rX8 A]
    exact ok_wr A (by omega) (fun p hp => Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))
  · exact ok_pev A
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
    exact ok_cA L A big (k := 16) (by omega)
  · exact ok_pev A
  · exact ok_frame A (c := 128) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

theorem ok_path (hEnc : EncEqual) (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut 4880 e.base e.state u) :
    ∃ fn Lst, Fin e (readable m a) (writable m a) m (61 + 2 * encSteps (encLen m a.type a.value)) u fn Lst ∧
      result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p) := by
  have h : Off 4880 := Or.inr rfl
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
  have pcf : f.pc = e.base + BitVec.ofNat 64 5084 := co.pc
  have l1 : encLen m a.type a.value = bytes.size := encLen_eq hwalk
  have fo : ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬Wall e (writable m a) p :=
    frame_out A (fun p hp => notStack A (Or.inr hp))
  cases ok
  · -- the measure pass refused: CBNZ X0 taken to LEAVE, X0 is the status of the callee
    have x0 := hbad rfl
    have nz : f.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro h0; rw [h0] at x0; revert x0; decide
    obtain ⟨u3, s3, c3, j3⟩ := zstep_cbnz_taken (ret := ret e) (d := 5168) co.ctx pcf (by decide) i5084 (by decide) nz
    obtain ⟨fn, w, out⟩ := tail_end h c3 (by rw [j3.pc]; rfl) al fo (frame_perm A)
    refine ⟨fn, _, ⟨s2.walk (sg.walk (s3.walk w)), ?_, ?_,
      ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, ?_⟩
    · exact (good_pev1 A (4880 + 72)).append ((good_set L A big).append (co.good.append
        ((good_pev1 A 5084).append (good_leave A))))
    · simp only [List.length_append, List.length_cons, List.length_nil, setTr, leaveTrace]
      rw [l1]; omega
    · intro p hw hs
      rw [out.mem, j3.mem]
      exact f_m he A big kept hs (fun h' => hw (Or.inr h'))
    · have x0v : (fn.readReg64 (x 0)).toNat = Status.RANGE := by
        rw [out.x0]; show (u3.readReg64 (.gpr 0#5)).toNat = _; rw [j3.regs]; exact x0
      rw [x0v]
      apply (Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a he _ _).mpr
      rw [walk_refuse he big (hwc0.trans (Ssz.Proofs.Reference.EncodeComposes.verdict_false _))]
  · -- the measure pass accepted
    have hb : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes := hb0
    have hwc : Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes := hwc0
    obtain ⟨x0, hcur⟩ := hok rfl
    have z : f.readReg64 (.gpr 0#5) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [x0]; rfl
    obtain ⟨ua, sa, ca, ja⟩ := zstep_cbnz_next (ret := ret e) co.ctx pcf (by decide) i5084 z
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
    by_cases sm2 : outSize m a < 24 + bytes.size
    · obtain ⟨u5, s5, c5, j5⟩ := zstep_bcond_taken (ret := ret e) (d := 5164) c4 pc4 (by decide) i5104 rfl
        (by rw [cc]; exact decide_eq_true (by omega))
      obtain ⟨fn, w, out⟩ := tail_small h c5 (by rw [j5.pc]; rfl) al fo (frame_perm A)
      refine ⟨fn, _, ⟨s2.walk (sg.walk (sa.walk (s4.walk (s5.walk w)))), ?_, ?_,
        ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, ?_⟩
      · exact (good_pev1 A (4880 + 72)).append ((good_set L A big).append (co.good.append ((good_pev1 A 5084).append ((good_cmp he A).append
          ((good_pev1 A 5104).append ((good_pev1 A (4880 + smO 4880)).append (good_leave A)))))))
      · simp only [List.length_append, List.length_cons, List.length_nil, setTr, cmpTr, leaveTrace]
        rw [l1]; omega
      · intro p hw hs
        rw [out.mem, j5.mem, mem4]
        exact f_m he A big kept hs (fun h' => hw (Or.inr h'))
      · rw [out.x0]
        apply (Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a he _ _).mpr
        rw [walk_small he big hwc sm2]; rfl
    · obtain ⟨u5, s5, c5, j5⟩ := zstep_bcond_next (ret := ret e) c4 pc4 (by decide) i5104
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
      obtain ⟨u7, s7, c7, r7⟩ := zstep_movz (ret := ret e) co2.ctx co2.pc (by decide) i5156 (by decide) (by decide)
      obtain ⟨u8, s8, c8, j8⟩ := zstep_b (ret := ret e) (d := 5168) c7 r7.pc (by decide) i5160 rfl
      obtain ⟨fn, w, out⟩ := tail_end h c8 (by rw [j8.pc]; rfl) al fo (frame_perm A)
      have memfn : fn.mem = f2.mem := by rw [out.mem, j8.mem, r7.mem]
      -- bytes outside the encoding, the cursor and the stack are those of the second call memory
      have k2m : ∀ p, ¬Ssz.Layout.Within (a.serialized + 24) bytes.size p → ¬stack e p →
          fn.mem.read8 p = (memW e.state f.mem bytes.size).read8 p := by
        intro p h1 hs
        rw [memfn]
        exact kept2 p (fun h' => hs (by rw [stack_iff A]; rw [curN_eq A] at h'; unfold Ssz.Layout.Within at h'; omega))
          h1 (fun h' => hs h'.1)
      have serS : ∀ p, Ssz.Layout.Within a.serialized 24 p → ¬stack e p := fun p hp =>
        (ser_ns he A (by unfold Ssz.Layout.Within at hp ⊢; omega)).1
      refine ⟨fn, _, ⟨s2.walk (sg.walk (sa.walk (s4.walk (s5.walk (s6.walk (sg2.walk (s7.walk (s8.walk w)))))))), ?_, ?_,
        ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, ?_⟩
      · exact (good_pev1 A (4880 + 72)).append ((good_set L A big).append (co.good.append ((good_pev1 A 5084).append ((good_cmp he A).append
          ((good_pev1 A 5104).append ((good_set2 he A big hs24).append (co2.good.append ((good_pev1 A 5156).append
            ((good_pev1 A 5160).append (good_leave A))))))))))
      · simp only [List.length_append, List.length_cons, List.length_nil, setTr, cmpTr, setTr2, leaveTrace]
        rw [l1]; omega
      · intro p hw hs
        rw [k2m p (fun h' => hw (Or.inl (by unfold Ssz.Layout.Within at h' ⊢; omega))) hs]
        rw [mW_byte he A big (by omega) (fun h' => hw (Or.inl (by unfold Ssz.Layout.Within at h' ⊢; omega)))
          (fun h' => hw (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at h' ⊢; omega)))
          (fun h' => hs (by rw [stack_iff A]; rw [curN_eq A] at h'; unfold Ssz.Layout.Within at h'; omega))]
        exact f_m he A big kept hs (fun h' => hw (Or.inr h'))
      · have x0v : fn.readReg64 (x 0) = 0#64 := by
          rw [out.x0]; show u8.readReg64 (.gpr 0#5) = _; rw [j8.regs, r7.val]; rfl
        rw [x0v]
        apply (Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a he _ _).mpr
        rw [walk_ok he big hwc (by omega)]
        -- the three header words of `serialized`
        have hw : ∀ {k : Nat}, k + 8 ≤ 24 → u64At (fun p => fn.mem.read8 p) (a.serialized + k) =
            ((memW e.state f.mem bytes.size).read64 (BitVec.ofNat 64 (a.serialized + k))).toNat := by
          intro k hk
          rw [← u64At_read64 _ (memW e.state f.mem bytes.size) (fun _ => rfl)]
          exact same_word (by omega) (fun p hp => k2m p
            (fun h' => by unfold Ssz.Layout.Within at h' hp; omega)
            (serS p (by unfold Ssz.Layout.Within at hp ⊢; omega)))
        have sepS : ∀ k, k + 8 ≤ 24 → Sep8 (S0 e.state + 0x80#64) (BitVec.ofNat 64 (a.serialized + k)) := by
          intro k hk
          rw [cur80]
          have q := serS (BitVec.ofNat 64 (a.serialized + k)) (ofNat_within (by omega) (by omega))
          rw [stack_iff A, toNat_ofNat_lt (by omega)] at q
          have qc := curN_eq A
          apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;> (try rw [toNat_ofNat_lt (by omega)]) <;> omega
        have sepC : ∀ k, k + 8 ≤ 24 → Sep8 (cA e.state + 16#64) (BitVec.ofNat 64 (a.serialized + k)) := by
          intro k hk
          rw [cA16 A]
          have os := out_scr he
          unfold Ssz.Layout.Apart at os
          apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;> (try rw [toNat_ofNat_lt (by omega)]) <;> omega
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [show a.serialized = a.serialized + 0 from rfl, hw (k := 0) (by omega)]
          unfold memW
          rw [read64_write64_sep _ _ _ _ (sepS 0 (by omega)), read64_write64_sep _ _ _ _ (sepC 0 (by omega)),
            read64_write64_sep _ _ _ _ (by rw [rX8 A]; apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;>
              (try rw [toNat_ofNat_lt (by omega)]) <;> omega),
            read64_write64_sep _ _ _ _ (by rw [rX8 A]; apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;>
              (try rw [toNat_ofNat_lt (by omega)]) <;> omega)]
          rw [word_m (by omega) (fun p hp => by
            obtain ⟨n1, n2⟩ := ser_ns he A (p := p) (by unfold Ssz.Layout.Within at hp ⊢; omega)
            exact f_m he A big kept n1 n2), toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)]
          rfl
        · unfold HoldsU64; refine ⟨by omega, ?_⟩
          rw [hw (k := 8) (by omega)]
          unfold memW
          rw [read64_write64_sep _ _ _ _ (sepS 8 (by omega)), read64_write64_sep _ _ _ _ (sepC 8 (by omega)),
            read64_write64_sep _ _ _ _ (by rw [rX8 A]; apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;>
              (try rw [toNat_ofNat_lt (by omega)]) <;> omega),
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rX8 A 8, read64_write64_same]
          rfl
        · unfold HoldsU64; refine ⟨by omega, ?_⟩
          rw [hw (k := 16) (by omega)]
          unfold memW
          rw [read64_write64_sep _ _ _ _ (sepS 16 (by omega)), read64_write64_sep _ _ _ _ (sepC 16 (by omega)),
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rX8 A 16, read64_write64_same,
            toNat_ofNat_lt (by omega)]
        · rw [memfn]; exact hby

end

end Ssz.ARM64.ssz_serialize
