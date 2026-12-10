import SszProofs.ARM64.ssz_serialize_size.SEntry

/-!
`ssz_serialize_size` after the scratch check passed: SETUP_CTX, the call of
`ssz_encode_value` (`call1`), CBNZ X0 (a refusal of the measure pass goes to LEAVE with the
status of the call), else `size := cursor + 24` (6064 to 6072), MOV X0, #0, B 90 and LEAVE
(`ok_path`). Also the frame facts both functions use after a call: the cursor word
(`cur_read`) and the frame permissions (`cr_frame`, `cw_frame`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem cur_read {f : State} {n : Nat} (hcur : HoldsU64 (fun p => f.mem.read8 p) (curN e.state) n) :
    f.mem.read64 (S0 e.state + 0x80#64) = BitVec.ofNat 64 n := by
  have h2 := hcur.2
  rw [u64At_read64 _ f.mem (fun _ => rfl)] at h2
  have e0 : BitVec.ofNat 64 (curN e.state) = S0 e.state + 0x80#64 := by
    unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e0] at h2
  apply BitVec.eq_of_toNat_eq
  rw [h2, toNat_ofNat_lt hcur.1]

theorem nodeRec_root (L : L2In m t v sc R W) :
    Ssz.Reference.nodeRec (descriptorAt m t) (descriptorAt m t).root = rootNode m t := by
  obtain ⟨n, hn⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ _ (dfacts L).2.2.1
  rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn]
  unfold rootNode; rw [hn]; rfl

theorem frame_k (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k < 144) : stack e (S0 e.state + BitVec.ofNat 64 k) :=
  frame_within A (c := k) (k := 1) (by omega) (by unfold Within; simp)

theorem cr_frame (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 Wc f) {j : Nat} (hj : j + 8 ≤ 144) :
    f.mem.canRead (S0 e.state + BitVec.ofNat 64 j) 8 = true := by
  have keep := (enter_keep e.state).trans c.keep
  exact canRead_range _ _ 144 j 8 hj fun k hk => (keep _).1 (A.stackPerm _ (frame_k A hk)).1

theorem cw_frame (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 Wc f) {j : Nat} (hj : j + 8 ≤ 144) :
    f.mem.canWrite (S0 e.state + BitVec.ofNat 64 j) 8 = true := by
  have keep := (enter_keep e.state).trans c.keep
  exact canWrite_range _ _ 144 j 8 hj fun k hk => by rw [(keep _).2]; exact (A.stackPerm _ (frame_k A hk)).2

/-- Writable after any of the run: a caller writable byte range. -/
theorem cw_out (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 Wc f) {N n j : Nat} (hN : N + n ≤ 2 ^ 64) (hj : j + 8 ≤ n)
    (hw : ∀ p, Ssz.Layout.Within N n p → W p) :
    f.mem.canWrite (BitVec.ofNat 64 N + BitVec.ofNat 64 j) 8 = true := by
  have keep := (enter_keep e.state).trans c.keep
  exact canWrite_range _ _ n j 8 hj fun k hk => by
    rw [(keep _).2]; exact (A.writePerm _ (hw _ (within_offset_nat hN hk))).2

/-- Readable after any of the run: a caller readable byte range. -/
theorem cr_in (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 Wc f) {N n j : Nat} (hN : N + n ≤ 2 ^ 64) (hj : j + 8 ≤ n)
    (hr : ∀ p, Ssz.Layout.Within N n p → R p) :
    f.mem.canRead (BitVec.ofNat 64 N + BitVec.ofNat 64 j) 8 = true := by
  have keep := (enter_keep e.state).trans c.keep
  exact canRead_range _ _ n j 8 hj fun k hk => (keep _).1 (A.readPerm _ (hr _ (within_offset_nat hN hk)))

end

section
open Ssz.Contract.SerializeSize
variable {e : Env} {m : Bytes} {a : Args}

theorem ok_path (hEnc : EncEqual) (he : entry m a)
    (A : Adm 5856 a.type a.value a.scratch a.size (readable m a) (writable m a) e m)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut 5856 e.base e.state u) :
    ∃ fn Lst, Fin e (readable m a) (writable m a) m (49 + encSteps (encLen m a.type a.value)) u fn Lst ∧
      result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p) := by
  have h : Off 5856 := Or.inl rfl
  have L := sIn he
  have sF := size_fit he
  have r := room A
  have al := al0 A
  obtain ⟨u2, s2, c2, so⟩ := to_call h L A big c0 ho
  obtain ⟨bytes, ok, f, evs, hb, hwalk, hwc, hlt, sg, co, steps, hok, hbad, kept⟩ :=
    call1 hEnc h L A big c2 so (out := a.size) (outN := 8) sF (by omega) (fun p hp => Or.inl hp)
  have pcf : f.pc = e.base + BitVec.ofNat 64 6060 := co.pc
  have spf : f.sp = S0 e.state := co.sp
  have encl : encLen m a.type a.value = bytes.size := encLen_eq hwalk
  cases ok
  · -- the measure pass refused: CBNZ X0 taken to LEAVE, X0 is the status of the callee
    have x0 := hbad rfl
    have nz : f.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro h0; rw [h0] at x0; revert x0; decide
    obtain ⟨u3, s3, c3, j3⟩ := zstep_cbnz_taken (ret := ret e) (d := 6088) co.ctx pcf (by decide) i6060 (by decide) nz
    obtain ⟨fn, w, out⟩ := tail_end h c3 (by rw [j3.pc]; rfl) al (frame_out A (fun p hp => notStack A (Or.inr hp)))
      (frame_perm A)
    refine ⟨fn, _, ⟨s2.walk (sg.walk (s3.walk w)), ?_, ?_,
      ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, ?_⟩
    · exact (good_pev1 A (5856 + 72)).append ((good_set L A big).append (co.good.append
        ((good_pev1 A 6060).append (good_leave A))))
    · simp only [List.length_append, List.length_cons, List.length_nil, setTr, leaveTrace]
      rw [encl]
      omega
    · intro p hw hs
      rw [out.mem, j3.mem, kept p (fun h' => hs (by
        rw [stack_iff A]; rw [cur_eq L A big, S0_toNat r.1] at h'; unfold Ssz.Layout.Within at h'; omega))
        (fun h' => hs h'.1)]
      exact mB_out L A big hs (fun h' => hw (Or.inr h'))
    · have x0v : (fn.readReg64 (x 0)).toNat = Status.RANGE := by
        rw [out.x0]; show (u3.readReg64 (.gpr 0#5)).toNat = _; rw [j3.regs]; exact x0
      rw [x0v]
      apply (Ssz.Proofs.Reference.EncodeComposes.serializeSize_iff_walk m a he _ _).mpr
      have hw : Ssz.Reference.serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) =
          .error Status.RANGE := by
        unfold Ssz.Reference.serializeSizeWalk
        rw [nodeRec_root L, if_neg big, hwc]; rfl
      rw [hw]
  · -- the measure pass accepted
    obtain ⟨x0, hcur⟩ := hok rfl
    have z : f.readReg64 (.gpr 0#5) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [x0]; rfl
    obtain ⟨ua, sa, ca, ja⟩ := zstep_cbnz_next (ret := ret e) co.ctx pcf (by decide) i6060 z
    have spa : ua.sp = S0 e.state := ca.sp
    -- 6064: x9 := cursor
    obtain ⟨u3, s3, c3, r3⟩ := zstep_ldr_sp (ret := ret e) ca ja.pc (by decide) i6064 (by decide) (by decide)
      (by rw [spa]; exact al) (by rw [spa]; exact cr_frame A ca (j := 128) (by omega))
    rw [spa] at s3 r3
    have x9_3 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 bytes.size := by rw [r3.val, ja.mem, cur_read hcur]
    -- 6068: x9 += 24
    obtain ⟨u4, s4, c4, r4⟩ := zstep_addi (ret := ret e) c3 r3.pc (by decide) i6068 (by decide) (by decide)
    have x22_4 : u4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.size := by
      rw [r4.other _ (by decide), r3.other _ (by decide), ja.regs,
        co.regs _ (Or.inr ⟨by decide, by decide⟩), so.x22, reg3 A]
    -- 6072: size := x9
    obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := zstep_str (ret := ret e) c4 r4.pc (by decide) i6072
      (by rw [x22_4]; exact cw_out A c4 (j := 0) sF (by omega) (fun p hp => Or.inl hp))
      (fun p hp => by
        rw [x22_4, BitVec.add_zero] at hp
        exact Or.inl (Or.inl ((within_nat_iff sF p).mp hp)))
    rw [x22_4] at s5 m5
    -- 6076, 6080: x0 := 0, B 90
    obtain ⟨u6, s6, c6, r6⟩ := zstep_movz (ret := ret e) c5 pc5 (by decide) i6076 (by decide) (by decide)
    obtain ⟨u7, s7, c7, j7⟩ := zstep_b (ret := ret e) (d := 6088) c6 r6.pc (by decide) i6080 rfl
    obtain ⟨fn, w, out⟩ := tail_end h c7 (by rw [j7.pc]; rfl) al (frame_out A (fun p hp => notStack A (Or.inr hp)))
      (frame_perm A)
    have hv : u4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (bytes.size + 24) := by
      rw [r4.val, x9_3, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64]
    have memF : fn.mem = f.mem.write64 (BitVec.ofNat 64 a.size + 0#64) (BitVec.ofNat 64 (bytes.size + 24)) := by
      rw [out.mem, j7.mem, r6.mem, m5, r4.mem, r3.mem, ja.mem, hv]
    refine ⟨fn, _, ⟨s2.walk (sg.walk (sa.walk (s3.walk (s4.walk (s5.walk (s6.walk (s7.walk w))))))), ?_, ?_,
      ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_⟩, ?_⟩
    · refine (good_pev1 A (5856 + 72)).append ((good_set L A big).append (co.good.append
        ((good_pev1 A 6060).append ?_)))
      refine Good.append ?_ ((good_pev1 A _).append (Good.append ?_ ((good_pev1 A _).append
        ((good_pev1 A _).append (good_leave A)))))
      · apply good_of_own; intro ev hev
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev
        exact ok_frame A (c := 128) (by omega)
      · apply good_of_own; intro ev hev
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev
        rw [BitVec.add_zero]
        exact ok_wr A sF (fun p hp => Or.inl hp)
    · simp only [List.length_append, List.length_cons, List.length_nil, setTr, leaveTrace]
      rw [encl]
      omega
    · intro p hw hs
      have hn : ¬Ssz.ARM64.Within (BitVec.ofNat 64 a.size + 0#64) 8 p := by
        rw [BitVec.add_zero, within_nat_iff sF]; exact fun h' => hw (Or.inl h')
      rw [memF, read8_write64_out _ _ _ _ hn, kept p (fun h' => hs (by
        rw [stack_iff A]; rw [cur_eq L A big, S0_toNat r.1] at h'; unfold Ssz.Layout.Within at h'; omega))
        (fun h' => hs h'.1)]
      exact mB_out L A big hs (fun h' => hw (Or.inr h'))
    · have x0v : fn.readReg64 (x 0) = 0#64 := by
        rw [out.x0]; show u7.readReg64 (.gpr 0#5) = _; rw [j7.regs, r6.val]; rfl
      rw [x0v]
      apply (Ssz.Proofs.Reference.EncodeComposes.serializeSize_iff_walk m a he _ _).mpr
      have hw : Ssz.Reference.serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) =
          .ok (24 + bytes.size) := by
        unfold Ssz.Reference.serializeSizeWalk
        rw [nodeRec_root L, if_neg big, hwc]; rfl
      rw [hw]
      refine ⟨rfl, ?_⟩
      unfold HoldsU64
      refine ⟨by omega, ?_⟩
      rw [u64At_read64 _ fn.mem (fun _ => rfl), memF, BitVec.add_zero, read64_write64_same, toNat_ofNat_lt (by omega)]
      omega

end

end Ssz.ARM64.ssz_serialize_size
