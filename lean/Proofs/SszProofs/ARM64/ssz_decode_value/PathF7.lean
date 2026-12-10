import SszProofs.ARM64.ssz_decode_value.PathF6

/-!
Group (f), pass 1, a fixed field: `fix_head`, 7316 to 7400 (the loop and flag tests, then
X10 = `v + mem_offset`, X24 = the field's node, X27 = the node's `ssz_size`), the state
before `DE_CHILD` at 6156. The field is a variable `f` with `hf : (fsl m a)[k] = f`, so that
the statement holds no list access under `nodeRec`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- 7316 to 7400 for a fixed field `k` (record `f`). -/
theorem fix_head (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7316) (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length)
    {f : TypeField} (hf : (fsl m a)[k]'hkl = f) (hfv : fieldVariable f = false) :
    ∃ w evs', Core e m a w (evs ++ evs') ∧ evs'.length = 12 ∧ w.pc = e.base + BitVec.ofNat 64 7404 ∧
      w.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) ∧
      w.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) ∧
      w.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nodeRec (D m a) f.node).sszSize ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
        w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      w.mem = u.mem := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hfa : u64At m (fa m a k + 8) = f.memOffset ∧ u64At m (fa m a k + 0) = f.node := by
    rw [← hf, fsl_get]; exact ⟨rfl, rfl⟩
  have hj : f.node < (D m a).nodesCount := by rw [← hf]; exact (ffacts he hk hkl).1
  obtain ⟨w0, cw, pcw, mw, kw⟩ := head41 he A fend core pc p hkl2
  have hfv' : fieldVariable ((fsl m a)[k]'(by rw [fsl_len]; exact hkl2)) = false := by rw [hf]; exact hfv
  rw [if_neg (by rw [hfv']; decide)] at pcw
  have x28 : w0.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) := by rw [kw _ (by decide)]; exact p.x28
  -- 7376: mem_offset
  obtain ⟨ok1, val1, g1⟩ := frec he A hk hkl2 (c := 8) (by omega) 7376
  rw [← ofNat_add] at ok1 val1 g1
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) cw.ctx pcw (by decide) i7376 rfl (by decide) x28 ok1
  -- 7380: v + mem_offset
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret e) c1 r1.pc (by decide) i7380 rfl (by decide)
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) := by
    rw [r2.val, r1.other _ (by decide), kw _ (by decide), p.x22, r1.val, val1, hfa.1, ofNat_add]
  -- 7384: the field's node
  obtain ⟨ok3, val3, g3⟩ := frec he A hk hkl2 (c := 0) (by omega) 7384
  rw [← ofNat_add] at ok3 val3 g3
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i7384 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide)]; exact x28) ok3
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 f.node := by rw [r3.val, val3, hfa.2]
  -- 7388: ctx.nodes
  obtain ⟨ok4, val4, g4⟩ := nodes_T0 he A 7388
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i7388 rfl (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), kw _ (by decide)]; exact core.x19)
    ok4
  obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i7392 rfl (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i7396 rfl (by decide)
  have v24 : u6.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) := by
    rw [r6.val, r5.other _ (by decide), r4.val, val4, r5.other _ (by decide), r4.other _ (by decide), v11, r5.val]
    unfold Ssz.Layout.Descriptor.nodeAddr
    have hb : (D m a).base = a.desc := rfl
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.nodeStride]
    omega
  -- 7400: the node's ssz_size
  obtain ⟨ok7, val7, g7⟩ := node_rec he A hj 7400
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i7400 rfl (by decide) v24 ok7
  have k7 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
      u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 a3 a4 a5 a6 => by
    rw [r7.other _ a6, r6.other _ a5, r5.other _ a4, r4.other _ a3, r3.other _ a2, r2.other _ a1, r1.other _ a1,
      kw _ a1]
  have m7 : u7.mem = u.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem, mw]
  have g := g1.append ((good_pev1 A 7380).append (g3.append (g4.append ((good_pev1 A 7392).append
    ((good_pev1 A 7396).append g7)))))
  have core7 := cw.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))) c7 g
    (fun j hj => by
      rw [k7 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
        kw j (by rcases hj with rfl | rfl | rfl <;> decide)])
    (fun q _ => by rw [m7, mw])
  refine ⟨u7, _, by simpa only [List.append_assoc] using core7, by simp, r7.pc, ?_, ?_, ?_, k7, m7⟩
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide)]; exact v10
  · rw [r7.other _ (by decide)]; exact v24
  · rw [r7.val, val7]

end

end Ssz.ARM64.ssz_decode_value
