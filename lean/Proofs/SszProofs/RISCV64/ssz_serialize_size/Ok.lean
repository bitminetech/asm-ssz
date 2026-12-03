import SszProofs.RISCV64.ssz_serialize_size.Small

/-! The `SSZ_OK` run: to the `jal`, the call of `ssz_encode_value` through
`LocalCallL.call` with the callee's `EncAt` (bound 1728), the size store and LEAVE. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.EncodeTop (encArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The encoding length of the caller's value (0 when the reference refuses). -/
def lenTop (m : Bytes) (a : Args) : Nat :=
  match Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) with
  | .ok b => b.size
  | .error _ => 0

/-- The nesting levels of the root type. -/
def lvTop (m : Bytes) (a : Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root

theorem callee_name (base : Addr) : Machine.calleeName base (base + 0) = "ssz_encode_value" := by
  unfold Machine.calleeName
  rw [if_neg (by
    unfold Ssz.RISCV64.shaBase Image.shaOffset
    rw [show (base + 0 : Addr) = base + ofN 0 from rfl, Ssz.RISCV64.Bytes.addr_eq_iff base (by decide) (by decide)]
    decide)]
  simp [Image.functions, routineBase, show Image.ssz_encode_value.offset = 0 from rfl,
    show Image.ssz_encode_value.name = "ssz_encode_value" from rfl]

/-- Size bytes are apart from the frame slots. -/
theorem sep_of {sp : Addr} {z : Nat} (hz : z + 8 ≤ 2 ^ 64) (big : 96 ≤ sp.toNat)
    (ns : ∀ j < 8, ¬(0 < (sp - ofN (z + j)).toNat ∧ (sp - ofN (z + j)).toNat ≤ 1872)) :
    ∀ k < 11, ∀ i < 8, 8 ≤ (slot sp k + ofN i - (ofN z + 0)).toNat := by
  intro k hk i hi
  by_contra hc
  apply ns ((slot sp k + ofN i - (ofN z + 0)).toNat) (by omega)
  unfold slot
  generalize hd : (sp - ofN (96 - 8 * k) + ofN i - (ofN z + 0)).toNat = d at *
  have : ofN (z + d) = sp - ofN (96 - 8 * k) + ofN i := by
    rw [← hd]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; bv_omega
  rw [this]; bv_omega

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

theorem lv_eq (hp : P.nScr ≤ P.scr) :
    ssz_encode_value.levels (mcOf base e a P) (calleeA m a P) = lvTop m a ∧ lvTop m a ≤ 12 := by
  have hv := g.ent.1.1
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv (setup g W hp).desc
  refine ⟨?_, ?_⟩
  · unfold ssz_encode_value.levels lvTop
    show Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt (mcOf base e a P) a.type)
      ((descriptorAt (mcOf base e a P) a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)) = _
    rw [Ssz.Proofs.Reference.Frame.nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr,
      ssz_encode_value.levelsOf_same hS]
  · obtain ⟨info, hi, hl⟩ := hv.2.2.2.2.2.2.2.2.2.1
    unfold lvTop Ssz.Proofs.Reference.CallSite.Measure.levelsOf
    rw [hi]; exact hl

/-- The frame slots of the call memory hold the entry's saved registers. -/
theorem mc_slot {k : Nat} (hk : k < 11) :
    (writes e.cpu.mem (WL base e a P)).read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  have big := spBig W
  have C := W.C
  rw [WL_eq, Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ ?ap]
  · rw [C.sp]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by rw [← C.sp]; omega) hk
  intro w hw i hi
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j, hj8, hj, hwj⟩ := inScr_scrW base a P w (by rw [scrW_eq]; exact h)
    rw [hwj]
    by_contra hc
    apply W.ns (j + (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat) (by omega)
    generalize hd : (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat = d at *
    have : ofN (a.scratch + (j + d)) = slot P.sp k + ofN i := by
      rw [← hd]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; bv_omega
    rw [this]; unfold slot; generalize P.sp = sp at *; bv_omega
  · simp only [slotN, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (unfold slot; generalize P.sp = sp at *; bv_omega)

end

/-- The run when the scratch is large enough, from the callee's `EncAll`. -/
theorem runOk (hE : ssz_encode_value.EncAll) {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) :
    ∃ t evs bytes, runCall base e.cpu 0 evs.length = some (t, evs) ∧ (∀ x ∈ Machine.accesses evs, Q e m a x) ∧
      evs.length ≤ 83 + ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base evs, c = "ssz_encode_value") ∧ Ends e t ∧ t.reg 10 = 0 ∧
      Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes ∧
      HoldsU64 (fun p => t.mem.read8 p) a.size (bytes.size + 24) ∧
      (∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) := by
  have W := wordFacts g hp
  have C := W.C
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  obtain ⟨A1, n1, hn1, H1⟩ := okRun base a P hp
  obtain ⟨R1, Q1⟩ := H1 e m g
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have stJ' : St Tr base e.cpu 0x3d2 (WL base e a P) (viewJ a P) s := stJ
  have listed : localAt (s.pc - base).toNat = some jalOp := stJ.listed (by decide) Listed.at_a2
  have perms : (jalOp.accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x3d2) (w := 4) (by have := span_ge; omega) (by decide)]
  obtain ⟨bytes, CF⟩ := callee g W hp
  obtain ⟨lvE, lvL⟩ := lv_eq g W hp
  have eqC := (hE ssz_encode_value.bound (mcOf base e a P) (calleeA m a P) CF.entry
    (by rw [lvE]; unfold ssz_encode_value.frameBytes ssz_encode_value.bound; omega) (le_refl _)).1
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, -⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed perms rfl (fun sail bd vw => callee_adm g W hp stJ' sail bd vw)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have big2 := spBig W
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have sl := slN_eq g W
  have zF := F.zF
  have zA := F.zA
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have spcE : s.reg 2 = spc P := stJ.known 2 _ rfl
  have hpc : out.pc = base + ofN 0x3d6 := by
    rw [opc, jal_reg, if_neg (by decide), if_pos rfl, stJ.pc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add]
  have hsp2 : out.reg 2 = P.sp + -(ofN 144) := by rw [osp, jal_reg' s (by decide) (by decide), spcE]; rfl
  have h20 : out.reg 20 = ofN a.size := by
    rw [osaved 20 (by decide), jal_reg' s (by decide) (by decide)]; exact stJ.known 20 _ rfl
  have canRc : e.cpu.mem.canRead (P.sp + -(ofN 144) + 0x20) 8 = true :=
    Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi =>
      (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have szW : ∀ i < 8, writable m a (ofN a.size + 0 + ofN i) := by
    intro i hi; left; unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have szA : (ofN a.size + 0).toNat % 8 = 0 := by rw [add0, toNat_of (by omega)]; exact zA
  have canW : e.cpu.mem.canWrite (ofN a.size + 0) 8 = true :=
    Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (adm.writePerm _ (szW i hi)).2
  have nsz : ∀ j < 8, ¬(0 < (P.sp - ofN (a.size + j)).toNat ∧ (P.sp - ofN (a.size + j)).toNat ≤ 1872) := by
    intro j hj hs
    have hw := szW j hj
    rw [add0, ← BitVec.ofNat_add] at hw
    exact (adm.stackApart _ (stkN _ hs.1 hs.2)).2.2 hw
  have hsep := sep_of zF (by omega) nsz
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finOk placed segC.auth hpc P.sp hsp2 big spA canR canRc h20 szA canW hsep
  obtain ⟨evs, hrunE, hacc, hlen, hcalls⟩ := (seg1.trans segC).done dT
  -- the callee's stack region and footprint, in the caller's terms
  have e2 : e'.cpu.reg 2 = spc P := by rw [he'c, jal_reg' s (by decide) (by decide), spcE]
  have cstk : ∀ q, Machine.stack ssz_encode_value.bound e' q → Machine.stack bound e q := by
    intro q hq
    unfold Machine.stack ssz_encode_value.bound at hq
    rw [e2] at hq
    unfold spc at hq
    exact stkN q (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega)
  have cimg : ∀ q, Machine.image e' q ↔ Machine.image e q := by
    intro q; unfold Machine.image; rw [he'b, g.base]
  have curStk : ∀ q, Within (slN P) 48 q → Machine.stack bound e q := fun q h => loc_stack g W h
  have outEq : ∀ p, ¬Within (slN P + 32) 8 p → ¬Machine.stack ssz_encode_value.bound e' p →
      out.mem.read8 p = mcOf base e a P p := fun p h1 h2 => G.unchanged p (fun hw => h1 (CF.writes p hw)) h2
  -- the cursor after the call
  obtain ⟨-, hcur⟩ := CF.result _ _ G.result
  have cur : out.mem.read64 (P.sp + -(ofN 144) + 0x20) = ofN bytes.size := by
    have := Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl) (slN P + 32)
    have hx : ofN (slN P + 32) = P.sp + -(ofN 144) + 0x20 := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega), sl]; generalize P.sp = sp at *; bv_omega
    rw [hx] at this
    apply BitVec.eq_of_toNat_eq
    rw [← this]; rw [show u64At (fun p => out.mem.read8 p) (slN P + 32) = bytes.size from hcur.2,
      toNat_of (by have := CF.lt; omega)]
  -- the frame slots after the call
  have slotOut : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot g W hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [outEq _ ?_ ?_]
    · rfl
    · unfold Within slot; rw [sl]; generalize P.sp = sp at *; bv_omega
    · unfold Machine.stack ssz_encode_value.bound slot; rw [e2]; unfold spc; generalize P.sp = sp at *; bv_omega
  refine ⟨t, evs, bytes, by rw [hlen]; exact hrunE, ?_, ?_, ?_, ⟨?_, by rw [t2, V.1], ?_⟩, t10, CF.enc, ?_, ?_⟩
  · -- the footprint of every access
    intro x hx
    rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx | hx) | hx
    · exact Q1 x hx
    · rw [show jalOp.accesses s = [Access.fetch s.pc 4] from rfl] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact Footprint.ok_fetch _ _
    · intro p hp hs hi
      have hs' : ¬Machine.stack ssz_encode_value.bound e' p := fun h => hs (cstk p h)
      have hi' : ¬Machine.image e' p := fun h => hi ((cimg p).mp h)
      have mem : ∀ pick : Access → Bool, pick x = true → p ∈ Machine.dataBytes ssz_encode_value.bound e' pick trace := by
        intro pick hpk
        unfold Machine.dataBytes
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨x, ⟨hx, hpk⟩, hp⟩, hs', hi'⟩
      refine ⟨fun hw => ?_, fun hr => ?_⟩
      · exact absurd (curStk p (within_sub g W (by omega) (by omega) (CF.writes p (G.writes p (mem _ hw))))) hs
      · rcases G.reads p (mem _ hr) with h | h
        · rcases CF.reads p h with h | h | h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
            exact Or.inr (scr_w g W (within_sub g W (by unfold scrSha; omega) (by unfold scrSha scratchSize; omega) h))
          · refine absurd (zt_image g ?_) hi
            rwa [show ctxZero (mcOf base e a P) (a.scratch + scrCtx) = (zv base).toNat from by
              unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero W] at h
          · exact absurd (curStk p (within_sub g W (by omega) (by omega) h)) hs
          · exact absurd (curStk p (within_sub g W (by omega) (by omega) h)) hs
        · exact absurd (curStk p (within_sub g W (by omega) (by omega) (CF.writes p h))) hs
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
      · exact Footprint.ok_fetch _ _
      · apply Footprint.ok_read
        intro i hi hs
        have hi' : i < 8 := hi
        exact absurd (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega)) hs
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_write _ _ fun i hi _ _ => szW i hi
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_fetch _ _
      · simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
        · exact Footprint.ok_fetch _ _
        · apply Footprint.ok_read
          intro i hi hs
          have hi' : i < 8 := hi
          exact absurd (stkN _ (by unfold slot; generalize P.sp = sp at *; bv_omega)
            (by unfold slot; generalize P.sp = sp at *; bv_omega)) hs
        · exact Footprint.ok_fetch _ _
        · exact Footprint.ok_fetch _ _
  · -- the step count
    have hs := G.steps
    have hst : (Machine.project ssz_encode_value.bound e' out trace).steps = trace.length := rfl
    rw [hst] at hs
    have hlenE : Ssz.Contract.EncodeValue.encodedLength (mcOf base e a P) (calleeA m a P) = bytes.size := by
      have hr := G.result
      have hr' : Ssz.Contract.EncodeValue.result (mcOf base e a P) (calleeA m a P) _ _ := hr
      unfold Ssz.Contract.EncodeValue.result at hr'
      obtain ⟨b, hb, -, hh, -⟩ := hr'
      have o0 : Ssz.Contract.EncodeValue.out (mcOf base e a P) (calleeA m a P) = 0 := by
        show u64At (mcOf base e a P) (slN P + 32) = 0
        have : slN P + 32 = (P.sp - ofN 112).toNat := by rw [sl]; generalize P.sp = sp at *; bv_omega
        rw [this]; exact w_cur W
      rw [o0, Nat.zero_add] at hh
      have : b.size = bytes.size := by rw [← hh.2, ← hcur.2]; rfl
      unfold Ssz.Contract.EncodeValue.encodedLength; rw [hb]; exact this
    have hsb : ssz_encode_value.stepBound (mcOf base e a P) (calleeA m a P) =
        ssz_encode_value.stepsFor bytes.size (lvTop m a) := by
      unfold ssz_encode_value.stepBound; rw [hlenE, lvE]
    rw [hlen]; omega
  · -- the calls
    intro c hc
    rw [hcalls] at hc
    simp only [List.nil_append, List.append_nil, List.mem_cons] at hc
    rcases hc with hc | hc
    · rw [hc, jal_pc, stJ.pc, show base + ofN 0x3d2 + 0xfffffffffffffc2e = base + 0 by bv_omega]
      exact callee_name base
    · have := G.calls c (by show c ∈ Machine.calls e'.base trace; rw [he'b]; exact hc)
      simpa [Ssz.Contract.EncodeValue.spec] using this
  · rw [tpc, slotOut 0 (by omega)]; exact aligned_ret _ adm.raEven
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1])
      (fun k hk => by rw [← V.1]; exact slotOut k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide) (by decide) (by decide), osaved 8 (by decide),
        jal_reg' s (by decide) (by decide), stJ.frame 8 rfl]
    · rw [tx 27 (by decide) (by decide) (by decide) (by decide), osaved 27 (by decide),
        jal_reg' s (by decide) (by decide), stJ.frame 27 rfl]
  · refine ⟨by have := CF.lt; omega, ?_⟩
    rw [add0] at tm
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), tm, Ssz.RISCV64.Bytes.read64_write64, cur]
    have := CF.lt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
  · intro p hw hs
    rw [tm, Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ ?h, outEq p ?h1 ?h2]
    · refine mc_eq g W p hs fun hc => hw (scr_w g W ?_)
      have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
      unfold Within scratchSize; omega
    · exact fun h => hs (curStk p (within_sub g W (by omega) (by omega) h))
    · exact fun h => hs (cstk p h)
    · by_contra hc; apply hw; left; unfold Within; rw [add0] at hc; bv_omega

end Ssz.RISCV64.ssz_serialize_size
