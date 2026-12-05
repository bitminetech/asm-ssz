import SszProofs.ARM64.ssz_deserialize.Paths5

/-!
`ssz_deserialize`: the variable-size path, from the CBZ on `ssz_size` (7880) to label 89:
the BL of `ssz_decode_value` (8000) from the hypothesis `DecodeEq` and the status check.
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup top_measure deSlot_fixed deSlot deState Verdict)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem var_walk_eq (he : entry m a) (vr : (rootNode m a.type).sszSize = 0) :
    decWalk (descriptorAt m a.type) m (startN m a + byteListCount m a.serialized) (valueFuel (descriptorAt m a.type))
      (descriptorAt m a.type).root (deSlot (descriptorAt m a.type) 0) (byteListCount m a.serialized)
      (deState (descriptorAt m a.type) 0 (startN m a)) =
    WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ := by
  obtain ⟨d1, d2⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_var (descriptorAt m a.type) 0 (startN m a)
    (by rw [rootNode_rec he]; exact vr)
  rw [d1, d2]

theorem list_iff (he : entry m a) (A : Adm e m a) :
    (kindW e.state = 4#64 ∨ kindW e.state = 6#64) ↔
      ((rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList) := by
  have rl := (root_lt he).1
  rw [kindW_val he A, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ofNat_eq_iff rl (by norm_num),
    ofNat_eq_iff rl (by norm_num)]
  rfl

/-- The trace from the root-size branch through the measure call to label 89. -/
def varMeasureEvents (e : Env) (m : Bytes) (a : Args) (t : State) (evs : List Event) : List Event :=
  varGoEvents e.base e.state ++ ((mkEvent e.sha (.bl 0xfffffffffffff510#64) t :: evs) ++
    match WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ with
    | .error _ => [pev e.base 8004 (S0 e.state)]
    | .ok state => varAfterEvents e.base e.state
        (decide (state.pos = startN m a + byteListCount m a.serialized)))

/-- The variable-size path to label 89 with the call trace exposed. -/
theorem at89_var_trace (hD : DecodeEq) (hE : DecErrNZ) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {ret : BitVec 64}
    (vr : (rootNode m a.type).sszSize = 0)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (hb : SetB e.base e.state u) :
    ∃ t L, Seg e.base e.sha ret u t L ∧ L.length ≤ 40 + 2 ^ (72 * 23) ∧ GoodH e m a L ∧ At89C e m a t ∧
      ∃ before after events, AtCall e.base e.state u before 8000 (memV e.base e.state) ∧
        DOut e m a before after 8000 (mkEvent e.sha (.bl 0xfffffffffffff510#64) before) events ∧
        L = varMeasureEvents e m a before events := by
  have r := room A
  have al := al0 A
  obtain ⟨t, pcF, ct, ac⟩ := var_go_trace (ret := ret) (P := OK e m a) c hb (fun o => ok_pev A) al (frameW A)
    (ok_frame A (c := 112) (by omega)) (szz_zero he A vr)
  obtain ⟨sg1, l1, g1⟩ := good_of_pcTrace pcF
  have hag : ∀ p, ¬stack e p → mV e p = mF e p := fun p hs => by
    show (memV e.base e.state).read8 p = (memF e.base e.state).read8 p
    exact rdV_byte _ _ (frame_stack he A big hs)
  have ts := ts_V he A big (hcE_of he A) vr
  obtain ⟨hsha, hzero, hw0, hsz⟩ := ctx_mc he A big hag
  obtain ⟨entC, hver, hrd, hwr⟩ := top_measure ts hw0 0
  have hm : (fun p => t.mem.read8 p) = mV e := by
    funext p; rw [ac.mem]
  obtain ⟨f, evs, sgc, dout⟩ := call_d (ret := ret) hD he A big ct ac (by decide) i8000 (by decide)
    (by rw [hm]; exact entC) (by rw [hm]; exact hrd) (by rw [hm]; exact hwr) (by rw [hm]; exact hsha)
    (by rw [hm]; exact hzero) (by rw [hm]; exact hsz) (by rw [hm]; exact bc_top ts entC)
  have hv := hver (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p) (by rw [← hm]; exact dout.res)
  rw [var_walk_eq he vr] at hv
  have hmt : ∀ p, t.mem.read8 p = mV e p := fun p => by rw [ac.mem]
  have x19f : f.readReg64 (.gpr 19#5) = cA e.state := by
    rw [dout.regs 19#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 19#5 (by decide) (by decide), hb.x19]
  have x24f : f.readReg64 (.gpr 24#5) = kindW e.state := by
    rw [dout.regs 24#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 24#5 (by decide) (by decide), hb.x24]
  have x25f : f.readReg64 (.gpr 25#5) = z0 := by
    rw [dout.regs 25#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 25#5 (by decide) (by decide), hb.x25]
  have x20f : f.readReg64 (.gpr 20#5) = nodeA e.state := by
    rw [dout.regs 20#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 20#5 (by decide) (by decide), hb.x20]
  have x21f : f.readReg64 (.gpr 21#5) = rB e.state := by
    rw [dout.regs 21#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 21#5 (by decide) (by decide), hb.x21]
  have x22f : f.readReg64 (.gpr 22#5) = rZ e.state := by
    rw [dout.regs 22#5 (Or.inr ⟨by decide, by decide⟩), ac.keep 22#5 (by decide) (by decide), hb.x22]
  have fromSetup : ∀ p, ¬stack e p → f.mem.read8 p = mF e p := by
    intro p hs
    rw [dout.kept p (fun h' => hs (cur_stack A h')) (Or.inl hs), ac.mem]
    exact hag p hs
  have wend := end_word he A big hmt ts.ctxEnd dout.kept
  have steps : (mkEvent e.sha (.bl 0xfffffffffffff510#64) t :: evs).length ≤ 1 + 2 ^ (72 * 23) := by
    have := dout.steps
    simp only [List.length_cons]; omega
  cases hw : WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ with
  | error c' =>
    rw [hw] at hv
    have hs' : (f.readReg64 (x 0)).toNat = c' := by unfold Verdict at hv; exact hv
    have nz : f.readReg64 (.gpr 0#5) ≠ 0#64 := fun h0 =>
      hE _ _ _ _ _ _ _ _ _ hw (by rw [← hs']; show (f.readReg64 (.gpr 0#5)).toNat = 0; rw [h0]; rfl)
    obtain ⟨t', pc2, ct2, a89⟩ := after_err_trace (ret := ret) (P := OK e m a) (s := e.state) dout.ctx dout.pc (by decide)
      i8004 (by decide) dout.sp (fun o => ok_pev A) nz
    obtain ⟨sg3, l3, g3⟩ := good_of_pcTrace pc2
    refine ⟨t', _, sg1.trans (sgc.trans sg3), ?_, g1.append (dout.good.append g3), ⟨ct2, a89.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨t, f, evs, ac, dout, ?_⟩⟩
    · simp only [List.length_append]; omega
    · rw [a89.keep 22#5 (by decide) (by decide) (by decide), x22f]
    · rw [a89.keep 19#5 (by decide) (by decide) (by decide), x19f]
    · rw [a89.keep 20#5 (by decide) (by decide) (by decide), x20f]
    · rw [a89.keep 21#5 (by decide) (by decide) (by decide), x21f]
    · intro p hw' hs; rw [a89.mem, fromSetup p hs]; exact mF_outside_scratch he A big hw' hs
    · intro p hs; rw [a89.mem]; exact fromSetup p hs
    · rw [top_var_err he vr hw]
      show (t'.readReg64 (.gpr 0#5)).toNat = c' ∧ t'.readReg64 (.gpr 0#5) ≠ 0#64
      rw [a89.x0]; exact ⟨hs', nz⟩
    · unfold varMeasureEvents
      rw [hw]
  | ok st =>
    rw [hw] at hv
    unfold Verdict at hv
    obtain ⟨hs0, hpos, hnext, _⟩ := hv
    have z : f.readReg64 (.gpr 0#5) = 0#64 := BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; exact hs0)
    have cA18 : cA e.state + 0x18#64 = rS e.state + BitVec.ofNat 64 120 := by
      show rS e.state + (0x060#12 : BitVec 12).zeroExtend 64 + BitVec.ofNat 64 24 = _
      rw [cA_add]
    obtain ⟨t', pc2, ct2, a89, x26⟩ := var_ok_trace (ret := ret) (P := OK e m a) (s := e.state) dout.ctx dout.pc dout.sp
      x19f x24f x25f al (frame_read A dout.ctx (k := 136) (by omega)) (frame_read A dout.ctx (k := 128) (by omega))
      (by rw [cA18]; exact scr_read he A big dout.ctx (k := 120) (by omega)) (fun o => ok_pev A)
      (ok_frame A (c := 136) (by omega)) (ok_frame A (c := 128) (by omega)) (ok_cA he A big (k := 24) (by omega)) z
    obtain ⟨sg3, l3, g3⟩ := good_of_pcTrace pc2
    have wpos : (f.mem.read64 (S0 e.state + 0x80#64)).toNat = st.pos := by
      have h1 := hpos.2
      rw [u64At_read64 (fun p => f.mem.read8 p) f.mem (fun _ => rfl)] at h1
      rw [ofNat_cur he A big] at h1
      exact h1
    have wnext : f.mem.read64 (S0 e.state + 0x88#64) = BitVec.ofNat 64 st.next := by
      have h1 := hnext.2
      rw [u64At_read64 (fun p => f.mem.read8 p) f.mem (fun _ => rfl), ofNat_cur_add he A big] at h1
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofNat_lt hnext.1]
      exact h1
    refine ⟨t', _, sg1.trans (sgc.trans sg3), ?_, g1.append (dout.good.append g3), ⟨ct2, a89.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨t, f, evs, ac, dout, ?_⟩⟩
    · simp only [List.length_append]; omega
    · rw [a89.keep 22#5 (by decide) (by decide) (by decide), x22f]
    · rw [a89.keep 19#5 (by decide) (by decide) (by decide), x19f]
    · rw [a89.keep 20#5 (by decide) (by decide) (by decide), x20f]
    · rw [a89.keep 21#5 (by decide) (by decide) (by decide), x21f]
    · intro p hw' hs; rw [a89.mem, fromSetup p hs]; exact mF_outside_scratch he A big hw' hs
    · intro p hs; rw [a89.mem]; exact fromSetup p hs
    · have hd := top_var_ok he vr hw
      have x26v : t'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 st.next := by
        rw [x26]; show f.mem.read64 (S0 e.state + 0x88#64) - z0 = _
        rw [wnext, show z0 = 0#64 from rfl, BitVec.sub_zero]
      by_cases hl : (rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList
      · rw [hd, if_pos hl]
        refine ⟨?_, ?_, ?_⟩
        · rw [a89.x0, if_pos ((list_iff he A).mpr hl)]; rfl
        · rw [x26v, Nat.sub_zero]
        · rw [Nat.sub_zero]; exact hnext.1
      · rw [hd, if_neg hl]
        by_cases hp : st.pos = startN m a + byteListCount m a.serialized
        · rw [if_neg (not_not.mpr hp)]
          have hq : f.mem.read64 (S0 e.state + 0x80#64) = f.mem.read64 (cA e.state + 0x18#64) :=
            BitVec.eq_of_toNat_eq (by rw [wpos, wend, hp])
          refine ⟨?_, ?_, ?_⟩
          · rw [a89.x0, if_neg (fun h' => hl ((list_iff he A).mp h')), if_pos hq]; rfl
          · rw [x26v, Nat.sub_zero]
          · rw [Nat.sub_zero]; exact hnext.1
        · rw [if_pos hp]
          have hq : f.mem.read64 (S0 e.state + 0x80#64) ≠ f.mem.read64 (cA e.state + 0x18#64) := fun h' =>
            hp (by rw [← wpos, ← wend, h'])
          rw [a89.x0, if_neg (fun h' => hl ((list_iff he A).mp h')), if_neg hq]
          exact ⟨rfl, by decide⟩
    · unfold varMeasureEvents
      rw [hw, cursorDecision_eq wpos wend]

theorem at89_var (hD : DecodeEq) (hE : DecErrNZ) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {ret : BitVec 64}
    (vr : (rootNode m a.type).sszSize = 0)
    {u : State} (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (hb : SetB e.base e.state u) :
    ∃ t L, Seg e.base e.sha ret u t L ∧ L.length ≤ 40 + 2 ^ (72 * 23) ∧ GoodH e m a L ∧ At89C e m a t := by
  obtain ⟨t, events, seg, len, good, at89, _⟩ := at89_var_trace hD hE he A big vr c hb
  exact ⟨t, events, seg, len, good, at89⟩

end

end Ssz.ARM64.ssz_deserialize
