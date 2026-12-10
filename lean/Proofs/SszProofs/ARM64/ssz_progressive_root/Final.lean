import SszProofs.ARM64.ssz_progressive_root.Glue
import SszProofs.ARM64.ssz_progressive_root.Tail
import SszProofs.ARM64.MerkleRecSteps

/-!
`ssz_progressive_root` under the induction: from the `EqualAt` of `ssz_subtree_root` at every
smaller measure, `EqualAt` of `ssz_progressive_root` with the step bound `stProg`
(`prog_step`, the `ProgStep` of `MerkleRec`).
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem kept_wall (he : ProgressiveRoot.entry m a) (A : Adm e m a) {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) :
    ∀ p, ¬ProgressiveRoot.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
  intro p hw hs
  by_cases h : Wall e m a p
  · rcases h with h | ⟨h1, h2⟩ | h
    · exact absurd h hw
    · exact absurd (by rw [stack_iff A]; have := S0_toNat (room he A).1; omega) hs
    · exact absurd (local_stack he A h) hs
  · rw [c.same p h]; exact m0_byte he A hs

/-- The end: from the `mov x0, #0` on, with the result in `out`. -/
theorem prog_end (he : ProgressiveRoot.entry m a) (A : Adm e m a) {f : State} {pre : List Event}
    (sg : Seg e.base e.sha (e.state.readReg64 (x 30)) e.state f pre)
    (G : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a) pre)
    (len : pre.length + 8 ≤ stProg m a)
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f) (pc : f.pc = e.base + BitVec.ofNat 64 2124)
    (I : Inv e m a f)
    (out : rootAt (fun p => f.mem.read8 p) a.out =
      spineWith (leafR m a) (cnt m a) (lo m a) (dp m a)) :
    EqualAt progSpec stProg progM e m a := by
  obtain ⟨fin, wT, memF, rt, x0⟩ := tail he A c pc
  refine prog_finish (sg.walk wT) (G.append (good_tail he A)) ?_ rt x0 ?_ ?_
  · simp only [List.length_append, tailTr_length]; omega
  · rw [memF]
    exact ⟨rfl, out, I.walk, I.wsz⟩
  · rw [memF]; exact kept_wall he A c

theorem w0_wall' (B : Nat) (Wc : BitVec 64 → Prop) {s : State} {p : BitVec 64} (h : W0 s p) : Ws s Wc B p := by
  rcases h with h | h | h
  · exact h.elim
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
  · exact Or.inr (Or.inr h)

theorem stProg_eq : stProg m a = 64 + 33 * (64 + subStepsP cst K (progLv m a) + 6293 + 32) := rfl

theorem zero_bytes (he : ProgressiveRoot.entry m a) {g t : State}
    (hg : ∀ p, g.mem.read8 p = if (p - BitVec.ofNat 64 a.out).toNat < 32 then 0#8 else t.mem.read8 p) :
    (∀ p, ¬Ssz.Layout.Within a.out 32 p → g.mem.read8 p = t.mem.read8 p) ∧
      rootAt (fun p => g.mem.read8 p) a.out = zeroNode := by
  have fo : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.1.2
  refine ⟨fun p hp => ?_, rootAt_zeroNode fun i hi => ?_⟩
  · rw [hg p, if_neg]
    unfold Ssz.Layout.Within at hp
    have := p.isLt
    have h2 := BitVec.toNat_sub p (BitVec.ofNat 64 a.out)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h2
    omega
  · show g.mem.read8 (addr (a.out + i)) = 0#8
    rw [hg, if_pos]
    have h2 := BitVec.toNat_sub (addr (a.out + i)) (BitVec.ofNat 64 a.out)
    unfold addr at h2 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h2
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + i < 2 ^ 64)]
    omega

theorem prog_step (he : ProgressiveRoot.entry m a) (adm : progM.admissible e m a) (ih : IHSub m a) :
    EqualAt progSpec stProg progM e m a := by
  have A := adm_of adm
  obtain ⟨u, sgH, c0, ho⟩ := head he A
  have gH := good_head he A
  have c0w : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c0.widen (fun p hp => w0_wall' _ _ hp)
  have lenH : (enterTrace e.base 1920 e.state.sp 144 ++ headTr e.base e.state).length = 16 := by
    simp [enterTrace, headTr]
  have hstp := stProg_eq (m := m) (a := a)
  have x24e : rO e.state = BitVec.ofNat 64 a.out := reg4 A
  have hS : (s0 e.state).sp = S0 e.state := rfl
  have hlo := lo_lt m a
  have hcn := cnt_lt m a
  by_cases hz : cnt m a ≤ lo m a
  · obtain ⟨v, sgB, cB, jB⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2116) c0w ho.pc (by decide)
      i1984 (by decide) (by
        rw [ho.pstate, lo_val he A, cnt_val he A, cs_ofNat hlo hcn]; simpa using hz)
    have keepV : Keep e.state.mem v.mem := (enter_keep _).trans cB.keep
    obtain ⟨g, sgZ, cZ, pcZ, rgZ, spZ, memZ⟩ := zero_out he A (ret := e.state.readReg64 (x 30)) (P := 2116)
      ⟨i2116, i2120, by decide, by decide⟩ cB hS keepV jB.pc (by rw [jB.regs, ho.x24, x24e])
    obtain ⟨hsame, hrt⟩ := zero_bytes he memZ
    have I0 : Inv e m a u := inv0 he A ho.mem
    have Iv : Inv e m a v := ⟨by rw [jB.mem]; exact I0.walk, by rw [jB.mem]; exact I0.wsz⟩
    have Ig := inv_out he Iv hsame
    refine prog_end he A (sgH.trans (sgB.trans sgZ)) (gH.append ((good_pev_list he A (evs := _) ?_).append
      (good_zero he A 2116))) ?_ cZ (by rw [pcZ]) Ig ?_
    · intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      exact ⟨_, hev⟩
    · simp only [List.length_append, lenH, zeroTr, List.length_cons, List.length_nil]
      omega
    · rw [hrt, spineWith, if_pos hz]
  · have hlt : lo m a < cnt m a := by omega
    obtain ⟨v, sgB, cB, jB⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c0w ho.pc (by decide) i1984 (by
      rw [ho.pstate, lo_val he A, cnt_val he A, cs_ofNat hlo hcn]; simpa using hz)
    have I0 : Inv e m a u := inv0 he A ho.mem
    have so : SOut e m a v :=
      { pc := by rw [jB.pc]
        mem := by rw [jB.mem, ho.mem]
        sp := cB.sp
        x19 := by rw [jB.regs, ho.x19]; exact reg0 A
        x20 := by rw [jB.regs, ho.x20]; exact reg1 A
        x21 := by rw [jB.regs, ho.x21]; exact lo_val he A
        x22 := by rw [jB.regs, ho.x22]; exact dp_val he A
        x23 := by rw [jB.regs, ho.x23]; exact reg3 A
        x24 := by rw [jB.regs, ho.x24]; exact reg4 A
        x25 := by rw [jB.regs, ho.x25]; exact dp_val he A
        x26 := by rw [jB.regs, ho.x26]; exact cnt_val he A }
    obtain ⟨k, hk32, hdk, hlok⟩ := spine_of he
    have hd64 : dp m a ≤ 64 := by omega
    obtain ⟨w, sgS, SS2⟩ := search_loop he so (cnt m a - lo m a) (lo m a) (dp m a) v rfl hlt hd64 (by omega)
      ⟨Ctx.start cB.linked cB.running, so.pc, rfl, so.x21, so.x22⟩
    obtain ⟨m', hkm, hm32, hsl, hlt', hle'⟩ := spineLast_spec (cnt m a) hcn (cnt m a - lo m a) (lo m a) (dp m a) k
      (Nat.le_refl _) ⟨hdk, hlok, hlt⟩
    have keepW : Keep e.state.mem w.mem := ((enter_keep _).trans cB.keep).trans SS2.ctx.keep
    have spv : v.sp = S0 e.state := so.sp
    obtain ⟨g, sgZ, cZ, pcZ, rgZ, spZ, memZ⟩ := zero_out he A (ret := e.state.readReg64 (x 30)) (P := 2028)
      ⟨i2028, i2032, by decide, by decide⟩ SS2.ctx spv keepW SS2.pc
      ((SS2.ctx.regs 24#5 (by decide)).trans so.x24)
    obtain ⟨hsame, hrt⟩ := zero_bytes he memZ
    have Iw : Inv e m a w := inv0 he A (by rw [SS2.mem, so.mem])
    have Ig := inv_out he Iw hsame
    rw [hsl] at SS2
    have FS0 : FS e m a v g 2036 (spineLo m') (2 * m') zeroNode :=
      { ctx := cZ
        pc := by rw [pcZ]
        sp := by rw [spZ, SS2.ctx.sp, spv]
        x21 := by rw [rgZ, SS2.x21]
        x22 := by rw [rgZ, SS2.x22]
        inv := Ig
        out := hrt }
    obtain ⟨uF, evsF, sgF, FF, GF, LF⟩ := fold_loop he A ih cB so (k := k) hdk (m' - k) m' (spineLo m') (2 * m')
      zeroNode g rfl hkm hm32 rfl rfl hlt' FS0
    have cF : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) uF := Ctx.trans cB FF.ctx fl18
    have hfold : spineFold (leafR m a) (cnt m a) (dp m a) (spineLo m') (2 * m') zeroNode =
        spineWith (leafR m a) (cnt m a) (lo m a) (dp m a) := by
      rw [hdk, hlok]
      exact spineFold_correct (leafR m a) (cnt m a) k (m' - k) m' _ _ _ (by omega) (fold_init _ hlt' hle')
    have hsrch := srchEv_length e.base v.sp (cnt m a) _ (lo m a) (dp m a) rfl
    rw [hsl] at hsrch
    have hsp1 := srchEv_pev e.base v.sp (cnt m a) _ (lo m a) (dp m a) rfl
    rw [spv] at hsp1 hsrch
    rw [spv] at sgS
    have hm33 : (m' - k + 1) * lvC m a ≤ 33 * lvC m a := Nat.mul_le_mul_right _ (by omega)
    refine prog_end he A (sgH.trans (sgB.trans (sgS.trans (sgZ.trans sgF)))) (gH.append
      ((good_pev_list he A (evs := _) ?_).append ((good_pev_list he A (evs := srchEv e.base (S0 e.state) (cnt m a) (lo m a) (dp m a)) hsp1).append
      ((good_zero he A 2028).append GF)))) ?_ cF FF.pc FF.inv ?_
    · intro ev hev
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
      exact ⟨_, hev⟩
    · simp only [List.length_append, lenH, zeroTr, List.length_cons, List.length_nil]
      simp only [lvC] at hm33 LF
      omega
    · rw [FF.out, hfold]

end

/-- The step of `ssz_progressive_root` in the joint induction. -/
theorem progStep : ProgStep := fun _ _ _ he adm ih => prog_step he adm ih

end Ssz.ARM64.ssz_progressive_root
