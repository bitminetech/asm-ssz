import SszProofs.ARM64.ssz_progressive_root.PubFold
import SszProofs.ARM64.ssz_progressive_root.Final

/-!
The parts of one run of `ssz_progressive_root` before and after the second loop, as walks whose
events are functions of the base, SP and the public numbers: the run for `lo ≥ count` in full
(`run_zero`), and the run up to the start of the second loop (`pre_B`).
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

theorem run_zero (he : ProgressiveRoot.entry m a) (A : Adm e m a) (hz : cnt m a ≤ lo m a) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) e.state fin
      (((enterTrace e.base 1920 e.state.sp 144 ++ headTr e.base e.state) ++
        ([pev e.base 1984 (S0 e.state)] ++ zeroTr e.base (S0 e.state) (BitVec.ofNat 64 a.out) 2116)) ++
        tailTr e.base (S0 e.state)) ∧
      ∀ i, i < 80 → fin.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  obtain ⟨u, sgH, c0, ho⟩ := head he A
  have c0w : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c0.widen (fun p hp => w0_wall' _ _ hp)
  have x24e : rO e.state = BitVec.ofNat 64 a.out := reg4 A
  have hS : (s0 e.state).sp = S0 e.state := rfl
  have hlo := lo_lt m a
  have hcn := cnt_lt m a
  obtain ⟨v, sgB, cB, jB⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2116) c0w ho.pc (by decide)
    i1984 (by decide) (by
      rw [ho.pstate, lo_val he A, cnt_val he A, cs_ofNat hlo hcn]; simpa using hz)
  have keepV : Keep e.state.mem v.mem := (enter_keep _).trans cB.keep
  obtain ⟨g, sgZ, cZ, pcZ, rgZ, spZ, memZ⟩ := zero_out he A (ret := e.state.readReg64 (x 30)) (P := 2116)
    ⟨i2116, i2120, by decide, by decide⟩ cB hS keepV jB.pc (by rw [jB.regs, ho.x24, x24e])
  obtain ⟨fin, wT, hmT, -, -⟩ := tail he A cZ (by rw [pcZ])
  refine ⟨fin, (sgH.trans (sgB.trans sgZ)).walk wT, fun i hi => ?_⟩
  obtain ⟨hsame, -⟩ := zero_bytes he memZ
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  have hpl : Ssz.Layout.Within a.level levelSize (addr (a.level + i)) :=
    byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega) hF
  have nsl := notStack A (Or.inl (Or.inr (Or.inl hpl)) : ProgressiveRoot.readable m a _ ∨ _)
  rw [hmT, hsame _ (by
    unfold Ssz.Layout.Apart at h13; unfold Ssz.Layout.Within at hpl ⊢; unfold levelSize at h13 hpl; omega),
    jB.mem, ho.mem]
  exact m0_byte he A nsl

theorem pre_B (he : ProgressiveRoot.entry m a) (A : Adm e m a) (hlt : lo m a < cnt m a) :
    ∃ (v g : State) (m' k : Nat),
      Seg e.base e.sha (e.state.readReg64 (x 30)) e.state g
        ((enterTrace e.base 1920 e.state.sp 144 ++ headTr e.base e.state) ++
          ([pev e.base 1984 (S0 e.state)] ++ (srchEv e.base (S0 e.state) (cnt m a) (lo m a) (dp m a) ++
            zeroTr e.base (S0 e.state) (BitVec.ofNat 64 a.out) 2028))) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧ SOut e m a v ∧
      FS e m a v g 2036 (spineLo m') (2 * m') zeroNode ∧
      dp m a = 2 * k ∧ lo m a = spineLo k ∧ k ≤ m' ∧ m' ≤ 32 ∧ spineLast (cnt m a) (lo m a) (dp m a) = (spineLo m', 2 * m') ∧
      spineLo m' < cnt m a ∧ cnt m a ≤ spineLo (m' + 1) ∧
      ∀ i, i < 80 → g.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  obtain ⟨u, sgH, c0, ho⟩ := head he A
  have c0w : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c0.widen (fun p hp => w0_wall' _ _ hp)
  have hlo := lo_lt m a
  have hcn := cnt_lt m a
  have hz : ¬cnt m a ≤ lo m a := by omega
  obtain ⟨v, sgB, cB, jB⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c0w ho.pc (by decide) i1984 (by
    rw [ho.pstate, lo_val he A, cnt_val he A, cs_ofNat hlo hcn]; simpa using hz)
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
  rw [spv] at sgS
  refine ⟨v, g, m', k, sgH.trans (sgB.trans (sgS.trans sgZ)), cB, so, ?_, hdk, hlok, hkm, hm32, hsl, hlt', hle', ?_⟩
  · exact { ctx := cZ
            pc := by rw [pcZ]
            sp := by rw [spZ, SS2.ctx.sp, spv]
            x21 := by rw [rgZ, SS2.x21]
            x22 := by rw [rgZ, SS2.x22]
            inv := Ig
            out := hrt }
  · intro i hi
    have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
    have hpl : Ssz.Layout.Within a.level levelSize (addr (a.level + i)) :=
      byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega) hF
    have nsl := notStack A (Or.inl (Or.inr (Or.inl hpl)) : ProgressiveRoot.readable m a _ ∨ _)
    rw [hsame _ (by
      unfold Ssz.Layout.Apart at h13; unfold Ssz.Layout.Within at hpl ⊢; unfold levelSize at h13 hpl; omega),
      SS2.mem, so.mem]
    exact m0_byte he A nsl

end

end Ssz.ARM64.ssz_progressive_root
